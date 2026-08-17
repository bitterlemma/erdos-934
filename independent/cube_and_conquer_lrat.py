"""Cube-and-conquer for Erdos problem 934, emitting native LRAT certificates.

This is cube_and_conquer.py with three changes, all driven by what the Lean
side needs:

  1. cadical emits *native* LRAT instead of DRAT.  The flags are
     `--lrat --no-binary --no-factor`:
       * `--no-binary` because lrat-catcher parses LRAT as text
         (`Std.Tactic.BVDecide.LRAT.parseLRATProof` takes a UTF-8 string);
         binary LRAT is not accepted.  This is not a free choice.
       * `--no-factor` because bounded variable addition introduces extension
         variables that Lean's core LRAT checker soundly rejects.  cadical
         3.0.1 already defaults `factor` to false, so this is belt-and-braces.
     Native LRAT drops drat-trim out of the trusted path entirely.

  2. The .cnf files are KEPT.  An LRAT certificate refutes one specific clause
     list; without the exact CNF it certifies nothing.  The DRAT-era script
     deleted them as regenerable, which is true for a human and useless for a
     proof checker.

  3. Cubes run in a bounded thread pool (default 4) so the box stays usable for
     the other workers on it.

Usage:
  python cube_and_conquer_lrat.py --d 3 --m 23 --out runs/d3m23-lrat --per-cube 120 --jobs 4
  python cube_and_conquer_lrat.py --d 4 --m 71 --out runs/d4m71-lrat --per-cube 900 --jobs 4
"""

import argparse, json, os, shutil, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor, as_completed

import layered
from layer_lp import scan
from core import is_config, is_config_linegraph

SAT, UNSAT = 10, 20

def _tool(env, *candidates):
    """Locate a binary: $env wins, then the listed paths, then $PATH.

    Some machines keep cadical and GNU timeout in ~/bin rather than on PATH
    (a non-login ssh shell will not see them); others install them from a
    package manager.  Every machine must run this script unmodified, or the
    d=3 control stops being a control.
    """
    if env in os.environ:
        return os.environ[env]
    for c in candidates:
        c = os.path.expanduser(c)
        if os.path.exists(c):
            return c
    found = shutil.which(candidates[-1].rsplit("/", 1)[-1])
    if found:
        return found
    raise SystemExit(f"cannot locate {candidates[-1]}; set ${env}")


CADICAL = _tool("CADICAL_BIN", "~/bin/cadical", "/opt/homebrew/bin/cadical", "cadical")
TIMEOUT = _tool("TIMEOUT_BIN", "~/bin/timeout", "/opt/homebrew/bin/gtimeout", "timeout")

_print_lock = threading.Lock()


def log(msg):
    with _print_lock:
        print(msg, flush=True)


def write_dimacs(path, cls, nvars):
    with open(path, "w") as fh:
        fh.write(f"p cnf {nvars} {len(cls)}\n")
        fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in cls))


def run_cube(d, m, prof, outdir, per_cube):
    n1, n2, n3 = prof
    tag = f"n1_{n1}_n2_{n2}_n3_{n3}"
    cnf = os.path.join(outdir, "cnf", f"cube_{tag}.cnf")
    proof = os.path.join(outdir, "proofs", f"cube_{tag}.lrat")

    t0 = time.time()
    cls, E, pool, n, layers = layered.build(
        d, m, n1=n1, n2=n2, n3=n3, force_max_deg=d,
        symmetry=True, min_layer=(n1, n2, n3))
    build_s = time.time() - t0

    write_dimacs(cnf, cls, pool.top)
    t0 = time.time()
    p = subprocess.run(
        [TIMEOUT, str(per_cube), CADICAL,
         "--lrat", "--no-binary", "--no-factor", cnf, proof],
        capture_output=True, text=True)
    solve_s = time.time() - t0

    rc = p.returncode
    status = {SAT: "SAT", UNSAT: "UNSAT"}.get(rc, f"UNRESOLVED(rc={rc})")

    rec = {"profile": list(prof), "n": n, "status": status, "returncode": rc,
           "vars": pool.top, "clauses": len(cls), "edge_vars": len(E),
           "build_s": round(build_s, 1), "solve_s": round(solve_s, 1),
           "cnf": cnf, "proof": proof,
           "cnf_bytes": os.path.getsize(cnf) if os.path.exists(cnf) else 0}

    if rc == SAT:
        pos = set()
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                pos.update(int(x) for x in line[2:].split() if x and int(x) > 0)
        edges = sorted(pair for pair, v in E.items() if v in pos)
        ok = is_config(n, edges, d, 3) and is_config_linegraph(n, edges, d, 3)
        rec["witness_edges"] = len(edges)
        rec["witness_verified"] = ok
        rec["witness"] = edges
        wpath = os.path.join(outdir, f"WITNESS_{len(edges)}edges_{tag}.json")
        json.dump({"d": d, "m_requested": m, "profile": list(prof), "n": n,
                   "edges": edges, "verified_two_checkers": ok},
                  open(wpath, "w"), indent=1)
        rec["witness_path"] = wpath
        # an LRAT file from a SAT run is empty/meaningless
        if os.path.exists(proof):
            os.remove(proof)
    else:
        rec["proof_bytes"] = os.path.getsize(proof) if os.path.exists(proof) else 0
        if rc != UNSAT and os.path.exists(proof):
            os.remove(proof)          # partial proof of an unresolved cube is junk
            rec["proof_bytes"] = 0
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--per-cube", type=int, default=900)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--min-free-gb", type=int, default=20)
    args = ap.parse_args()

    outdir = os.path.abspath(args.out)
    os.makedirs(os.path.join(outdir, "proofs"), exist_ok=True)
    os.makedirs(os.path.join(outdir, "cnf"), exist_ok=True)

    _, surv = scan(args.d, target=args.m, verbose=False)
    profiles = sorted({(s[0], s[1], s[2]) for s in surv})
    # cheapest cubes first: cost is dominated by |L2|*|L3| edge variables
    profiles.sort(key=lambda p: (p[2], p[1], p[0]))

    log(f"d={args.d} m>={args.m}: {len(profiles)} surviving layer profiles "
        f"(exhaustive case split), per-cube limit {args.per_cube}s, "
        f"{args.jobs} parallel")
    log(f"cadical={CADICAL} flags=--lrat --no-binary --no-factor")
    log(f"output -> {outdir}")

    results, t_start = [], time.time()
    counts = {"SAT": 0, "UNSAT": 0, "UNRESOLVED": 0}
    state_lock = threading.Lock()
    stop = threading.Event()
    done = 0

    def flush():
        json.dump({"d": args.d, "m": args.m, "profiles_total": len(profiles),
                   "counts": counts, "elapsed_s": round(time.time() - t_start, 1),
                   "cadical_flags": ["--lrat", "--no-binary", "--no-factor"],
                   "results": results},
                  open(os.path.join(outdir, "results.json"), "w"), indent=1)

    def work(prof):
        if stop.is_set():
            return None
        if shutil.disk_usage(outdir).free / 2**30 < args.min_free_gb:
            log(f"ABORT: free space below {args.min_free_gb} GB")
            stop.set()
            return None
        return run_cube(args.d, args.m, prof, outdir, args.per_cube)

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(work, p): p for p in profiles}
        for fut in as_completed(futs):
            rec = fut.result()
            if rec is None:
                continue
            with state_lock:
                done += 1
                results.append(rec)
                key = rec["status"] if rec["status"] in counts else "UNRESOLVED"
                counts[key] += 1
                log(f"[{done:3d}/{len(profiles)}] (n1,n2,n3)={tuple(rec['profile'])} "
                    f"n={rec['n']:2d} {rec['status']:<9} {rec['solve_s']:8.1f}s  "
                    f"{rec['clauses']:7d} clauses  "
                    f"lrat={rec.get('proof_bytes',0)/2**20:.1f}MB"
                    + (f"  *** WITNESS {rec['witness_edges']} edges, verified="
                       f"{rec['witness_verified']} ***" if rec["status"] == "SAT" else ""))
                flush()
                if rec["status"] == "SAT":
                    log("SAT found -- the m-edge configuration EXISTS; stopping.")
                    stop.set()

    with state_lock:
        results.sort(key=lambda r: tuple(r["profile"]))
        flush()

    log(f"\n=== done in {round(time.time()-t_start,1)}s ===")
    log(f"  cubes: {counts}")
    if counts["SAT"]:
        log(f"  CONCLUSION: h_3({args.d}) >= {args.m+1} (witness saved in {outdir})")
    elif counts["UNRESOLVED"] == 0 and counts["UNSAT"] == len(profiles):
        log(f"  CONCLUSION: no configuration with >= {args.m} edges exists, "
            f"so h_3({args.d}) = {args.m}.")
    else:
        log(f"  CONCLUSION: INCOMPLETE -- {counts['UNRESOLVED']} cube(s) "
            f"unresolved, {counts['UNSAT']}/{len(profiles)} UNSAT; no claim.")


if __name__ == "__main__":
    main()
