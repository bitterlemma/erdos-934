"""Cube-and-conquer for the decisive instance of Erdos problem 934.

Question: is there a graph with Delta <= d in which every two edges are at
distance <= 2 and which has at least m edges?  For d=4, m=71 an UNSAT answer
gives h_3(4) = 71 exactly (the Odd graph O_4 = K(7,3) supplies the matching
70-edge lower bound).

CUBING.  Every valid configuration has an exact BFS layer profile (n1,n2,n3)
from any fixed edge e0 (see the finite-reduction lemma in layered.py).  The
arithmetic prefilter in layer_lp.py rules out every profile whose degree-counting
maximum is < m.  The surviving profiles are therefore an EXHAUSTIVE case split:
the instance is UNSAT iff every surviving cube is UNSAT.  Each cube pins
|L1|,|L2|,|L3| exactly, which is what makes the cubes far smaller than the
monolithic instance (a cube with |L3|=10 has ~470 edge variables against 1261).

CONQUERING.  Each cube is written to DIMACS and handed to the cadical binary
with a DRAT proof file, so a UNSAT result is externally certifiable.  cadical's
own --checkproof is on by default.

Usage:
  python cube_and_conquer.py --d 4 --m 71 --out runs/d4m71 --per-cube 1800
  python cube_and_conquer.py --d 3 --m 23 --out runs/d3m23 --per-cube 120   # control
"""

import argparse, json, os, shutil, subprocess, sys, time

import layered
from layer_lp import scan
from core import is_config, is_config_linegraph

SAT, UNSAT = 10, 20


def write_dimacs(path, cls, nvars):
    with open(path, "w") as fh:
        fh.write(f"p cnf {nvars} {len(cls)}\n")
        fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in cls))


def run_cube(d, m, prof, outdir, per_cube, keep_cnf=False):
    n1, n2, n3 = prof
    tag = f"n1_{n1}_n2_{n2}_n3_{n3}"
    cnf = os.path.join(outdir, f"cube_{tag}.cnf")
    proof = os.path.join(outdir, "proofs", f"cube_{tag}.drat")

    t0 = time.time()
    cls, E, pool, n, layers = layered.build(
        d, m, n1=n1, n2=n2, n3=n3, force_max_deg=d,
        symmetry=True, min_layer=(n1, n2, n3))
    build_s = time.time() - t0

    write_dimacs(cnf, cls, pool.top)
    t0 = time.time()
    p = subprocess.run(["timeout", str(per_cube), "cadical", cnf, proof],
                       capture_output=True, text=True)
    solve_s = time.time() - t0

    rc = p.returncode
    status = {SAT: "SAT", UNSAT: "UNSAT"}.get(rc, f"UNRESOLVED(rc={rc})")

    rec = {"profile": list(prof), "n": n, "status": status, "returncode": rc,
           "vars": pool.top, "clauses": len(cls), "edge_vars": len(E),
           "build_s": round(build_s, 1), "solve_s": round(solve_s, 1)}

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
    else:
        rec["proof_bytes"] = os.path.getsize(proof) if os.path.exists(proof) else 0
        if rc != UNSAT and os.path.exists(proof):
            os.remove(proof)          # partial proof of an unresolved cube is junk
            rec["proof_bytes"] = 0

    if not keep_cnf and os.path.exists(cnf):
        os.remove(cnf)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--per-cube", type=int, default=1800)
    ap.add_argument("--min-free-gb", type=int, default=20)
    args = ap.parse_args()

    outdir = os.path.abspath(args.out)
    os.makedirs(os.path.join(outdir, "proofs"), exist_ok=True)

    _, surv = scan(args.d, target=args.m, verbose=False)
    profiles = sorted({(s[0], s[1], s[2]) for s in surv})
    # cheapest cubes first: cost is dominated by |L2|*|L3| edge variables
    profiles.sort(key=lambda p: (p[2], p[1], p[0]))

    print(f"d={args.d} m>={args.m}: {len(profiles)} surviving layer profiles "
          f"(exhaustive case split), per-cube limit {args.per_cube}s", flush=True)
    print(f"output -> {outdir}", flush=True)

    results, t_start = [], time.time()
    counts = {"SAT": 0, "UNSAT": 0, "UNRESOLVED": 0}
    for i, prof in enumerate(profiles, 1):
        free_gb = shutil.disk_usage(outdir).free / 2**30
        if free_gb < args.min_free_gb:
            print(f"ABORT: only {free_gb:.1f} GB free (< {args.min_free_gb})", flush=True)
            break
        rec = run_cube(args.d, args.m, prof, outdir, args.per_cube)
        results.append(rec)
        key = rec["status"] if rec["status"] in counts else "UNRESOLVED"
        counts[key] += 1
        print(f"[{i:3d}/{len(profiles)}] (n1,n2,n3)={prof} n={rec['n']:2d} "
              f"{rec['status']:<9} {rec['solve_s']:8.1f}s  "
              f"{rec['clauses']:7d} clauses"
              + (f"  *** WITNESS {rec['witness_edges']} edges, verified="
                 f"{rec['witness_verified']} ***" if rec["status"] == "SAT" else ""),
              flush=True)
        json.dump({"d": args.d, "m": args.m, "profiles_total": len(profiles),
                   "counts": counts, "elapsed_s": round(time.time() - t_start, 1),
                   "results": results},
                  open(os.path.join(outdir, "results.json"), "w"), indent=1)
        if rec["status"] == "SAT":
            print("SAT found -- the m-edge configuration EXISTS; stopping the "
                  "UNSAT attempt.", flush=True)
            break

    print(f"\n=== done in {round(time.time()-t_start,1)}s ===", flush=True)
    print(f"  cubes: {counts}", flush=True)
    if counts["SAT"]:
        print(f"  CONCLUSION: h_3({args.d}) >= {args.m+1} "
              f"(witness saved in {outdir})", flush=True)
    elif counts["UNRESOLVED"] == 0 and counts["UNSAT"] == len(profiles):
        print(f"  CONCLUSION: no configuration with >= {args.m} edges exists, "
              f"so h_3({args.d}) = {args.m}.", flush=True)
    else:
        print(f"  CONCLUSION: INCOMPLETE -- {counts['UNRESOLVED']} cube(s) "
              f"unresolved; no claim can be made.", flush=True)


if __name__ == "__main__":
    main()
