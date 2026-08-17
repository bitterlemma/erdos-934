"""Controls. The pipeline must reproduce published values before it is trusted at d=4.

Finite-reduction bound used for the vertex count.  Fix an edge e0={u,v}.  Every
edge is at distance <= t-1 from e0, hence has an endpoint in B_{t-1}({u,v}), hence
every non-isolated vertex lies in B_t({u,v}).  With |B_k| <= 2 + 2*sum_{i<k}(d-1)^i:

    N0(d,t) = 2 + 2*((d-1) + ... + (d-1)^t)

t=2: N0(2)=6,  N0(3)=14, N0(4)=26
t=3: N0(2)=8,  N0(3)=30, N0(4)=80

Because unused vertices are forced to be isolated by the encoding, ONE run at
n=N0 covers every vertex count <= N0.
"""

import sys, json, time
from core import solve, max_edges, is_config, is_config_linegraph


def N0(d, t):
    return 2 + 2 * sum((d - 1) ** i for i in range(1, t + 1))


TARGETS = [
    # (d, t, expected max edges = h_t(d)-1, source)
    (2, 2, 5, "CGTT floor(5d^2/4)=5"),
    (3, 2, 11, "CGTT floor(5d^2/4)=11"),
    (4, 2, 20, "CGTT floor(5d^2/4)=20  -> h_2(4)=21"),
    (2, 3, 7, "CCJK d^3-d^2+d+1=7   -> h_3(2)=8"),
    (3, 3, 22, "CCJK d^3-d^2+d+1=22  -> h_3(3)=23"),
]


def run(d, t, expected, note, solver="cadical153", nmax=None):
    n = nmax or N0(d, t)
    print(f"\n--- control d={d} t={t}: expect max={expected} ({note}); n<=N0={n} ---",
          flush=True)
    log = []
    # positive direction: a config with `expected` edges must be FOUND
    t0 = time.time()
    sat, edges, st = solve(n, d, t, expected, solver=solver)
    log.append(st)
    print(f"  m>={expected}: {'SAT' if sat else 'UNSAT'}  "
          f"({st['solve_s']}s, {st['vars']} vars, {st['clauses']} clauses)", flush=True)
    found_ok = False
    if sat:
        nn = max(max(e) for e in edges) + 1
        found_ok = is_config(n, edges, d, t) and is_config_linegraph(n, edges, d, t)
        print(f"     witness: {len(edges)} edges on {nn} vertices, "
              f"independently re-checked (BFS + line graph): {found_ok}")
    # negative direction: expected+1 must be UNSAT
    sat2, _, st2 = solve(n, d, t, expected + 1, solver=solver)
    log.append(st2)
    print(f"  m>={expected+1}: {'SAT' if sat2 else 'UNSAT'}  "
          f"({st2['solve_s']}s)", flush=True)
    ok = sat and found_ok and not sat2
    print(f"  => max edges = {expected if ok else '??'}   CONTROL {'PASS' if ok else 'FAIL'}"
          f"   [{round(time.time()-t0,1)}s]")
    return {"d": d, "t": t, "expected": expected, "pass": ok,
            "witness_edges": edges if sat else None, "log": log}


if __name__ == "__main__":
    which = sys.argv[1:] if len(sys.argv) > 1 else None
    results = []
    for (d, t, exp, note) in TARGETS:
        if which and f"{d},{t}" not in which:
            continue
        results.append(run(d, t, exp, note))
    print("\n=== summary ===")
    for r in results:
        print(f"  d={r['d']} t={r['t']}  max={r['expected']}  "
              f"{'PASS' if r['pass'] else 'FAIL'}")
    json.dump(results, open("controls.json", "w"), indent=1)
