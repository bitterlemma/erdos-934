"""d=4, t=3 scaling study.  Target: max edges = 53, i.e. h_3(4) = 54.

The UNSAT direction needs n = N0(4,3) = 80.  This script measures how encoding
size and solve time grow with n, at m = 54 (the value that must be UNSAT) and
m = 53 (which must stay SAT -- the false-control from the pitch: any pipeline
claiming h_3(4) <= 53 is wrong, because we have an explicit 53-edge graph).
"""

import sys, json, time
from core import solve, is_config, is_config_linegraph

t = 3
d = 4
rows = []
ns = [int(x) for x in sys.argv[1].split(",")]
ms = [int(x) for x in sys.argv[2].split(",")]
timeout = float(sys.argv[3]) if len(sys.argv) > 3 else None
solver = sys.argv[4] if len(sys.argv) > 4 else "cadical153"

for n in ns:
    for m in ms:
        t0 = time.time()
        try:
            sat, edges, st = solve(n, d, t, m, solver=solver)
        except KeyboardInterrupt:
            print(f"  n={n} m={m}: INTERRUPTED after {round(time.time()-t0,1)}s")
            raise
        chk = None
        if sat:
            chk = is_config(n, edges, d, t) and is_config_linegraph(n, edges, d, t)
            st["witness_n"] = max(max(e) for e in edges) + 1
            st["witness"] = edges
        st["recheck"] = chk
        rows.append(st)
        print(f"  n={n:3d} m>={m}: {'SAT  ' if sat else 'UNSAT'}  "
              f"enc={st['encode_s']}s solve={st['solve_s']}s  "
              f"{st['vars']} vars {st['clauses']} clauses"
              + (f"  witness on {st['witness_n']} vtx, recheck={chk}" if sat else ""),
              flush=True)
        json.dump(rows, open(f"d4_scaling_{solver}.json", "w"), indent=1)
