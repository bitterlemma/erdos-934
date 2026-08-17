"""The Odd graph O_4 = Kneser graph K(7,3) is a valid h_3(4) configuration with
70 edges -- refuting the prediction h_3(4) = 54.

Vertices: the 3-subsets of [7]; A ~ B iff A n B = empty.
35 vertices, 4-regular (C(4,3)=4), 70 edges, diameter 3, girth 6.

Human-checkable proof that every two edges are at distance <= 2
---------------------------------------------------------------
In K(7,3), dist(A,B) = 1 iff |A n B| = 0, and dist(A,B) = 2 iff |A n B| = 2
(a common neighbour is a 3-set disjoint from A u B, which has 7-|AuB| = |AnB|+1
elements available, so one exists iff |A n B| >= 2; and |AnB|=3 means A=B).
Hence dist(A,B) >= 3 iff |A n B| = 1.

Let e = {A,A'} and f = {B,B'} be edges, so A n A' = B n B' = empty.  Then
|A u A'| = 6, so A u A' = [7] \\ {x} for a single element x, and likewise
B u B' = [7] \\ {z}.  Suppose all four cross distances were >= 3, i.e.
|A n B| = |A n B'| = |A' n B| = |A' n B'| = 1.  Now

    |A n B| + |A n B'| = |A n (B u B')| = |A| - [z in A] = 3 - [z in A],

so the left side being 2 forces z in A.  The same computation for A' forces
z in A'.  But A n A' = empty, so z cannot lie in both -- contradiction.
Therefore some cross distance is <= 2.  QED

The same argument fails for other odd graphs: it uses |A|=3 and 7 = 2*3+1.
"""

from itertools import combinations
from core import is_config, is_config_linegraph, max_edge_distance


def kneser(n, k):
    verts = list(combinations(range(n), k))
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for a, b in combinations(verts, 2):
        if not (set(a) & set(b)):
            edges.append((idx[a], idx[b]))
    return len(verts), sorted(edges), verts


if __name__ == "__main__":
    print("=== Odd graph O_4 = Kneser K(7,3), built from scratch ===")
    n, edges, verts = kneser(7, 3)
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    print(f"  vertices={n}  edges={len(edges)}  degrees={sorted(set(deg))}")
    print(f"  BFS checker  is_config(d=4,t=3) = {is_config(n, edges, 4, 3)}")
    print(f"  line-graph   is_config(d=4,t=3) = {is_config_linegraph(n, edges, 4, 3)}")
    print(f"  max edge-distance = {max_edge_distance(n, edges)}")

    # third, fully independent check: the set-intersection argument itself
    bad = 0
    for (A, Ap), (B, Bp) in combinations([(verts[a], verts[b]) for a, b in edges], 2):
        def dist_ok(X, Y):
            i = len(set(X) & set(Y))
            return i == 0 or i == 2 or i == 3
        if not (dist_ok(A, B) or dist_ok(A, Bp) or dist_ok(Ap, B) or dist_ok(Ap, Bp)):
            bad += 1
    print(f"  intersection-argument check: violating edge pairs = {bad}")

    print()
    print("=== comparison with the predicted extremal value ===")
    d = 4
    print(f"  CCJK prediction   h_3(4) = d^3-d^2+d+2 = {d**3-d**2+d+2}"
          f"  (max config {d**3-d**2+d+1} edges)")
    print(f"  Kneser K(7,3)     gives a valid config with {len(edges)} edges")
    print(f"  => h_3(4) >= {len(edges)+1}, so the prediction 54 is FALSE")

    print()
    print("=== why d=3 and d=5 do not get the same boost ===")
    for (N, K, d) in ((5, 2, 3), (9, 4, 5), (11, 5, 6)):
        n2, e2, _ = kneser(N, K)
        ok = is_config(n2, e2, d, 3)
        print(f"  K({N},{K}): n={n2} m={len(e2)} degree={K and (len(e2)*2//n2)}  "
              f"valid for d={d}? {ok}   (max edge-distance "
              f"{max_edge_distance(n2, e2)})")
