"""Explicit lower-bound certificates for h_3(d).

CCJK conjecture: h_3(d) = d^3 - d^2 + d + 2, i.e. the extremal configuration has
d^3 - d^2 + d + 1 edges, with equality when d-1 is a prime power.

Construction found here: take the incidence graph of a projective plane of order
q = d-1 (bipartite, (q+1)-regular, q^2+q+1 points and lines, girth 6, diameter 3,
(q^2+q+1)(q+1) = d^3-d^2+d edges) and SUBDIVIDE one edge.  Subdivision adds one
vertex and one edge, giving exactly d^3-d^2+d+1 edges with max degree still d.
"""

from core import is_config, is_config_linegraph


def planar_difference_set(q):
    """Singer difference set mod q^2+q+1 for small prime powers q."""
    table = {2: [0, 1, 3], 3: [0, 1, 3, 9], 4: [0, 1, 4, 14, 16],
             5: [0, 1, 3, 8, 12, 18], 7: [0, 1, 3, 13, 32, 36, 43, 52],
             8: [0, 1, 3, 7, 15, 31, 36, 54, 63],
             9: [0, 1, 3, 9, 27, 49, 56, 61, 77, 81]}
    if q not in table:
        raise NotImplementedError(f"no difference set stored for q={q}")
    v = q * q + q + 1
    ds = table[q]
    # verify: every nonzero residue is hit exactly once as a difference
    seen = {}
    for a in ds:
        for b in ds:
            if a != b:
                seen[(a - b) % v] = seen.get((a - b) % v, 0) + 1
    assert all(seen.get(r, 0) == 1 for r in range(1, v)), f"q={q} not a difference set"
    return ds


def incidence_graph(q):
    """Points 0..v-1, lines v..2v-1 where line i = {i+s mod v : s in D}."""
    v = q * q + q + 1
    D = planar_difference_set(q)
    edges = []
    for i in range(v):
        for s in D:
            edges.append((( i + s) % v, v + i))
    edges = sorted(tuple(sorted(e)) for e in edges)
    return 2 * v, edges


def subdivided_incidence_graph(q, which=0):
    """Incidence graph of PG(2,q) with edge #which subdivided."""
    n, edges = incidence_graph(q)
    a, b = edges[which]
    rest = [e for e in edges if e != (a, b)]
    w = n
    return n + 1, sorted(rest + [(min(a, w), max(a, w)), (min(b, w), max(b, w))])


def cycle(n):
    return n, [(i, (i + 1) % n) for i in range(n - 1)] + [(0, n - 1)]


if __name__ == "__main__":
    print("=== lower-bound certificates for h_3(d) ===")
    print(f"{'d':>3} {'graph':<34} {'n':>4} {'m':>5} {'BFS ok':>7} {'L(G) ok':>8} "
          f"{'pred d^3-d^2+d+1':>18}")
    for q in (2, 3, 4, 5, 7, 8, 9):
        d = q + 1
        for name, (n, edges) in (("PG(2,%d) incidence" % q, incidence_graph(q)),
                                 ("PG(2,%d) incidence, 1 subdiv" % q,
                                  subdivided_incidence_graph(q))):
            ok1 = is_config(n, edges, d, 3)
            ok2 = is_config_linegraph(n, edges, d, 3) if n <= 200 else None
            print(f"{d:>3} {name:<34} {n:>4} {len(edges):>5} {str(ok1):>7} {str(ok2):>8} "
                  f"{d**3 - d**2 + d + 1:>18}")
    print()
    print("=== C7 : h_3(2) certificate ===")
    n, edges = cycle(7)
    print("C7", n, len(edges), is_config(n, edges, 2, 3), is_config_linegraph(n, edges, 2, 3))
    n, edges = cycle(8)
    print("C8", n, len(edges), is_config(n, edges, 2, 3), is_config_linegraph(n, edges, 2, 3))
    print("=== C5 : h_2(2) certificate ===")
    n, edges = cycle(5)
    print("C5", n, len(edges), is_config(n, edges, 2, 2), is_config_linegraph(n, edges, 2, 2))
