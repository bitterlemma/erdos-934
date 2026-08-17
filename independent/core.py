"""Erdos problem 934: h_t(d) = minimal m such that EVERY graph with m edges and
max degree <= d contains two edges at distance >= t.

Equivalently  h_t(d) = 1 + M_t(d)  where

    M_t(d) = max { |E(G)| : Delta(G) <= d, every two edges of G are at distance <= t-1 }

and the distance between two edges e,f is  min_{u in e, v in f} dist_G(u,v)
(so adjacent edges are at distance 0, edges joined by one edge are at distance 1).

Calibration of that convention against the literature is done in run_controls.py:
  h_2(d) = floor(5d^2/4) + 1   (Chung-Gyarfas-Trotter-Tuza)
  h_3(2) = 8,  h_3(3) = 23     (CCJK)
"""

from itertools import combinations


# ---------------------------------------------------------------- checkers

def edge_distance_matrix(n, edges):
    """All-pairs BFS on the vertex graph. Returns dist matrix (None = infinite)."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    INF = float("inf")
    dist = [[INF] * n for _ in range(n)]
    for s in range(n):
        d = dist[s]
        d[s] = 0
        frontier = [s]
        k = 0
        while frontier:
            k += 1
            nxt = []
            for u in frontier:
                for v in adj[u]:
                    if d[v] == INF:
                        d[v] = k
                        nxt.append(v)
            frontier = nxt
    return dist


def max_edge_distance(n, edges):
    """max over pairs of edges of min-endpoint-distance. inf if disconnected."""
    if len(edges) < 2:
        return 0
    dist = edge_distance_matrix(n, edges)
    worst = 0
    for (a, b), (c, d) in combinations(edges, 2):
        m = min(dist[a][c], dist[a][d], dist[b][c], dist[b][d])
        if m > worst:
            worst = m
    return worst


def is_config(n, edges, d, t):
    """impl #1 (BFS): Delta <= d and every two edges at distance <= t-1."""
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    if max(deg, default=0) > d:
        return False
    return max_edge_distance(n, edges) <= t - 1


def is_config_linegraph(n, edges, d, t):
    """impl #2 (networkx line graph): distance in L(G) is edge-distance + 1,
    so the condition is  diam(L(G)) <= t."""
    import networkx as nx

    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    if G.number_of_edges() and max(dict(G.degree()).values()) > d:
        return False
    L = nx.line_graph(G)
    if L.number_of_nodes() <= 1:
        return True
    if not nx.is_connected(L):
        return False
    return nx.diameter(L) <= t


# ---------------------------------------------------------------- SAT encoding

class Enc:
    def __init__(self):
        self.n = 0
        self.cls = []

    def new(self):
        self.n += 1
        return self.n

    def add(self, c):
        self.cls.append(c)


def encode(n, d, t, m_atleast, symmetry=True):
    """CNF for: exists G on <= n vertices, Delta(G) <= d, all edges pairwise at
    distance <= t-1, with at least m_atleast edges.

    Vertices are a 'used' prefix; unused vertices are isolated, so a single run at
    n = N0 covers every vertex count <= N0.

    Symmetry breaking (valid, not an extra assumption): the used vertices are
    numbered in a BFS order rooted at vertex 0 with vertex 1 its first child, and
    the min-parent function is non-decreasing.
    """
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool

    pool = IDPool()
    E = {}
    for i in range(n):
        for j in range(i + 1, n):
            E[(i, j)] = pool.id(("E", i, j))

    def e(i, j):
        return E[(i, j)] if i < j else E[(j, i)]

    cls = []

    # a graph with at least one edge: fix edge 0-1 (WLOG, and roots the BFS order)
    cls.append([e(0, 1)])

    used = {i: pool.id(("u", i)) for i in range(n)}
    cls.append([used[0]])
    cls.append([used[1]])
    for i in range(2, n):
        # used prefix
        cls.append([-used[i], used[i - 1]])
        # every edge lands inside the used prefix
        for j in range(n):
            if j != i:
                cls.append([-e(i, j), used[i]])
        # connectivity + BFS order: a used vertex has a smaller-indexed neighbour
        cls.append([-used[i]] + [e(j, i) for j in range(i)])

    # degrees
    for i in range(n):
        lits = [e(i, j) for j in range(n) if j != i]
        cnf = CardEnc.atmost(lits=lits, bound=d, vpool=pool, encoding=EncType.seqcounter)
        cls.extend(cnf.clauses)

    # edge count
    allE = list(E.values())
    cnf = CardEnc.atleast(lits=allE, bound=m_atleast, vpool=pool, encoding=EncType.seqcounter)
    cls.extend(cnf.clauses)

    if symmetry:
        # mp[i][j] <-> j is the smallest neighbour of i   (i >= 2)
        mp = {}
        for i in range(2, n):
            for j in range(i):
                mp[(i, j)] = pool.id(("mp", i, j))
                cls.append([-mp[(i, j)], e(j, i)])
                for jp in range(j):
                    cls.append([-mp[(i, j)], -e(jp, i)])
                cls.append([-e(j, i)] + [e(jp, i) for jp in range(j)] + [mp[(i, j)]])
        # min-parent non-decreasing along the BFS order
        for i in range(2, n - 1):
            for j in range(i):
                for k in range(j):  # k < j  ->  forbid p(i)=j, p(i+1)=k
                    cls.append([-mp[(i, j)], -mp[(i + 1, k)]])

    # P[i][j] justifies "dist(i,j) <= t-1"; used only positively in the pair
    # constraints, so a one-directional definition is sound and complete.
    k = t - 1
    if k == 1:
        def P(i, j):
            return e(i, j)
    elif k == 2:
        Pv = {}
        for i in range(n):
            for j in range(i + 1, n):
                p = pool.id(("P", i, j))
                Pv[(i, j)] = p
                body = [e(i, j)]
                for c in range(n):
                    if c == i or c == j:
                        continue
                    tvar = pool.id(("T", i, j, c))
                    cls.append([-tvar, e(i, c)])
                    cls.append([-tvar, e(c, j)])
                    body.append(tvar)
                cls.append([-p] + body)

        def P(i, j):
            return Pv[(i, j)] if i < j else Pv[(j, i)]
    else:
        raise NotImplementedError("t-1 must be 1 or 2")

    # every two disjoint edges are at distance <= t-1
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for x in range(len(pairs)):
        a, b = pairs[x]
        for y in range(x + 1, len(pairs)):
            c, dd = pairs[y]
            if c == a or c == b or dd == a or dd == b:
                continue  # share a vertex -> distance 0
            cls.append([-e(a, b), -e(c, dd), P(a, c), P(a, dd), P(b, c), P(b, dd)])

    return cls, E, pool


def solve(n, d, t, m_atleast, solver="cadical153", symmetry=True, verbose=False):
    """Returns (sat: bool, edges or None, stats dict)."""
    import time
    from pysat.solvers import Solver

    t0 = time.time()
    cls, E, pool = encode(n, d, t, m_atleast, symmetry=symmetry)
    t_enc = time.time() - t0

    t0 = time.time()
    with Solver(name=solver, bootstrap_with=cls) as s:
        sat = s.solve()
        model = set(l for l in s.get_model() if l > 0) if sat else None
    t_solve = time.time() - t0

    edges = None
    if sat:
        edges = sorted((i, j) for (i, j), v in E.items() if v in model)
    stats = {
        "n": n, "d": d, "t": t, "m": m_atleast, "solver": solver,
        "vars": pool.top, "clauses": len(cls),
        "encode_s": round(t_enc, 2), "solve_s": round(t_solve, 2), "sat": sat,
    }
    if verbose:
        print(stats)
    return sat, edges, stats


def max_edges(n, d, t, lo=1, solver="cadical153", verbose=False, cap=None):
    """Largest m with a valid config on <= n vertices, by upward search."""
    best, best_edges, log = lo - 1, None, []
    m = lo
    while True:
        sat, edges, st = solve(n, d, t, m, solver=solver)
        log.append(st)
        if verbose:
            print(f"  n={n} d={d} t={t} m>={m}: {'SAT' if sat else 'UNSAT'} "
                  f"({st['solve_s']}s, {st['clauses']} clauses)")
        if not sat:
            break
        best, best_edges = m, edges
        m += 1
        if cap is not None and m > cap:
            break
    return best, best_edges, log
