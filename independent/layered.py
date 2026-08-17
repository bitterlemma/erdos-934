"""Layered encoding for h_3(d) (t=3 only).

FINITE-REDUCTION LEMMA (elementary; proved in Lean in `lean/H34/Reduction.lean`).  Let G be a graph with
Delta(G) <= d in which every two edges are at distance <= 2, and fix an edge
e0 = {u0,v0}.  Let L_k = { w : dist(w,{u0,v0}) = k }.  Then

  (a) every non-isolated vertex lies in L0 u L1 u L2 u L3;
  (b) L3 is an independent set and N(L3) is contained in L2;
  (c) |L1| <= 2(d-1),  |L2| <= (d-1)|L1|,  |L3| <= (d-1)|L2|;
  (d) hence n <= N0(d) = 2 + 2(d-1) + 2(d-1)^2 + 2(d-1)^3   (= 30 for d=3, 80 for d=4);
  (e) edges only occur inside a layer or between consecutive layers, and there are
      no L1-L3 edges, no L0-L2 edges and no L3-L3 edges.

Proof of (a),(b): an edge xy with dist(x,{u0,v0}) >= 3 and dist(y,{u0,v0}) >= 3 is
at distance >= 3 from e0.  (c) is degree counting: each L_{k+1} vertex has a
neighbour in L_k, and each L_k vertex (k>=1) already spends one degree on L_{k-1}.

Valid symmetry breaking used below (each is a relabelling, not an assumption):
  * u0 = vertex 0 has maximum degree; v0 = vertex 1 is one of its neighbours;
  * inside each layer, vertices are sorted by their minimum-index parent in the
    previous layer, so min-parent is non-decreasing along each layer;
  * unused vertices of a layer form a suffix of that layer and are isolated.
"""

import time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def layer_caps(d):
    n1 = 2 * (d - 1)
    n2 = (d - 1) * n1
    n3 = (d - 1) * n2
    return n1, n2, n3


def build(d, m_atleast, n1=None, n2=None, n3=None, force_max_deg=None,
          symmetry=True, min_layer=None):
    c1, c2, c3 = layer_caps(d)
    n1 = c1 if n1 is None else n1
    n2 = c2 if n2 is None else n2
    n3 = c3 if n3 is None else n3

    L0 = [0, 1]
    L1 = list(range(2, 2 + n1))
    L2 = list(range(2 + n1, 2 + n1 + n2))
    L3 = list(range(2 + n1 + n2, 2 + n1 + n2 + n3))
    n = 2 + n1 + n2 + n3
    layer = {}
    for v in L0: layer[v] = 0
    for v in L1: layer[v] = 1
    for v in L2: layer[v] = 2
    for v in L3: layer[v] = 3

    pool = IDPool()
    cls = []

    # ---- edge variables: only layer-consecutive pairs, no L3-L3
    allowed = []
    for i in range(n):
        for j in range(i + 1, n):
            li, lj = layer[i], layer[j]
            if abs(li - lj) > 1:
                continue
            if li == lj == 3:
                continue          # (b) L3 independent
            if li == lj == 0:
                pass              # the edge e0 itself
            allowed.append((i, j))
    E = {p: pool.id(("E",) + p) for p in allowed}
    nbrs = {v: [] for v in range(n)}
    for (i, j) in allowed:
        nbrs[i].append(j)
        nbrs[j].append(i)

    def e(i, j):
        return E[(i, j)] if i < j else E[(j, i)]

    cls.append([e(0, 1)])

    # ---- layer membership: a used vertex has a parent one layer down
    used = {v: pool.id(("u", v)) for v in range(n)}
    cls.append([used[0]])
    cls.append([used[1]])
    for Lk, prev in ((L1, L0), (L2, L1), (L3, L2)):
        for idx, v in enumerate(Lk):
            parents = [p for p in prev if (min(p, v), max(p, v)) in E]
            cls.append([-used[v]] + [e(p, v) for p in parents])   # has a parent
            for w in nbrs[v]:
                cls.append([-e(v, w), used[v]])                   # edges need used
            if idx:
                cls.append([-used[v], used[Lk[idx - 1]]])         # used = prefix

    # ---- minimum layer occupancies (from the arithmetic prefilter in layer_lp)
    if min_layer:
        for Lk, need_k in zip((L1, L2, L3), min_layer):
            for v in Lk[:need_k]:
                cls.append([used[v]])

    # ---- degrees
    degvars = {}
    for v in range(n):
        lits = [e(v, w) for w in nbrs[v]]
        degvars[v] = lits
        cls.extend(CardEnc.atmost(lits=lits, bound=d, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    if force_max_deg is not None:
        # WLOG vertex 0 has maximum degree; justified separately by the fact that
        # Delta <= d-1 already caps the edge count below m_atleast.
        cls.extend(CardEnc.atleast(lits=degvars[0], bound=force_max_deg, vpool=pool,
                                   encoding=EncType.seqcounter).clauses)

    # ---- edge count
    cls.extend(CardEnc.atleast(lits=list(E.values()), bound=m_atleast, vpool=pool,
                               encoding=EncType.seqcounter).clauses)

    # ---- symmetry: min-parent non-decreasing inside each layer
    if symmetry:
        for Lk, prev in ((L1, L0), (L2, L1), (L3, L2)):
            mp = {}
            for v in Lk:
                ps = [p for p in prev if (min(p, v), max(p, v)) in E]
                for a, p in enumerate(ps):
                    mv = pool.id(("mp", v, p))
                    mp[(v, p)] = mv
                    cls.append([-mv, e(p, v)])
                    for pp in ps[:a]:
                        cls.append([-mv, -e(pp, v)])
                    cls.append([-e(p, v)] + [e(pp, v) for pp in ps[:a]] + [mv])
            for a in range(len(Lk) - 1):
                v, w = Lk[a], Lk[a + 1]
                for (vv, p) in mp:
                    if vv != v:
                        continue
                    for (ww, q) in mp:
                        if ww != w:
                            continue
                        if q < p:
                            cls.append([-mp[(v, p)], -mp[(w, q)]])

    # ---- P2[i][j] justifies dist(i,j) <= 2 (one-directional: sound + complete)
    need = set()
    edgelist = allowed
    pairclauses = []
    for x in range(len(edgelist)):
        a, b = edgelist[x]
        for y in range(x + 1, len(edgelist)):
            c, dd = edgelist[y]
            if c in (a, b) or dd in (a, b):
                continue
            for p in ((a, c), (a, dd), (b, c), (b, dd)):
                need.add((min(p), max(p)))
            pairclauses.append((a, b, c, dd))

    P = {}
    for (i, j) in need:
        p = pool.id(("P", i, j))
        P[(i, j)] = p
        body = []
        if (i, j) in E:
            body.append(E[(i, j)])
        for c in set(nbrs[i]) & set(nbrs[j]):
            tv = pool.id(("T", i, j, c))
            cls.append([-tv, e(i, c)])
            cls.append([-tv, e(c, j)])
            body.append(tv)
        cls.append([-p] + body)

    def Pl(i, j):
        return P[(min(i, j), max(i, j))]

    for (a, b, c, dd) in pairclauses:
        cls.append([-e(a, b), -e(c, dd), Pl(a, c), Pl(a, dd), Pl(b, c), Pl(b, dd)])

    return cls, E, pool, n, (L0, L1, L2, L3)


def solve(d, m_atleast, solver="cadical153", **kw):
    t0 = time.time()
    cls, E, pool, n, layers = build(d, m_atleast, **kw)
    t_enc = time.time() - t0
    from pysat.solvers import Solver
    t0 = time.time()
    with Solver(name=solver, bootstrap_with=cls) as s:
        sat = s.solve()
        model = set(l for l in s.get_model() if l > 0) if sat else None
    t_solve = time.time() - t0
    edges = sorted(p for p, v in E.items() if v in model) if sat else None
    st = {"d": d, "m": m_atleast, "n": n, "layers": [len(x) for x in layers],
          "vars": pool.top, "clauses": len(cls), "edge_vars": len(E),
          "encode_s": round(t_enc, 2), "solve_s": round(t_solve, 2), "sat": sat,
          "solver": solver, **{k: v for k, v in kw.items()}}
    return sat, edges, st
