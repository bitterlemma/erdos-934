"""Arithmetic (degree-counting) upper bound per layer profile.

For a valid configuration (Delta <= d, all edges pairwise at distance <= 2) with
BFS layers L0={u0,v0}, L1, L2, L3 from a fixed edge e0, write

  a = e(L0,L1)   b = e(L1,L1)   c = e(L1,L2)   f = e(L2,L2)   g = e(L2,L3)

(no L0-L2, L0-L3, L1-L3 edges by layer definition; no L3-L3 edge because such an
edge would sit at distance 3 from e0).  Then m = 1 + a + b + c + f + g and

  a >= n1, c >= n2, g >= n3          (each vertex has a parent one layer down)
  a <= 2(d-1)                        (deg u0 + deg v0 <= 2d, minus the edge e0)
  a + 2b + c <= d*n1                 (degree sum inside L1)
  c + 2f + g <= d*n2                 (degree sum inside L2)
  g <= d*n3                          (degree sum inside L3)
  b <= C(n1,2),  f <= C(n2,2)

Maximising m over this polytope, per (n1,n2,n3), is an integer program small
enough to solve exactly by enumeration.  It uses NO distance information beyond
the layer structure, so it is a rigorous upper bound -- and it is exactly the
counting reasoning that CDCL rediscovers only with great difficulty.
"""

from math import comb


def best_m(d, n1, n2, n3):
    """Exact max of 1+a+b+c+f+g over the polytope above (or None if infeasible)."""
    if n1 == 0 and (n2 or n3):
        return None
    if n2 == 0 and n3:
        return None
    best = None
    amax = min(2 * (d - 1), d * n1) if n1 else 0
    for a in range(n1, amax + 1):
        if a > 2 * (d - 1):
            break
        # L1 budget: 2b + c <= d*n1 - a, with c >= n2, b <= C(n1,2)
        rem1 = d * n1 - a
        if rem1 < n2:
            continue
        for c in range(n2, rem1 + 1):
            b = min((rem1 - c) // 2, comb(n1, 2))
            # L2 budget: 2f + g <= d*n2 - c, with g >= n3, g <= d*n3, f <= C(n2,2)
            rem2 = d * n2 - c
            if rem2 < n3:
                continue
            gmax = min(rem2, d * n3)
            for g in range(n3, gmax + 1):
                f = min((rem2 - g) // 2, comb(n2, 2))
                m = 1 + a + b + c + f + g
                if best is None or m > best[0]:
                    best = (m, a, b, c, f, g)
    return best


def scan(d, target=None, verbose=True):
    n1c = 2 * (d - 1)
    n2c = (d - 1) * n1c
    n3c = (d - 1) * n2c
    overall = (None, None)
    survivors = []
    for n1 in range(1, n1c + 1):
        for n2 in range(0, n2c + 1):
            if n2 > (d - 1) * n1:
                break
            for n3 in range(0, n3c + 1):
                if n3 > (d - 1) * n2:
                    break
                r = best_m(d, n1, n2, n3)
                if r is None:
                    continue
                m = r[0]
                if overall[0] is None or m > overall[0]:
                    overall = (m, (n1, n2, n3, r))
                if target is not None and m >= target:
                    survivors.append((n1, n2, n3, m, r))
    if verbose:
        print(f"d={d}: caps (n1,n2,n3) <= ({n1c},{n2c},{n3c})")
        print(f"  arithmetic max edges over all layer profiles = {overall[0]}"
              f"   at (n1,n2,n3)={overall[1][:3]}  (a,b,c,f,g)={overall[1][3][1:]}")
        if target is not None:
            print(f"  layer profiles that even ALLOW m >= {target}: {len(survivors)}")
            if survivors:
                n1s = sorted(set(s[0] for s in survivors))
                n2s = sorted(set(s[1] for s in survivors))
                n3s = sorted(set(s[2] for s in survivors))
                print(f"    n1 in {n1s}")
                print(f"    n2 in {n2s}")
                print(f"    n3 in {n3s}   (max |L3| = {max(n3s)})")
                print(f"    max vertices n = 2+n1+n2+n3 = "
                      f"{max(2+s[0]+s[1]+s[2] for s in survivors)}")
    return overall, survivors


if __name__ == "__main__":
    import sys
    for d, tgt in ((2, 8), (3, 23), (4, 54), (5, 107)):
        scan(d, target=tgt)
        print()
