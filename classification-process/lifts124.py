"""Normal forms from note 220. No external data or third-party packages.

Each polynomial is a sparse dict {sorted_tuple_of_variable_indices: coefficient}.
All arithmetic is in F8. After degree four we reduce modulo a monic quadric.
The function compute() returns the four homogeneous terms of the bracket.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from graded124 import Table, basis, index, weight, degree
from model59 import Rows, mul, inv, addto

X = range(4, 124)
target = {(w, d): [i for i in range(124) if (weight[i], degree[i]) == (w, d)]
          for w in range(16) for d in range(-2, 3)}

# The missing leading term is z[11]**2.
TAIL = {(0, 11): 3, (1, 6): 4, (1, 11): 3, (2, 4): 7, (2, 9): 4,
        (3, 5): 7, (3, 10): 4, (4, 7): 4, (5, 8): 4, (6, 6): 6,
        (7, 9): 5, (8, 10): 5}


@lru_cache(None)
def normal(p):
    if p[-2:] != (11, 11):
        return {p: 1}
    out = {}
    for q, f in TAIL.items():
        addto(out, normal(tuple(sorted(p[:-2] + q))), f)
    return out


def product_into(out, a, b, reduce):
    for p, f in a.items():
        for q, g in b.items():
            term = tuple(sorted(p + q))
            addto(out, normal(term) if reduce else {term: 1}, mul[f][g])


def compose(terms, i, j, k, d):
    """Polynomial coefficient of [[i,j],k] of increment d."""
    out = {}
    for a, first in enumerate(terms):
        b = d // 2 - a
        if not 0 <= b < len(terms):
            continue
        second = terms[b]
        for r, f in first[i][j].items():
            for v, g in second[r][k].items():
                product_into(out.setdefault(v, {}), f, g, d > 4 or len(terms) == 4)
    return out


def outputs(i, j, d):
    return target.get((weight[i] ^ weight[j], degree[i] + degree[j] + d), ())


def gauge(ad, vs, d):
    """First coordinates independent on the space of coboundaries."""
    maps = [(i, u) for i in X for u in X if weight[i] == weight[u]
            and degree[u] == degree[i] + d]
    rows = Rows()
    piv = []
    for n, (a, b, k) in enumerate(vs):
        row = {}
        for p, (i, u) in enumerate(maps):
            c = 0
            if a == i:
                c ^= ad[u][b].get(k, 0)
            if b == i:
                c ^= ad[a][u].get(k, 0)
            if k == u:
                c ^= ad[a][b].get(i, 0)
            if c:
                row[p] = c
        if rows.insert(row):
            piv.append(n)
    return len(maps), piv


def equations(ad, terms, vs, d, mon):
    # Unknown coefficients have nonnegative columns, polynomial terms
    # negative columns. Highest column pivots first, so constants are last.
    pos = {(a, b, k): n for n, (i, j, k) in enumerate(vs)
           for a, b in [(i, j), (j, i)]}
    ids = {p: n - len(mon) for n, p in enumerate(mon)}
    rows = Rows()
    for i, j, k in combinations(X, 3):
        if (weight[i] ^ weight[j] ^ weight[k],
                degree[i] + degree[j] + degree[k] + d) not in target:
            continue
        eq = {}
        for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
            # [C_d(a,b),c]_0
            for u in outputs(a, b, d):
                col = pos[a, b, u]
                for v, f in ad[u][c].items():
                    r = eq.setdefault(v, {})
                    r[col] = r.get(col, 0) ^ f
            # C_d([a,b]_0,c)
            for u, f in ad[a][b].items():
                if u < 4 or u == c:
                    continue
                for v in outputs(u, c, d):
                    col = pos[u, c, v]
                    r = eq.setdefault(v, {})
                    r[col] = r.get(col, 0) ^ f
            if d >= 4:
                for v, poly in compose(terms, a, b, c, d).items():
                    addto(eq.setdefault(v, {}), {ids[p]: f for p, f in poly.items()})
        for row in eq.values():
            rows.insert(row)
    return rows


def step(ad, terms, d, expected):
    vs = [(i, j, k) for i, j in combinations(X, 2) for k in outputs(i, j, d)]
    mon = list(combinations_with_replacement(range(12), d // 2))
    rows = equations(ad, terms, vs, d, mon)
    obs = [{mon[j]: f for j, f in r.items()}
           for i, r in rows.pivots.items() if i < 0]
    dim1, piv = gauge(ad, vs, d)
    rk = len(rows) - len(obs)
    for col in piv:
        assert rows.insert({col: 1})
    free = sorted(set(range(len(vs))) - set(rows.pivots))
    result = dim1, len(vs), len(piv), rk, len(free), len(obs)
    print(d, *result, flush=True)
    assert result == expected, result
    assert obs == ([{**TAIL, (11, 11): 1}] if d == 4 else [])
    if d == 8:
        return
    sol = [{} for _ in vs]
    for n, col in enumerate(free):
        sol[col] = {(n,): 1}
    for i, row in sorted(rows.pivots.items()):
        if i < 0:
            continue
        for j, f in row.items():
            if j < 0:
                addto(sol[i], normal(mon[j]), f)
            elif j < i:
                addto(sol[i], sol[j], f)
    table = [[{} for _ in basis] for _ in basis]
    for (a, b, k), f in zip(vs, sol):
        if f:
            table[a][b][k] = table[b][a][k] = f
    terms.append(table)


def check_squares(terms):
    # Degree zero for this check denotes the increment from the graded bracket.
    # Four witnesses, one per binary coordinate of weight.
    witness = [index['x', a, 0] for a in [1, 2, 4]] + [index['v', 0, 0]]
    assert [weight[i] for i in witness] == [1, 2, 4, 8]
    for i in X:
        for d in range(0, 9, 2):
            ds = {j: compose(terms, i, j, i, d) for j in X}
            values = [ds[a].get(a, {}).copy() for a in witness]
            for j, row in ds.items():
                entry = row.setdefault(j, {})
                for h in range(4):
                    if weight[j] >> h & 1:
                        addto(entry, values[h])
                assert not any(row.values()), (d, basis[i], basis[j], row)
    print("All basis squares lie in the torus")


def check_diagonals(terms):
    # Reduce the first three toral coordinates modulo (1,2,4).
    for i, j in combinations(X, 2):
        if weight[i] != weight[j]:
            continue
        row = {}
        for term in terms:
            for k, f in term[i][j].items():
                assert k < 4
                addto(row.setdefault(k, {}), f)
        p, q = row.get(1, {}).copy(), row.get(2, {}).copy()
        addto(p, row.get(0, {}), 2)
        addto(q, row.get(0, {}), 4)
        c = p.get((0,), 0)
        assert p == ({(0,): c} if c else {})
        assert q == ({(1,): c} if c else {})
        a, j0, u = basis[i]
        b, j1, v = basis[j]
        if (a, b, u, v) == ('v', 'v', 0, 1):
            assert c == 1
        if (a, b, u, v) == ('x', 'y', 0, (0, 1)):
            assert c == inv[j0]
    print("Diagonal image modulo t and lambda is generated by (z0,z1)")


def compute():
    if not __debug__:
        raise RuntimeError("Run without -O")
    table = Table()
    table.check()
    ad = table.ad
    terms = [[[{k: {(): f} for k, f in r.items()} for r in row] for row in ad]]
    print("degree C1 C2 rank(d1) rank(d2) dim(H2) new_relations")
    for d, expected in [(2, (212, 13443, 207, 13224, 12, 0)),
                        (4, (7, 1722, 7, 1715, 0, 1)),
                        (6, (0, 21, 0, 21, 0, 0)),
                        (8, (0, 0, 0, 0, 0, 0))]:
        step(ad, terms, d, expected)
    check_squares(terms)
    check_diagonals(terms)
    return terms


if __name__ == "__main__":
    compute()
