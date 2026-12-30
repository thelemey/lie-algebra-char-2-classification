"""Regenerate the second torus, change of basis and inverses for Note 212."""
from check_model59 import ROOT, build
from model59 import addto, bracket, inv, scalar, weight


def inverse(matrix):
    n = len(matrix)
    a = [dict(row) for row in matrix]
    b = [{j: 1} for j in range(n)]
    for j in range(n):
        k = next(i for i in range(j, n) if j in a[i])
        c = inv[a[k][j]]
        for m in (a, b):
            m[k], m[j] = m[j], m[k]
            m[j] = scalar(c, m[j])
        for i in range(n):
            if i != j and j in a[i]:
                addto(b[i], b[j], a[i][j])
                addto(a[i], a[j], a[i][j])
    assert a == [{j: 1} for j in range(n)]
    return b


def chunk(row):
    assert len(row) <= 6
    v = [8*i+c for i, c in sorted(row.items())] + [0]*(6-len(row))
    return f"({tuple(v[:3])},{tuple(v[3:])})".replace(" ", "")


def packed(row):
    return "(" + ",".join(hex(sum(1 << i for i, c in row.items() if c >> j & 1))
                          for j in range(3)) + ")"


def array(rows, sep=","):
    return "![" + sep.join(rows) + "]"


def render():
    tab = build()
    tor = [{0: 1}, {1: 1}, {2: 1, 1: 4, 27: 1, 28: 2}]
    v = [[] for _ in range(7)]
    for i in range(3, 59):
        a = weight[i]
        y = bracket(tab, {27: 1, 28: 2}, {i: 1})
        addto(y, {i: 1}, 5 if a & 2 else 1)
        v[a-1].append(y)
    assert all(len(block) == 8 for block in v)

    return render_basis(tab, tor, v, [0, 1, 2], [2, 0, 1])


def render_basis(tab, tor, v, pivots, order):
    def coordinates(u, w):
        y = bracket(tab, u, w)
        c = {}
        for r in order:
            j = pivots[r]
            if j in y:
                c[r] = y[j]
                addto(y, tor[r], c[r])
        assert not y
        return c

    inner = []
    dual = []
    for a, block in enumerate(v):
        g = [[coordinates(u, w) for w in block] for u in block]
        inner.append([[
            {j: c[r] for j, c in enumerate(row) if r in c}
            for r in range(3)] for row in g])
        dual.append([])
        for b in range(7):
            mat = []
            for row in inner[-1]:
                y = {}
                for r in range(3):
                    if (b+1) >> r & 1:
                        addto(y, row[r])
                mat.append(y)
            if a == b:
                assert not any(mat)
                dual[-1].append([{} for _ in block])
            else:
                dual[-1].append(inverse(mat))
    sep = ",\n    "
    s = "def tor : J → Chunk :=\n  " + array(map(chunk, tor)) + "\n\n"
    s += "def roots : A → F → Chunk :=\n  " + array(
        (array(map(chunk, block)) for block in v), sep) + "\n\n"
    s += "def back : I → Row :=\n  " + array(
        map(packed, inverse(tor + sum(v, []))), sep) + "\n\n"
    for name, ty, table in [("inner", "A → F → J", inner), ("dual", "A → A → F", dual)]:
        s += f"def {name} : {ty} → Row :=\n  " + array(
            (array((array(map(packed, row)) for row in block), ",\n      ")
             for block in table), sep) + "\n\n"
    return s


if __name__ == "__main__":
    import sys
    path = ROOT / "LieCharTwo" / "ModelTorus59.lean"
    source = path.read_text(encoding="utf-8")
    before, after = source.split("-- BEGIN DATA\n")
    data, tail = after.split("-- END DATA\n")
    expected = render()
    if sys.argv[1:] == ["--write"]:
        path.write_text(before + "-- BEGIN DATA\n" + expected + "-- END DATA\n" + tail,
                        encoding="utf-8")
    elif data != expected:
        raise SystemExit("Incorrect basis, toral coordinates or inverses for Note 212")
    else:
        print("Recovered the basis of 59, all 448 toral brackets and 42 inverse matrices")
