"""Independent coordinate changes and negative tests of classify63.py."""
from itertools import permutations, combinations
from global_four import Data, at, dot, add, T, sq, total, scale
from check_class63 import models, change
from check_global_switch import adapt, choices, switched
from classify63 import classify, isomorphic


def transformed(D, data, cols, c):
    """Pull back by an invertible binary map, renormalize z, q, beta."""
    def vector(v):
        return tuple(total(x for x, b in zip(v, cols, strict=True) if b & mask) for mask in D.bit)

    def p(mask):
        return total(x for (i, j), x in zip(D.pairs, data) if mask & (1 << i) and mask & (1 << j))

    h, k, z, q = (tuple(at(f, t) for t in cols) for f in D.forms)
    G = Data(scale(h, 59), add(k, h, 107), add(scale(z, c), k, 28), add(q, h, 238))
    out = [T[c][p(cols[i]) if i == j else p(cols[i] ^ cols[j]) ^ p(cols[i]) ^ p(cols[j])]
           for i, j in D.pairs]
    for i, j in G.Midx:
        d = vector(G.K[j-2])
        m = total(T[b][d[t]] for (r, t), b in zip(D.Midx, data[10:], strict=True)
                  if cols[i] & D.bit[r])
        out.append(T[sq[c]][m])
    return G, out


def check():
    labels = set()
    moves = pairs = 0
    for name, (D, data, u, v) in models(range(256)):
        label = classify(D, data)
        assert tuple(map(str, label)) == tuple(name.split()), (label, name)
        assert label not in labels
        labels.add(label)
        if 'family' in name and label[-1] > 4:
            continue
        moved = change(D, data, [37+j for j in range(12)])
        L = adapt(D, moved)
        good = 0
        for a, rho in choices(L, 256):
            P = switched(L, a, rho)
            if any(not dot(P.base.forms[2], P.base.d(i, j, l))
                   for i, j, l in combinations(D.V, 3) if l != i ^ j):
                # The classifier is specified on the full-rank open set.
                try:
                    classify(P.base, P.data)
                except ValueError as exc:
                    assert 'triple' in str(exc)
                else:
                    raise AssertionError("Off-chart flag accepted")
                continue
            assert isomorphic((D, data), (P.base, P.data))
            pairs += 1
            good += 1
            if good == 2:
                break
        for j, cols in enumerate(permutations(D.bit), start=1):
            # Also add one column to its neighbour.
            cols = list(cols)
            cols[j % 4] ^= cols[(j+1) % 4]
            G, coeff = transformed(D, moved, cols, 7*j)
            assert classify(G, coeff) == label
            moves += 1
    assert len(labels) == 264
    bad = [0]*18
    bad[10] = 1
    try:
        classify(D, bad)
    except ValueError as exc:
        assert 'Cubic' in str(exc)
    else:
        raise AssertionError("Invalid parameters accepted")
    print("labels", len(labels), "binary and scale changes", moves, "switches", pairs)


if __name__ == "__main__":
    check()
