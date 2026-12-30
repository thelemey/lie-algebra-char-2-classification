"""Note 266. Degree scalings and Lie generation of z from each K.
Uses model124.py, negative124.py and graded59_257.txt. Run without -O.
"""
from model124 import read_even, rank, std, bracket, combinations
from negative124 import F as minus, squares

degree = [-2] + [-1]*6 + [0]*15 + [1]*16 + [2]*15 + [3]*6

def verify(table, sign):
    deg = degree + [sign]
    for i, j in combinations(range(60), 2):
        assert all(deg[k] == deg[i]+deg[j] for k in table[i][j])
    for i in range(59):
        assert all(deg[k] == 2*deg[i] for k in squares[i])

    if sign == 1:
        K = [std[i] for i in range(59) if i not in (1, 2, 3, 7, 8)]
        K.append({7: 1, 8: 2})
        assert table[12][23] == {28: 1, 59: 3}
        assert all(std[i] in K for i in (12, 23, 28))
        # Standard square on this toral combination has no central term.
        assert not table[7][8]
    else:
        K = [std[i] for i in range(59) if i not in (0, 2, 3, 4)]
        assert table[1][14] == {3: 1, 6: 3}
        assert bracket(table, std[10], table[1][14]) == {59: 2}
        assert all(std[i] in K for i in (1, 10, 14))
    assert rank(K) == 55
    # In fact K generates the whole of F, not just its centre.
    D = K[:]
    while True:
        n = len(D)
        for x, y in combinations(D[:], 2):
            v = bracket(table, x, y)
            if v and rank(D+[v]) > len(D):
                D.append(v)
        if n == len(D):
            break
    assert len(D) == 60
    print("degree of z", sign, "homogeneous brackets and noncentral squares OK",
          "dim K", len(K), "generated dimension", len(D))

if __name__ == "__main__":
    verify(read_even(), 1)
    verify(minus, -1)
