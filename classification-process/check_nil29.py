#!/usr/bin/env python3
"""Note 85. Test all positive degree cocycles for the 29-dimensional graded model."""
from itertools import combinations
import check_filtered31 as filtered
from check_exterior import basis, bits, contract, mul, xor, rank


def main():
    # Keep the top exterior form instead of the linear forms at weight zero.
    bases = [[1 << 7]] + [basis(3, a) for a in range(1, 8)]
    pairs = [(a, p) for a, block in enumerate(bases) for p in block]
    assert len(pairs) == 29
    pos = {}
    offset = 0
    for a, block in enumerate(bases):
        for mask in range(1 << len(block)):
            pos[a, xor(block[t] for t in bits(mask))] = mask << offset
        offset += len(block)
    R = range(29)
    wt = [a for a, p in pairs]
    deg = [next(bits(p)).bit_count()-1 for a, p in pairs]
    blocks = {(a, d): tuple(i for i in R if wt[i] == a and deg[i] == d)
              for a in range(8) for d in range(-1, 3)}
    filtered.R, filtered.wt, filtered.deg = R, wt, deg
    filtered.blocks, filtered.pos = blocks, pos
    filtered.triples = list(combinations(R, 3))
    filtered.mu = [[pos[a ^ b, contract(a ^ b, mul(p, q))] for b, q in pairs] for a, p in pairs]
    for h in (1, 2, 3):
        two, idx, slots, bb = filtered.space(h)
        rows = list(filtered.rows_for(h, idx, slots))
        if h == 1:
            rows.extend(filtered.constraints(two, idx, slots))
        r = rank(rows)
        zero = [1 << t for t, (i, j, k) in enumerate(two) if not wt[k]]
        r0 = rank(rows + zero)
        b = rank(bb)
        print('dim=29', h, 'C2 rank boundaries remaining zero-slots augmented',
              len(two), r, b, len(two)-r-b, len(zero), r0)
        assert r0 == r
        if h == 1:
            assert len(two) == r+b
            assert all(not ((x & y).bit_count() % 2) for x in bb for y in rows)
    assert not filtered.space(4)[0]


if __name__ == '__main__':
    main()
