"""Ordinary action invariant in note 243, computed by stacked matrix ranks."""
from eight_table import add, total
from eight_ranks import Elimination
from rank6_profiles import new_witness, build, profile


def action_rank(E, ad):
    n = E.s + 1
    F = E.F
    H = Elimination(E)
    for i in range(n,len(ad)):
        for j in range(n,i):
            if E.wt[i] == E.wt[j]:
                H.insert(ad[i][j].copy())
    basis = list(H.rows.values()) + [{i:1} for i in range(n,len(ad))]
    assert len(basis) == 507
    # Compute squares on independent weights, then pass to E/L.
    witnesses = [E.idx['X',1<<b,0] for b in range(E.s)] + [E.idx['V',0,1]]
    sq = []
    for i in range(len(ad)):
        r = {}
        for k,t in enumerate(witnesses):
            add(r,k,total(F[c][ad[i][u].get(t,0)] for u,c in ad[i][t].items()))
        sq.append(H.reduce(r))

    def bracket(x,y):
        out = {}
        for i,c in x.items():
            for j,d in y.items():
                H.subtract(out,F[c][d],ad[i][j])
        return out

    def block(row,offset,v):
        # Keep squared entries for both matrices, preserving all ranks.
        for u,c in v.items():
            for a,d in sq[u].items():
                add(row,offset+a,F[F[c][c]][d])

    rows, complement = [], []
    small = Elimination(E)
    for x in basis:
        row = {}
        for j,y in enumerate(basis):
            block(row,n*j,bracket(x,y))
        r = len(small.rows)
        small.insert(row.copy())
        if len(small.rows)>r:
            complement.append(x)
        rows.append(row)
    q = len(complement)
    large = Elimination(E)
    for row,x in zip(rows,basis):
        for i,v in enumerate(complement):
            b = bracket(x,v)
            for j,w in enumerate(complement):
                block(row,n*(len(basis)+q*i+j),bracket(b,w))
        large.insert(row)
    return q, len(large.rows), len(large.rows)-q


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for name,target in [(('E',1),52),('D',54)]:
        E = new_witness(name)
        ad = build(E)
        assert profile(E,ad)==(2,21,14)
        q,r,d = action_rank(E,ad)
        print(name,'codim K =',q,'stacked rank =',r,'action rank =',d,flush=True)
        assert (q,r,d)==(21,21+target,target)


if __name__ == '__main__':
    run()
