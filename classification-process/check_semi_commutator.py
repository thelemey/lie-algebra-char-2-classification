"""Note 189. Compare the ranks for s=3 and epsilon=0 over GF(256)."""
from check_semi_invariants import (
    src, quadratic_data, outer, reduce_vector, span, Cidx, A, G, ext
)
from check_semi_obstructions import checks


def test():
    count = 0
    for rank in (0,2):
        for i in G:
            x = ext(i,(17,33,71))
            src.w[i] = ((x,0,ext(i,(5,9,13)),0) if rank == 0
                        else (A[i],x,0,0))
            src.t[i] = 0
        count += checks()
        T = src.check(153)
        inside, residual, N, b = quadratic_data(T)
        O, first, second = outer(T, inside)
        assert b == len(N) == 3 and len(O) == 8
        assert (len(first),len(second)) == ((4,0) if not rank else (5,1))
        if rank:
            line = residual(second[0])
            assert line and not reduce_vector(
                line, span([{i:A[j] for i,j in enumerate(Cidx)}]))
        print("rank eta, dim O, dim O', dim O'':",rank,len(O),len(first),len(second),flush=True)
    print("All obstruction entries:",count)


if __name__ == "__main__":
    test()
