"""Изоморфизм N1(n)' -> P(n,1)' для нечётных n. Базисы от 1 до 2^n-2."""
from iso import *
def models(n):
    w=(1<<n)-1
    def N(x,y):
        if x==y:return 0
        if x.bit_count()&y.bit_count()&1 or (x&y).bit_count()%2:
            return 1<<((x^y)-1)
        return 0
    def P(x,y):
        if x!=y and (x&y).bit_count()==1:return 1<<((x^y)-1)
        return 0
    def Y(x):
        return sum(1<<(i-1) for i in range(1,w) if (i&x)==i)
    B=[Y(i)^(Y(w^i) if i.bit_count()%2 else 0) for i in range(1,w)]
    Ntab=[[N(x,y) for y in range(1,w)] for x in range(1,w)]
    Ptab=[[P(x,y) for y in range(1,w)] for x in range(1,w)]
    iso(Ntab,Ptab,B)
    print(n, 'OK')
    return Ntab,Ptab,B
def permutation(A,B):
    S=[i for i,row in enumerate(B) if sum(map(bool,row))==22]
    for J in combinations(S,5):
        M=[0]*31
        for i,j in enumerate(J):M[1<<i]=1<<j
        for i,j in combinations(range(5),2):M[(1<<i)^(1<<j)]=B[J[i]][J[j]]
        if len(set(M))!=16:continue
        for k in range(1,31):
            if M[k]:continue
            for x in range(1,31):
                if not M[x]:continue
                y=x^k
                if y==31 or not M[y] or not A[x-1][y-1]:continue
                M[k]=B[M[x].bit_length()-1][M[y].bit_length()-1]
                if M[k]:break
        for k in range(1,31):
            if M[k]:continue
            candidates=[u for u,row in enumerate(B) if sum(map(bool,row))==sum(map(bool,A[k-1])) and
              all(bool(row[t.bit_length()-1])==bool(A[k-1][v-1]) for v,t in enumerate(M) if t)]
            if len(candidates)==1:M[k]=1<<candidates[0]
        if 0 in M[1:]:continue
        try:iso(A,B,M[1:])
        except AssertionError:continue
        return M[1:]
    raise ValueError('order')
if __name__=='__main__':
    for n in (5,7):
        tab1,tab2,M=models(n)
        if n==5:
            B=read('results/53.json')['ad']
            P=read('results/39.json')['ad']
            assert tab2==P
            U=permutation(tab1,B)
            M=[M[U.index(1<<i)] for i in range(30)]
            iso(B,P,M)
            print('53 -> 39 verified')
            (ROOT/'N1-5.json').write_text(json.dumps(M))
