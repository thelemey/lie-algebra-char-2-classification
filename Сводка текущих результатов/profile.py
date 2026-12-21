"""Кратности весов при действии максимального тора."""
from verify import *
def profile(z):
    d,r,h=z['d'],z['rank'],z['cert']['h']
    c,t=divmod(d-h,2**r-1)
    if t or h>c:return None
    L=[pack(a,d) for a in z['ad']]
    E=envelope(L,d)
    s=combine(E,z['cert']['T'][0])
    size=d*d-len(basis(bracket(1<<j,s,d) for j in range(d*d)))
    assert size==h*h+(2**r-1)*c*c,(z['i'],size,c,h)
    return dict(i=z['i'],h=h,c=c,comm=size,candidates=[h+c*(2**a-1) for a in range(r) if h+c*(2**a-1)>0])
if __name__=='__main__':
    out={}
    for i in range(60):
        z=read(f'results/{i}.json')
        f=profile(z)
        if f:
            out[i]=f
            assert all(len(v['H']) in f['candidates'] for v in z['cartan'])
    (ROOT/'weights.json').write_text(json.dumps(out,indent=1))
    print(len(out),'profiles')
