"""Audit exported tables with audit279.cpp, from the project directory."""
from rank277 import diag
from pathlib import Path
from tempfile import TemporaryDirectory
from model124 import export
import subprocess,sys

def read(path):
    T=[[{} for _ in range(508)] for _ in range(508)]
    for line in Path(path).read_text().splitlines():
        i,j,*v=map(int,line.split())
        assert 0<=i<j<508 and not T[i][j] and v and len(v)%2==0
        T[i][j]=T[j][i]=dict(zip(v[::2],v[1::2]))
        assert 2*len(T[i][j])==len(v)
    return T
def run(tag,file=None):
    print(tag,flush=True)
    if file is None:file='table279_'+tag+'.txt'
    exe='./audit279'
    with open(file) as f:
        subprocess.run([exe,'jacobi'],stdin=f,check=True)
    T=read(file)
    for a in range(1,8):
        for j in range(64*a-4,64*a+60):assert T[59][j]=={j:a}
    A,w=diag(T)
    with TemporaryDirectory() as d:
        path=Path(d)/'graded.txt'
        export(A,path)
        subprocess.run([exe,'rank'],input=(' '.join(map(str,w))+'\n').encode()+path.read_bytes(),check=True)
if __name__=='__main__':
    for t in sys.argv[1:] or list("ECDPM"):run(t)
