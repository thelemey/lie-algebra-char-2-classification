"""Повтор полного перебора на C++ в отдельном временном каталоге."""
import sys, tempfile, subprocess, json
from pathlib import Path
root=Path(__file__).resolve().parent
def read_lines(filename):
    return [list(map(int,s.split())) for s in (root/filename).read_text().splitlines()]
fin={row[0]:row for row in read_lines('finite.log')}
more={i:[a,b] for i,a,b in read_lines('more.log')}
more.update({58:read_lines('gn.log')[0],59:read_lines('su.log')[0]})
args=sys.argv[1:] or ['1','2','f4']
if args==['all']:args=[*fin,*more,'f4']
with tempfile.TemporaryDirectory() as workdir:
    work=Path(workdir)
    (work/'fin').mkdir()
    for arg in args:
        i=int(arg) if arg!='f4' else None
        name='h2_f4' if i is None else 'finite' if i in fin else 'count'
        exe=work/name
        if not exe.exists():
            subprocess.run(['g++','-O3','-std=c++17',str(root/(name+'.cpp')),'-o',str(exe)],check=True)
        if i is None:
            out=subprocess.check_output([exe],cwd=work,text=True)
            assert out.strip()==(root/'h2_f4.log').read_text().strip()
        else:
            assert i in fin or i in more,'Нет сохранённого результата для этого номера'
            obj=json.loads((root/'results'/f'{i}.json').read_text())
            data=' '.join(map(str,[obj['d']]+sum(obj['ad'],[])))
            out=subprocess.check_output([exe,str(i)],cwd=work,input=data,text=True)
            assert list(map(int,out.split()))==(fin[i] if i in fin else more[i])
        print(arg,'OK',out.strip(),flush=True)
