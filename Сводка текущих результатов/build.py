"""Сборка автономного HTML, CSV и JSON в папке с данными."""
from pathlib import Path
import json,csv
from html import escape as esc

def read(t):return Path(t).read_text(encoding='utf-8')
def load(t):return json.loads(read(t))
def lines(t):return [r.split('|') for r in read(t+'.txt').strip().splitlines()]
def nums(t):return [list(map(int,r.split())) for r in read(t).strip().splitlines()]
def key(i):return f'M{i:02}'
def join(a):return ', '.join(map(str,sorted(a)))
refs={x[0]:x[1:] for x in lines('refs')}
families=lines('families')
src=lines('models')
fin={r[0]:r[1:] for r in nums('finite.log')}
more={i:(a,b) for i,a,b in nums('more.log')}
more[58]=tuple(nums('gn.log')[0])
more[59]=tuple(nums('su.log')[0])
profiles=load('weights.json')
aut={0:'SL₂(k)',1:'G₂ из GG 3.1, dim 3',2:'G₁ из GG 2.1, dim 5',6:'PGL₃ ⋊ C₂',57:'PGL₃ ⋊ C₂',21:'Sp₆(k)',32:'PGL₅ ⋊ C₂',59:'PGL₅ ⋊ C₂',33:'F₄(k)',18:'k× ⋉ U₇, dim 8',30:'Aut k[x,y,z]/(x²,y²,z²) действует сопряжением',14:'Содержит образ Oᵢ(6)',39:'Gω, KKC 5.2',15:'Gω, KKC 5.2',47:'Gω, KKC 5.2',49:'Gω, KKC 5.2'}
tor={0:'В L только h. В E две орбиты.',1:'В L одна орбита E₀. В E см. раздел H₂ и замечание к GG 3.2.',2:'В L две орбиты. В E три слоя I¹,I²,I³ по GG 2.2.',6:'Одна ненулевая орбита, ранг матрицы 2.',57:'Как у A₂ после расширения.',21:'В L одна ненулевая орбита.',33:'В L одна ненулевая орбита.',32:'Ранги проекторов 2 и 4.',59:'Как у A₄ после расширения.',18:'См. GGRZ §§3,7. Рациональные орбиты выделены отдельно.'}
orb={0:'Две, kh и k(h+e).',1:'Прямые трёх типов и две орбиты при dim H=3. См. раздел H₂.',2:'Полные списки в п. 5 доказательств.',18:'Есть ≥3 орбит по размерности. Полный ответ над k не получен.',30:'Не более четырёх. Представители в п. 6 доказательств.'}
dername={0:'E ≅ oᵢ(3)/kI',6:'L',57:'L',21:'sp₆',33:'𝔣₄',14:'oᵢ(6)/kI',34:'oᵢ(8)/kI',7:'oᵢ(5)/kI',28:'oᵢ(7)/kI'}
crows=[]; frows=[]; checks=[]; alias={}; dimap={}; css=set(); nt=0
for si,pos,name,comm,cite in src:
    i=int(si); code=key(i); z=load(f'results/{i}.json');d=z['d'];r=z['rank'];e=z['e'];de=z['der'];p=profiles.get(str(i))
    alias[i]=name;dimap[i]=d;hd={len(v['H']) for v in z['cartan']}
    assert z['exact'] and len(z['cert']['T'])==len(z['cert']['C'])==r
    assert d==e-r+z['cert']['h']
    if pos!='—':css.add((d,int(pos)))
    if i in fin:
        a,l,ol,g,og,*sub=fin[i]
        pairs=[sub[h:h+3] for h in range(0,len(sub),3)]
        hd.update(b[0] for b in pairs)
        assert d<=16
        frows.append([name,d,a,join(hd),'\n'.join(f'dim {h} · {n:,} / {m:,}'.replace(',',' ') for h,n,m in pairs),sum(x[2] for x in pairs),l,ol,g,og,code,'EM CSS DB'])
    elif i in more:l=more[i][1]
    else:l='—'
    full=False;extra=''
    if p:
        assert hd<=set(p['candidates']),(i,hd,p)
        other=set(p['candidates'])-hd
        full=not other
        if other:extra='Не исключены '+join(other)
    if i in (0,2,20,54):
        assert hd=={1,2**(r-1)-1}
        full=True
    if i in (6,21,32,33,57,59):
        assert hd=={r}
        full=True;orb[i]='Одна над k, PA 5.5.'
    if i==30:
        assert hd=={3}
        full=True
    if i in (7,14,28,34):
        assert len(hd)==1
        full=True;orb.setdefault(i,'См. ортогональное разложение, п. 6.')
        aut.setdefault(i,'Содержит образ Oᵢ('+str({7:5,14:6,28:7,34:8}[i])+')')
        tor.setdefault(i,'Редукция к проекторам. См. Kap₃ и KL.')
    if i in [20,54]:tor[i]='См. параметризацию KL 6.2.'
    if full:nt+=1
    H=('Точно • ' if full else 'Есть • ')+join(hd)+('' if full else '\n'+extra)
    D=str(de)+' · '+dername.get(i,('L' if de==d else 'E' if de==e else 'E + '+str(de-e)+' доп.'))
    cssid=str(d)+'.'+pos if pos!='—' else '—'
    goodref=' '.join(dict.fromkeys((cite+' '+('CSS DB ' if i!=56 else '')+'PR').split()))
    prof=(str(p['h'])+' + '+str(2**r-1)+' × '+str(p['c'])) if p else 'Нулевой вес '+str(z['cert']['h'])
    crows.append([name,d,r,H,D,aut.get(i,'—'),tor.get(i,'—'),'F₂',orb.get(i,'—'),e,prof,comm,code,cssid,goodref])
    checks.append([name,code,d,e,r,de,' → '.join(map(str,z['outer']))+(' ↻' if z['outer'][-1] else ''),str(z['cert']['mask']),str(z['cert']['h']),p['comm'] if p else '—',l,more.get(i,['—'])[0]])
restr=[]
def rr(d,no,i,m):
    assert d==dimap[i]*m and (d,no) not in css
    css.add((d,no))
    z=load(f'results/{i}.json')
    restr.append([f'Res(F₂^{m}/F₂) {alias[i]}',d,f'{d}.{no}',key(i),m,f'{m} × {dimap[i]}',m*z['rank'],m*z['der'],'CSS VL' if d<=9 else 'CSS'])
for m,no in enumerate([1,1,1,5,1,2,3,1,18],2):rr(3*m,no,0,m)
for m,a,b in [(2,4,5),(3,3,4),(4,2,3)]:
    rr(m*7,a,2,m);rr(m*7,b,1,m)
for d,no,i,m in [(16,6,6,2),(24,4,6,3),(24,5,57,3),(20,1,7,2),(30,6,7,3),(28,4,21,2),(28,5,11,2),(28,6,10,2),(28,7,9,2)]:rr(d,no,i,m)
for no,i in enumerate([20,15,16,17,14,18,5,3,13,19,4],7):rr(30,no,i,2)
restr.sort(key=lambda t:(t[1],int(t[2].split('.')[1])))
assert css=={(d,i+1) for d,n in [(3,1),(6,1),(7,2),(8,2),(9,1),(10,1),(12,1),(14,6),(15,12),(16,6),(18,1),(20,1),(21,4),(24,6),(26,1),(27,1),(28,7),(30,18),(31,14)] for i in range(n)}
assert (len(src),len(css),nt,len(frows),len(families),len(refs),len(restr))==(52,86,20,26,42,35,35)
other=[]
def extra(a,b,c,d,e):other.append([a,b,c,d,e])
extra('V₆(a,s) Шена','14','Литературная запись','В заключении KK14 вопрос о совпадении с L₁ либо L₂ оставлен без ответа. Условия параметров и простоты требуют проверки по оригиналу Шена.','KK14')
extra('L(a,b) в P(4)','15','Тезисы','a:b — проективный параметр. Проверять отдельно a=0, b=0 и общий случай. Предупреждение в методике.','RKK KK25')
extra('Sₙ из §3 GG31','2(2^(3n)−1)','Статья, следствие 3.1','Задана через преобразования d. Отличие от специальной серии требует отдельного анализа.','GG31')
extra('Lₙ из §3 GG31','4(2^(3n)−1)','Статья, теорема 3.1','Заявлен ранг 3n. Из-за расхождения при n=1 не объединена с 31-мерной моделью.','GG31')
extra('𝒢ℒ(n,m) Гришкова','n·2^(nm)','Рукопись, теорема 1','Автор указывает ранг nm. При n=1 формулу простоты нельзя автоматически переносить на полную Витта. Проверять определение и изоморфизмы с W отдельно.','GM BE')
extra('SW(m,n), ℰ₂(m)','(n−1)(2^(nm)−1)','Рукопись, лемма 4 и теорема 3','Для n>2 заявлена серия, при n=3 сопоставляется с ℰ₂(m). Равенство размерностей со специальной серией не решает задачу изоморфизма.','GM')
extra('Фильтрованные P(s; m,ω)','Зависит от ω','Семейство конструкций','Проверять нормальные формы и классы флагов по KKC, K3 и KK25. Одних высот недостаточно.','KKC K3 KK25')
extra('Контактные K и Q','По модели','Проверка названий','Конкретные Q приведены у M06, M27, M52. В BE §6 сопоставление простых факторов K с H имеет статус гипотезы.','BE CSS')
extra('me, версия Брауна','Идеал 14 при N=(1,1,1,2,2)','Простая часть продолжения','B20 §23.1. Указанная размерность относится к простому идеалу в продолжении размерности 17.','B20 BR')
for a,s in [('vle(7), vle(9), ṽle(9)','3'),('kas(7), kas(10), kas(8)','7'),('k̃as(7)','3'),('mb(9), mb₃(11), mb₂(11)','5'),('kle(15), kle₂(20), kle₃(20), k̃le(15)','5'),('vas(8)','4')]:
    extra(a,'Зависит от N','Указатель, B20, табл. 25.5',f'Число свободных параметров вектора высот по источнику равно {s}. Числа в скобках обозначают переменные. Для конечных высот следует выбрать простой идеал или фактор согласно §§17–24.','B20 B16')
sections={}
out=[]
def table(slug,title,desc,cols,data,widths,links=True,filters=False):
    cols=cols.split('|')
    assert len(widths)==len(cols)
    sections[slug]=dict(title=title,columns=cols,rows=data)
    def cell(x,j):
        raw=str(x)
        if links and j==len(cols)-1:
            assert all(k in refs for k in raw.split()),raw
            return ''.join(f'<a class="cit" href="#ref-{t}" title="{esc(refs[t][0])}">{t}</a>' for t in raw.split())
        txt=esc(raw).replace('\n','<br>')
        if raw.startswith('Точно •'):txt='<span class="ok">Все</span> '+txt[8:]
        if raw.startswith('Есть •'):txt='<span class="partial">Есть</span> '+txt[7:]
        if raw=='—':txt='<span class="na">—</span>'
        return txt
    sizes=''.join(f'<col style="width:{w}px">' for w in widths)
    header=''.join(f'<th>{esc(h)}</th>' for h in cols)
    trs=[]
    for row in data:
        assert len(row)==len(cols),(slug,row)
        trs.append('<tr>'+''.join(f'<td>{cell(v,j)}</td>' for j,v in enumerate(row))+'</tr>')
    opts=''
    if filters:
        opts='<select aria-label="Размерность" class="dim"><option value="">Любая dim L</option>'+''.join(f'<option>{d}</option>' for d in sorted({v[1] for v in data}))+'</select>'
    if slug=='catalog':opts+='<select aria-label="Ранг" class="rank"><option value="">Любой TR</option>'+''.join(f'<option>{d}</option>' for d in range(2,7))+'</select><select aria-label="Полнота" class="status"><option value="">Все ответы по H</option><option value="Точно">Все размеры H</option><option value="Есть">Частичные</option></select>'
    out.append(f'''<section id="{slug}"><h2>{title}</h2><p>{desc}</p><div class="tools"><input type="search" aria-label="Поиск по таблице" placeholder="Поиск по всем столбцам">{opts}<span class="total">{len(data)} строк</span><button class="reset">Сбросить</button><button class="download">Скачать CSV ↓</button></div><div class="box" tabindex="0"><table style="width:{sum(widths)}px"><colgroup>{sizes}</colgroup><thead><tr>{header}</tr></thead><tbody>{''.join(trs)}</tbody></table></div></section>''')
table('catalog','Модели над алгебраически замкнутым полем k','Все модели заданы над F₂. Здесь инварианты указаны <b>после расширения до k</b>. «Все» означает, что список размерностей H исчерпывающий. «Есть» отделяет установленные значения от оставшихся кандидатов. Справа находятся источники, коды и отождествления. Отдельно разобраны <a href="#h2">орбиты для H₂</a> и <a href="#iso">два изоморфизма</a>.','Алгебра Ли L|dim L|TR|dim H в L|Der(L), dim и описание|Aut(L) над k|Торальные элементы|Поле модели|H / Aut(k)|dim E|Веса T на L|Модель и совпадения|Код|CSS|Источники',crows,[196,63,54,164,141,174,226,82,193,66,138,318,64,76,176],True,True)
table('finite','Орбиты над полем из двух элементов','Точные результаты для указанных моделей. В распределении по H перед косой чертой стоит число подалгебр, после неё число орбит. В столбцах L и E учтены только ненулевые D²=D. Архив содержит представителей <b>каждой</b> орбиты.','Алгебра Ли L|dim L|Порядок Aut|dim H|Подалгебры H / орбиты|Орбит H всего|Тор. в L|Орбит в L|Тор. в E|Орбит в E|Код|Сверка',frows,[202,63,95,85,191,82,79,85,80,85,62,136],True,True)
table('families','Серии и отдельные конструкции','M=Σmᵢ. Параметры, модели и синонимы могут пересекаться. В фигурных скобках указан полный набор размерностей. Gω и ограничения (5.1) разобраны в <a href="#audit">методике</a>. Индекс ᵢ в ортогональных обозначениях указывает на форму I.','Алгебра Ли L|dim L|TR|dim H|Der(L)|Aut(L) над k|Торальные элементы|Поле модели|Орбиты H|Условия и совпадения|Источники',families,[209,131,112,152,188,153,206,125,124,305,156])
table('check','Вычисленные инварианты и сертификаты','Столбец X даёт десятичную битовую маску свидетеля максимального тора в базисе E. Даны размерность нулевого веса h и размерность централизатора S в End(L). Ряд коммутантов Out начинается с dim(Der/L), ↻ обозначает стабилизацию. Последние два счётчика относятся к <b>L над F₂</b>.','Алгебра Ли L|Код|dim L|dim E|TR|dim Der|Ряд Out|Маска X|h|dim C в End|D²=D ≠0|D²=0, D≠0',checks,[220,64,68,68,55,78,148,190,52,87,86,109],False)
table('res','Ограничение скаляров до F₂','Обозначение F₂^m читается как поле из 2ᵐ элементов. После расширения до k каждая строка распадается в прямую сумму m простых идеалов — по одному на каждое вложение поля. Указана кратность × размерность идеала. TR и размерность Der этой суммы складываются.','Алгебра над F₂|dim L|CSS|Модель|m|Над k|TR суммы|dim Der суммы|Источники',restr,[307,70,80,84,66,108,97,128,117],True,True)
table('other','Указатель конструкций для дальнейшей сверки','Здесь отдельно собраны параметры из рукописей, неоднозначные отождествления и серии, зависящие от выбора простого фактора. Строки не прибавлены к числу проверенных моделей.','Название|Размерность|Статус|Граница утверждения|Источники',other,[221,165,208,433,158])
obj={'tables':sections,'references':refs}
Path('catalogue.json').write_text(json.dumps(obj,ensure_ascii=False,indent=2),encoding='utf-8')
Path('csv').mkdir(exist_ok=True)
def write_csv(name,data):
    with open(f'csv/{name}.csv','w',encoding='utf-8-sig',newline='') as dest:
        csv.writer(dest,delimiter=';',quoting=csv.QUOTE_ALL).writerows(data)
for name,tab in sections.items():write_csv(name,[tab['columns']]+tab['rows'])
write_csv('references',[['Код','Название','Использование','Ссылка']]+[[k]+v for k,v in refs.items()])
out.extend([read('h2.html'),read('iso.html'),read('math.html')])
out.append('<article id="refs"><h2>Источники и границы использования</h2><div class="refs">'+''.join(f'<div id="ref-{k}"><b>{k}</b><div><a target="_blank" rel="noopener" href="{esc(u)}">{esc(a)} ↗</a><p>{esc(b)}</p></div></div>' for k,(a,b,u) in refs.items())+'</div></article>')
Path('Lie_char2_RU.html').write_text(read('style.html').replace('@@CONTENT@@',''.join(out)).replace('@@DATA@@',json.dumps(obj,ensure_ascii=False).replace('</','<\\/')),encoding='utf-8')
print('OK', {k:len(v['rows']) for k,v in sections.items()})
