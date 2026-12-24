# Верификация классификации простых алгебр Ли в характеристике 2

Проект Lean 4.37.1 и Mathlib v4.37.1. Исходная математика — [записки 01–91](../classification-process/README.md), [каталог моделей](../%D0%A1%D0%B2%D0%BE%D0%B4%D0%BA%D0%B0%20%D1%82%D0%B5%D0%BA%D1%83%D1%89%D0%B8%D1%85%20%D1%80%D0%B5%D0%B7%D1%83%D0%BB%D1%8C%D1%82%D0%B0%D1%82%D0%BE%D0%B2/README.md) и [работы о ранге 3](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203). Базовая редакция — [132fec6](https://github.com/thelemey/lie-algebra-char-2-classification/tree/132fec6a1c410f39d0d6f67985378d2864f26dec).

## Текущий статус

**Классификация в Lean ещё не доказана.** [Targets.lean](Targets.lean) содержит открытые теоремы с явным `sorry`. Библиотека [LieCharTwo](LieCharTwo.lean) их не импортирует. [Audit.lean](Audit.lean) печатает аксиомы каждой теоремы библиотеки и конструкции `Characters.forms`.

**Lean 4.37.1 с Mathlib проверил 123 декларации (122 теоремы и конструкцию `Characters.forms`). В файле целей остаются 13 прямых заглушек. Две независимые предпосылки записки 22 теперь вынесены в отдельные цели.** В Lean Web проверен общий текст модулей без заглушек. Отдельно проверены формулировки целей. Аудит всех доказанных теорем через `#print axioms` показал только `propext`, `Classical.choice`, `Quot.sound`. Сборка отдельных файлов через Lake в этой среде пока не запускалась.

| Файл | Доказано или определено |
|---|---|
| [Envelope](LieCharTwo/Envelope.lean) | Квадрат дифференцирования, минимальность 2-оболочки, $[E,\operatorname{Der}L]\subseteq\operatorname{ad}L$, сложение весов |
| [Frame](LieCharTwo/Frame.lean), [Models](LieCharTwo/Models.lean) | Определения торальных базисов, ранга, кратностей, классов, списков и моделей ранга 2 |
| [Weights](LieCharTwo/Weights.lean) | Инъективность $\operatorname{ad}$ для простой алгебры, $E_a=\operatorname{ad}(L_a)$ при $a\ne0$, коммутативность $C$ при $H=0$, проекторы, прямая сумма и формула размерности |
| [Odd](LieCharTwo/Odd.lean), [Support](LieCharTwo/Support.lean) | Лемма $W+[W,W]=L$ при $W\ne0$ и $[L,W]\subseteq W+[W,W]$, верность действия. Применение к внешнему классу координатной гиперплоскости и формула размерности при произвольном носителе |
| [RankTwo](LieCharTwo/RankTwo.lean) | `rank_two_support` даёт все три ненулевых веса для **любого** двумерного базиса такого тора в простой алгебре. `rank_two_bound_of_flag` выводит ограничение из двух явно указанных условий |
| [FlagPairs](LieCharTwo/FlagPairs.lean) | [22, §1](../classification-process/22-flag.md). Из треугольных соотношений (1) следует $2^m\mid\dim W$. При $\dim W=2^m$ доказана неприводимость системы |
| [IsotropicFlag](LieCharTwo/IsotropicFlag.lean) | [22, §2](../classification-process/22-flag.md). Из невырожденной знакопеременной формы и строго треугольного самосопряжённого семейства получены изотропный флаг с партнёрами и чётность |
| [OddPair](LieCharTwo/OddPair.lean) | Если два оператора меняют слагаемые местами и $EF+FE=I$, то размерности слагаемых равны. Поле произвольно |
| [RootForms](LieCharTwo/RootForms.lean) | [22, §§2–4](../classification-process/22-flag.md). Из данных [03, §4](../classification-process/03-support-dichotomy.md) выведены перенос формы, равнократность, чётность, делимость, $d\in\{2,4,8\}$, внутренность тора и неприводимость при $d=8$ |
| [ZeroTwo](LieCharTwo/ZeroTwo.lean) | Для любого двумерного тора с $H=0$ доказаны $d=1$ и $\dim L=3$, без максимальности и переключений |
| [Radical](LieCharTwo/Radical.lean) | [03, §4](../classification-process/03-support-dichotomy.md) в ранге 2. Смешанные скобки порождают третий вес. Для симметричной формы, инвариантной на тройках различных ненулевых весов, ненулевость хотя бы одного корневого ограничения влечёт невырожденность всех трёх |
| [Characters](LieCharTwo/Characters.lean) | Из скалярных частей действия $H$ выведены аддитивность по весам, обнуление на $[H,H]$, существование корневых форм и все численные выводы 22 при явной структурной гипотезе |
| [Spectrum](LieCharTwo/Spectrum.lean) | Для тора наибольшей размерности любого ранга в 2-оболочке каждый элемент $C$ имеет не более одного собственного значения на фиксированном ненулевом весе |
| [Engel](LieCharTwo/Engel.lean) | Теорема Энгеля для семейства операторов. В ранге 2 из одной общей собственной прямой действия $H$ в $X_a$ выведено условие `strict` на всём $X_a$ |
| [Sections](LieCharTwo/Sections.lean) | В ранге 2 доказаны $H=J_a+J_b$, оценка для $[H,H]$, существование собственной прямой при `SingularSections` и построение характеров при `SingularSections` и `Active` |
| [LocalTwo](LieCharTwo/LocalTwo.lean) | Разрешимость сечений влечёт `SingularSections`. Внутренность одного базисного оператора влечёт `Active`. Из этих условий следуют все численные выводы 22 и внутренность всего тора |
| [Inactive](LieCharTwo/Inactive.lean) | При `¬T.Active` доказана равнократность для данного тора без разрешимости сечений. В общем случае для равнократности достаточно `T.Active → T.SingularSections` |
| [Arithmetic](LieCharTwo/Arithmetic.lean) | Арифметическое следствие 22 и точная эквивалентность восьми строк [31](../classification-process/31-rank-three-sections.md) числовым условиям [check_sections.py](../classification-process/check_sections.py). Реализуемость строк и исключение одной из них в 78 требуют отдельных аргументов |
| [Charts](LieCharTwo/Charts.lean) | Заданы одновременные переходы, рациональные карты и условия охвата. Доказаны нижняя граница размерности при $H\ne0$ и выбор меньшего из двух уже обоснованных ограничений |
| [Jacobi14](LieCharTwo/Jacobi14.lean) | Тождество одной координаты из [14, §2](../classification-process/14-rank-three.md) после устранения знаменателей. Связь со скобкой (1), зависимые тройки и простота остаются открытыми |

### Почему в двумерном случае присутствуют все веса

Пусть отсутствует вес $a$, причём $a_i=1$. Для ненулевого $b$ с $b_i=0$ сложение с $b$ меняет местами два индекса с координатой $i$, равной единице. У каждой возможной скобки $[X_b,X_c]$ при $c_i=1$ либо вход $X_c$, либо выход $X_{b+c}$ нулевой. Поэтому $X_b$ централизует внешний класс, откуда $X_b=0$ по верности. Остаётся не более одного ненулевого веса. На нулевом и этом единственном весе два тороидальных оператора линейно зависимы с одними и теми же коэффициентами. Разложение в прямую сумму даёт зависимость на всей алгебре вопреки определению базиса.

### Записка 22

**Численная часть доказана с двумя открытыми предпосылками для $H\ne0$.** При $H=0$ результат доказан полностью. Для равнократности достаточно одной леммы `rankTwoSections`. Для чётности при $d>1$ и делимости дополнительно требуется `rankTwoActive`. Их формулировки в [Targets.lean](Targets.lean) используют два определения из [Sections](LieCharTwo/Sections.lean).

| Условие | Что требуется | Что уже доказано |
|---|---|---|
| `SingularSections` | Для каждого $a\ne0$ и каждого $t\in J_a=[X_a,X_a]$ оператор $\operatorname{ad}t$ имеет ненулевое ядро на $X_a$ | Достаточно, чтобы каждое $X_a$ содержалось в разрешимой подалгебре. Переход от ранга к разрешимости в [03, §1](../classification-process/03-support-dichotomy.md) использует результат Скрябина |
| `Active` | Для некоторого $a\ne0$ существует $t\in H$ с ненулевым собственным значением на $X_a$ | Достаточно внутренности одного базисного оператора тора. Для произвольного тора остаётся разобрать нильпотентную ветвь [15](../classification-process/15-nil-action.md) и переход между торами в [22, §3](../classification-process/22-flag.md) |

Теорема [Frame.numeric_active](LieCharTwo/LocalTwo.lean) выводит из двух условий равнократность, чётность, $2^{d/2}\mid 2d$, $d\in\{2,4,8\}$ и $T\subseteq\operatorname{ad}L$. В `Frame.numeric_inner` достаточно разрешимых сечений и одного внутреннего базисного оператора. [Frame.numeric](LieCharTwo/Characters.lean) объединяет ветви и допускает также $d=1$. Ни общая теорема 07 о равнократности, ни классификация 26 в выводе не используются.

**Как строятся характеры.** Для трёх различных ненулевых весов $a,b,c$ доказано
$$
H=J_a+J_b=J_a+J_c,\qquad [H,H]\subseteq J_a+(J_b\cap J_c).
$$
На $X_a$ элементы $J_a$ нильпотентны по `SingularSections` и единственности собственного значения. Для $J_b\cap J_c$ нильпотентность переносится с $X_b$ и $X_c$ на их скобки. Теорема Энгеля дважды даёт ненулевое общее ядро. На нём действие $H$ коммутативно, поэтому есть общая собственная прямая. В `characters_of_sections` это даёт нужные характеры, а `Active` обеспечивает ненулевость хотя бы одного из них.

При $H\ne0$ нужны линейные функционалы $r_a$ на $H$ для каждого $a\ne0$. В Lean они продолжены на $L$, вне $H$ значения несущественны. Поля структуры имеют следующий смысл.

- `strict` означает, что все $\operatorname{ad}h|_{X_a}-r_a(h)I$ строго понижают одну фильтрацию $X_a$.
- `own` означает $r_a([X_a,X_a])=0$.
- `active` требует $r_a(h)\ne0$ хотя бы для одной пары $a,h$.

Из этих условий доказаны $r_{a+b}=r_a+r_b$ на $H$ для различных ненулевых весов и $r_a([H,H])=0$. Для аддитивности достаточно найти первую пару уровней фильтраций с ненулевой скобкой. Формы определяются равенством $B_b(x,y)=r_a([x,y])$ для различных ненулевых $a,b$. Независимость от выбора $a$, знакопеременность, инвариантность и невырожденность доказаны.

**Максимальность и триангулируемость.** `Frame.single` доказывает единственность собственного значения без предположений о триангулируемости. Два разных значения на одном весе можно нормировать до 0 и 1. Среди таких операторов $D$ из $C$ выбирается оператор минимального ранга $D^2-D$. Если этот ранг положителен, собственный вектор в образе даёт поправку $D+s(D^2-D)$ с меньшим рангом отклонения от идемпотентности. Полученный идемпотент расширил бы тор. Поэтому одной общей собственной прямой в $X_a$ достаточно для `strict`. Сдвинутые операторы нильпотентны и образуют алгебру Ли, так что теорема Энгеля даёт общую фильтрацию.

**Ветвь $H=0$ закрыта.** Зафиксируем разные ненулевые веса $a,b$. На $X_b$ коммутируют операторы $\operatorname{ad}x\operatorname{ad}y$ для $x,y\in X_a$, поскольку $[X_a,X_a]=0$. Пусть $ku$ — их общая собственная прямая. Тогда
$$
I=ku+[X_a,u]+[X_b,[X_a,u]]
$$
устойчиво под $X_a$ и $X_b$ по Якоби и обнулению однокорневых скобок. Эти два пространства порождают $L$, так что $I=L$ по простоте. Проекция на $X_b$ даёт $X_b=ku$. Это прямое доказательство не использует [15](../classification-process/15-nil-action.md) и не требует максимальности тора. При $H\ne0$ из нильпотентности действия $H$ зануление однокорневых скобок не следует формально.

**§1 доказан.** В Lean используется индукция по размерности. Для собственного значения $\lambda$ оператора $E_1$ положим $D=E_1-\lambda I$. Из $DF_1-F_1D=I$ получаем сечение $F_1$ отображения $D:\ker D^2\to\ker D$. Поэтому
$$
\dim W=\dim\operatorname{im}D^2+2\dim\ker D.
$$
На первом слагаемом сохраняются все пары, поскольку в характеристике 2 квадрат $D^2$ коммутирует с $F_1$. На $\ker D$ остаются $m-1$ пар. Оба пространства имеют меньшую размерность. Ограничение на произвольное общее инвариантное подпространство даёт также утверждение §4 о неприводимости для четырёх пар на пространстве размерности 16.

**§2, линейная алгебра.** В устойчивом изотропном $U$ следующий вектор выбирается из $U^\perp\setminus U$ на первом возможном уровне общей фильтрации. Все его образы лежат в $U$. Из $(U^\perp)^\perp=U$ находится партнёр в $U^\perp$. Для (1) достаточно верхней треугольной части матрицы спариваний. Если размерность нечётна, та же конструкция дала бы изотропное пространство размерности больше половины.

**Равнократность в нильпотентной ветви.** Теорема [Frame.uniform_inactive](LieCharTwo/Inactive.lean) рассматривает один фиксированный тор максимальной размерности. Если у $H$ нет ненулевых собственных значений на ненулевых весах, в каждом $X_a$ есть общий ненулевой нуль $H$. На подпространстве таких нулей операторы из $C$ коммутируют, так как $[C,C]\subseteq\operatorname{ad} H$. Возьмём их общий собственный вектор $v$.

Если все однородные квадраты убивают $v$, то $D v\in [L,v]$ для всех $D$ минимальной 2-оболочки. Это доказывается поляризацией и индукцией по построению оболочки в `orbit_inner`. Проекция $[L,v]$ на $X_a$ нулевая, но некоторый базисный оператор тора фиксирует $v$. Поэтому для некоторого $x\in X_b$ квадрат $(\operatorname{ad} x)^2$ имеет на $v$ ненулевое собственное значение. Вектор $[x,v]$ имеет то же собственное значение. По `single` оператор $\operatorname{ad}x$ инъективен в обоих направлениях между $X_a$ и $X_{a+b}$. У каждого из трёх ненулевых весов есть отличный от него вес той же кратности, откуда все кратности равны.

**Равнократность при наличии форм.** Лемма `odd_pair_eq` сравнивает два слагаемых по одной паре. На стабильном образе $FE$ инъективен $E$, на обобщённом ядре $FE$ инъективен $F$. Их образы попадают соответственно в образ и ядро той же степени $EF$ на соседнем слагаемом. Затем слагаемые меняются местами.

**Радикалы из [03, §4](../classification-process/03-support-dichotomy.md).** Если $D_a$ — радикал ограничения формы, то $[X_b,D_a]\subseteq D_{a+b}$ при разных ненулевых $a,b$. Элементы $[X_a,D_a]$ переводят каждый $X_b$ в $D_b$. Для $b=a$ используется порождение смешанными скобками. Сумма всех $D_a$ и $[X_a,D_a]$ — идеал. Ненулевое спаривание на одном из весов делает этот идеал собственным, поэтому он нулевой.

**§§2–4 при наличии корневых форм.** Структура `Frame.RootForms` хранит форму на прямой сумме с невырожденными знакопеременными ограничениями на ненулевые веса, инвариантность, значения скалярной части действия $H$ на однокорневых скобках и общую строго понижаемую фильтрацию для остатка. Равенство кратностей, оценка и флаг в эти поля не входят. `transfer` доказывает (2) по Якоби. `operators` строит на $X_b\oplus X_c$ операторы из (1) как ограничения присоединённых. Из первой пары `unit` получены `uniform` и `inner`. Теоремы `even`, `flag` и `bound` дают численные выводы, а `extreme` — неприводимость действия $X_a$ при $d=8$. Ни одна из этих теорем не использует `Targets`. Существование таких форм из одной максимальности тора пока не выведено.

**Оставшиеся шаги**

1. Доказать `rankTwoSections` в активной ветви по [03, §1](../classification-process/03-support-dichotomy.md). Для `rankTwoActive` при $H\ne0$ нужны анализ нильпотентного действия $H$ и переход между торами из [15](../classification-process/15-nil-action.md) и [08](../classification-process/08-switching.md).
2. Доказать замкнутость $\operatorname{ad}L$ относительно квадратов из §3 и построить пример размерности 26 из §4. Внутренность тора сама по себе не доказывает ограниченность.
3. Перейти к геометрии общих нулей в [23](../classification-process/23-extreme.md)–[25](../classification-process/25-endpoint.md) и идентификации таблиц в [26](../classification-process/26-rank-two.md). Для фиксированного $d$ при полном носителе [Weights](LieCharTwo/Weights.lean) уже даёт $\dim L=\dim H+(2^n-1)d$. При равнократности только на носителе $\Delta$ использовать $\dim L=\dim H+\#\Delta\,d$.

## Как запустить

Из корня репозитория при установленном [elan](https://github.com/leanprover/elan) выполнить

```sh
cd lean-verification
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Targets.lean
```

Первая сборка загружает зависимости. В последней команде ожидаются предупреждения о незавершённых доказательствах. Для доказанной части проверять отсутствие `sorryAx` и новых аксиом помимо стандартных `propext`, `Classical.choice`, `Quot.sound`. Отдельно проверять, что в сигнатуре доказанного утверждения нет скрытой математической предпосылки. При завершении цели переносить её в библиотеку и удалять соответствующую заглушку.

## Формальные цели

Каждая строка ниже требует дальнейшего доказательства. В ранге 2 `rankTwoUniform` зависит только от `rankTwoSections`. Для `rankTwoFlag` и `rankTwoBound` нужны обе открытые леммы через `rankTwoCharacters`. Их аудит показывает `sorryAx`. Доказанные без заглушек результаты находятся в `Frame.uniform_inactive`, `Frame.uniform_of_sections` и `Frame.numeric`. В Lean используются структуры `Model` и `Frame`. Условие `ExactList` требует точного охвата в обе стороны и попарной неизоморфности. Равенство классов означает существование $k$-линейного изоморфизма Ли. Для части записок пока записана только числовая часть результата.

| Цель | Источник | Объём утверждения |
|---|---|---|
| `uniform` | [07](../classification-process/07-arbitrary-torus.md) | Равенство кратностей присутствующих ненулевых весов для любого тора максимальной размерности |
| `through14` | [19](../classification-process/19-through-fourteen.md) | Ровно девять классов с заданными размерностями и рангами |
| `rankTwoSections` | [03, §1](../classification-process/03-support-dichotomy.md) | Открыто. При `Active` доказать `SingularSections` |
| `rankTwoActive` | [08](../classification-process/08-switching.md), [15](../classification-process/15-nil-action.md), [22](../classification-process/22-flag.md) | Открыто. При $H\ne0$ доказать `Active` для данного тора максимальной размерности |
| `rankTwoLocal` | [22](../classification-process/22-flag.md) | Объединение двух предыдущих лемм при $H\ne0$ |
| `rankTwoCharacters` | [03](../classification-process/03-support-dichotomy.md) | Следствие `rankTwoLocal` по теореме `Frame.characters_of_sections` |
| `rankTwoUniform` | [22](../classification-process/22-flag.md) | Следует из `rankTwoSections` по `Frame.uniform_of_sections` |
| `rankTwoFlag` | [22](../classification-process/22-flag.md) | Следствие структурной леммы о чётности при $d>1$ и делимости $2^{d/2}\mid 2d$ |
| `rankTwoBound` | [22](../classification-process/22-flag.md) | Следствие структурной леммы о полноте носителя и $d\in\{1,2,4,8\}$ |
| `rankTwo` | [26](../classification-process/26-rank-two.md) | $W'(1;2),\mathfrak{sl}_3,\mathfrak{psl}_4,\mathfrak{sp}_8^{(2)}/Z$, включая их кратности и размерности оболочек. При $m=3$ центр $\mathfrak{sl}_m$ нулевой, поэтому и здесь использовано описание по модулю центра |
| `reduction` | [30](../classification-process/30-reduction.md) | Общее числовое сведение для всех простых алгебр, пока без отождествления исключительных моделей |
| `dim16` | [35](../classification-process/35-classification-sixteen.md) | Параметр $b\notin\{0,1\}$ с шестью заменами и четыре изолированных класса. Формулы таблиц 33 ещё предстоит связать с параметрами |
| `rankThreeZero` | [41](../classification-process/41-rank-three-zero.md) | Семь классов ранга 3 при существовании тора с $H=0$. Заданы размерности алгебр и оболочек |
| `dim120` | [48](../classification-process/48-classification-120.md) | Ранг 4, $H=0$ при некотором торе, три класса с оболочками размерностей 124, 127 и 128 |
| `zeroMultiplicity` | [39](../classification-process/39-fourteen-sections.md), [42](../classification-process/42-doubling.md) | Необходимое числовое ограничение при полном носителе и $H=0$ |
| `fourExamples` | [71](../classification-process/71-summary-four.md) | Нижние оценки 5 и 10 классов в размерностях 60 и 124 |
| `oddExterior` | [82](../classification-process/82-odd-exterior.md) | Существование при $3\le m\le n$, $d=2^{m-1}$, с заданными размерностями, без утверждения полноты |
| `parametrizations` | [75](../classification-process/75-matrix-list.md), [89](../classification-process/89-two-brackets.md), [90](../classification-process/90-summary-nonzero.md) | Два покрытия рациональными картами с ограничениями числа скаляров $N_1$ и $N_2$ |

**Уточнение к 90.** Рабочая формализация использует `ChartCover`. Карта задаёт конечную систему полиномиальных уравнений, ненулевой общий знаменатель и структурные константы в некотором базисе. У каждой принятой точки должна существовать модель из указанной ветви. Для каждой модели требуется эквивалентность между принадлежностью ветви и наличием представления. Допускаются повторения. Это проверяемая постановка задачи. Ещё нужно обосновать, что условие `Transitions` соответствует нужной ветви при выборе тора и что процедуры 75 и 89 действительно реализуются такими картами с заявленными ограничениями.

Для [60](../classification-process/60-summary-doublings.md), [71](../classification-process/71-summary-four.md) и [84](../classification-process/84-gluing31.md) ещё требуются определения полных пространств параметров, допустимости и смены разметки. Их подробные теоремы в план включены. Общий вопрос о $P_3=17$ остаётся открытым. Результат о ранге 2, сообщённый Гришковым и Преметом, планируется вывести из записок, без импорта неопубликованного доказательства.

## Математические соглашения

Рабочая постановка — обычная конечномерная простая неабелева алгебра $L$ над алгебраически замкнутым полем $k$ характеристики 2. Требования к полю и простоте следует добавлять там, где они нужны. Квадрат определён в $E\subseteq\operatorname{Der}_k(L)$. Тождества $[x,x]=0$ и симметричность скобки в характеристике 2 нужно различать.

- $H=C_L(T)$ и $C=C_E(T)$ задаются в разных пространствах. Даже при $H=0$ может оставаться нильпотентная часть $C$. В равенствах между $L$ и подпространствами $E$ явно применяется $\operatorname{ad}$.
- Для абсолютного ранга $n$ нужны свидетель размерности $n$ в $E$ и верхняя оценка для всех торов в $E$. Торальный базис — семейство линейно независимых коммутирующих идемпотентов. Эквивалентность этому описанию нужно доказать для принятого определения тора.
- Для записки [07](../classification-process/07-arbitrary-torus.md) квантор стоит по всем торам максимальной размерности. Для [08](../classification-process/08-switching.md) сначала фиксируется конечная система открытых условий и их переименований, затем выбирается тор. Симметрия условий не даёт автоморфизмов исходной алгебры. Для [41](../classification-process/41-rank-three-zero.md) и [71](../classification-process/71-summary-four.md) существен квантор существования тора с $H=0$.
- Для каждого списка хранить отдельно корректность скобки, простоту, абсолютный ранг, полноту охвата, критерий изоморфизма и подсчёт классов. Цель охвата имеет вид $\forall L,\; P(L)\Rightarrow\exists p,\;\mathrm{Admissible}(p)\land L\simeq_k\mathrm{Model}(p)$. Обычный изоморфизм не обязан сохранять отмеченный тор.
- Числовые необходимые условия, классификации с повторениями и явные реализации получают разные формулировки. Открытые вопросы остаются в реестре задач. Условные теоремы принимают ещё не доказанные результаты как именованные гипотезы, видимые в сигнатуре.

## Блоки и зависимости

Номера указывают на исходные записки. В столбце зависимостей приведены основные входы. Конструктивную часть каждого блока можно начинать до доказательства соответствующей теоремы полноты.

| Блок | Источники | Основные входы | Что должен выдавать блок |
|---|---|---|---|
| A. Оболочка и веса | Вводные части [01](../classification-process/01-form-and-torus.md), [03](../classification-process/03-support-dichotomy.md), [12](../classification-process/12-zero-component.md) | Mathlib, проверенный модуль | Инъективность $\operatorname{ad}$ для простых $L$, тор, ранг, двоичная градуировка, сечения, $H$ и $C$ |
| B. Таблицы и сертификаты | [17](../classification-process/17-catalogue14.md), [программы](../classification-process/run_checks.py), [каталог](../%D0%A1%D0%B2%D0%BE%D0%B4%D0%BA%D0%B0%20%D1%82%D0%B5%D0%BA%D1%83%D1%89%D0%B8%D1%85%20%D1%80%D0%B5%D0%B7%D1%83%D0%BB%D1%8C%D1%82%D0%B0%D1%82%D0%BE%D0%B2/README.md) | Линейная алгебра, A для ранга | Таблица задаёт скобку, Якоби достаточно на базисе, проверка ранга матрицы и замены базиса, перенос над расширением поля |
| C. Формы и носитель | [01](../classification-process/01-form-and-torus.md)–[07](../classification-process/07-arbitrary-torus.md) | A, конечная геометрия, отдельные внешние результаты | Разделить матричные модели 01–02, трансвекции 03, координаты 04–05 и снятие условий 06–07. Цели — равнократность и список для неполного носителя |
| D. Переключения | [08](../classification-process/08-switching.md), геометрическая часть [11](../classification-process/11-unmarked.md) | A, локальные леммы 03 и 07 | Сохранение весов и рангов при переключениях, неприводимость $G_0$, обратимость переходов. Отдельно — условия для снятия разметки |
| E. Тонкие разложения | [09](../classification-process/09-thin.md)–[11](../classification-process/11-unmarked.md) | A, C, D | Дихотомия, дифференцирования, реконструкция таблицы, обычный изоморфизм |
| F. Малые кратности и размерности | [12](../classification-process/12-zero-component.md)–[19](../classification-process/19-through-fourteen.md), [21](../classification-process/21-gap.md), [32](../classification-process/32-two-dimensional-spaces.md)–[35](../classification-process/35-classification-sixteen.md) | A–D, для 21 нужен результат 20, для 32 — редукция 30 | Выделить локальные 12–15, 18. Собирать 16–19 и 35 отдельно. Для размерности 7 нужна внешняя классификация |
| G. Абсолютный ранг 2 | [20](../classification-process/20-rank-two-four.md), [22](../classification-process/22-flag.md)–[26](../classification-process/26-rank-two.md) | A, части 03, 07–08, 15–16, случай $d=2$ из 19 | Сначала делимость и $d\in\{1,2,4,8\}$. Затем исключение нильпотентной части при $d=8$ и идентификация четырёх моделей |
| H. Сведение общего случая | [27](../classification-process/27-isotropic.md)–[30](../classification-process/30-reduction.md) | C, D, G, локальные части E и F | Симплектическая альтернатива и точные гипотезы оставшейся полной линейной ветви |
| I. Сечения при $H=0$ | [36](../classification-process/36-local-algebra.md)–[41](../classification-process/41-rank-three-zero.md) | 12–14, делимость 22, D, B | Локальная алгебра, согласование семи плоскостей, факторы размерностей 14 и 28. Отдельно $S(Z)$, её изоморфизмы и итог в ранге 3 |
| J. Удвоения и размерность 120 | [42](../classification-process/42-doubling.md)–[49](../classification-process/49-twisted-sections.md) | I, B | Закон удвоения, внешняя модель, фильтрация, градуированная скобка, сертифицированный расчёт 47, классификация 48 при её гипотезах |
| K. Произвольное число удвоений | [50](../classification-process/50-prolongation.md)–[60](../classification-process/60-summary-doublings.md) | J | Продолжение, стабилизация и общие ядра. Разделить $d\ge16$ и особую склейку при $d=8$. Список допускает повторения |
| L. Кратность 4 при $H=0$, $n>3$ | [61](../classification-process/61-four-socles.md)–[71](../classification-process/71-summary-four.md) | I, J, части 50, 52, 55–57 | Три случая по размерности оболочки цоколей, обратные конструкции, инварианты и критерий обычного изоморфизма 68 |
| M. Централизатор и ранг 3 | [31](../classification-process/31-rank-three-sections.md), [72](../classification-process/72-centralizer.md), следствие [78](../classification-process/78-rank-two-pencils.md), [четыре работы](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203) | D, G, H. Для уточнения таблицы нужна лемма из O | Сначала условные оценки и числовой перебор. Затем триангулируемость и исключение строки $r=2$. Коциклы, радикалы и плоскость Фано образуют самостоятельные задачи |
| N. Продолжения при $H\ne0$ | [73](../classification-process/73-linear-extension.md)–[77](../classification-process/77-witt-extension.md) | Линейная часть 73 самостоятельна. Для охвата нужны D и H, для 76 также 72 | Автоматическое квадратичное тождество, восстановление по одному квадрату, матричный тест простоты и максимальности тора. Разбор начальных матриц по типам остаётся отдельной задачей |
| O. Простой фактор плоскости $\mathfrak{sl}_3$ | [78](../classification-process/78-rank-two-pencils.md)–[84](../classification-process/84-gluing31.md) | 72, G, части 32, 45, 50, 75, 77 | При $r=2$, $d>2$, $m=\dim\rho(H)$ разделить $d=m$ и $d=2^{m-1}$. Для первого случая собрать 80–81. В 82 доказывать существование моделей и их ранг без требования полноты. Для $d=4,m=3$ проверить жёсткость 83 и склейку 84 |
| P. Полная линейная ветвь при $H\ne0$ | [85](../classification-process/85-nil-kernel.md)–[91](../classification-process/91-irreducible30.md) | D, H, M–O | Развести 85 и 87 о нильпотентном действии, 86 об изоморфизмах и 88–89 о втором восстановлении. В 90 сопоставить две параметризации при фиксированных $n,d$. В 91 проверить неприводимость внешнего модуля в размерности 30 при $n=3$, $d=r=4$, $\dim H=2$ |

### Что требуется от вычислений

[Общий запуск](../classification-process/run_checks.py) содержит 27 программ на момент указанного снимка. В Lean пока перенесены отдельное тождество 14 и числовой перебор 31. Для рангов в [47](../classification-process/47-filtered-120.md), [83](../classification-process/83-rigidity31.md) и [85](../classification-process/85-nil-kernel.md) нужно формально вывести матрицы из условий на скобку, проверить верхние и нижние оценки ранга и переход к расширению поля. Журналы Python и выборочные проверки таблиц для этих целей недостаточны.

В [90](../classification-process/90-summary-nonzero.md) приведены две процедуры с проверками допустимости. Полный носитель и полная линейная группа — различные условия. Открыты допустимые кратности при $r=4,8$ и при нильпотентном действии, общие фильтрованные продолжения при $r=2$, $m\ge4$, $d=2^{m-1}$ и устранение повторений.

## Как убрать циклы при переносе

Порядок ссылок в записках отражает ход исследования. Импорты Lean следует направлять от вспомогательных лемм к их применениям.

| Взаимные ссылки | Порядок формализации |
|---|---|
| 13 ↔ 14 | Сначала извлечение параметров в 13. Обратная конструкция в 14 может независимо использовать общую формулу. Оба результата нужны для охвата |
| 24 ↔ 25 и 25 ↔ 26 | Общие нули → исключение нильпотентной части → идентификация модели. В 24 и 25 ссылки вперёд описывают продолжение |
| 31 ↔ 72 и 31 ↔ 78 | Вынести выбор рангов по минорам из §1 записки 31. Доказать 72 без триангулируемости на входе. Условную таблицу 31 и ограничение 78 соединить только в итоговом следствии |
| 39 ↔ 40 | Выделить определение $S(Z)$ и её построение. Критерий изоморфизма из 40 не нужен для определения параметров в 39 |
| 60 ↔ 71 | Собирать 60 для положительного числа удвоений и 71 для $d=4$ по отдельности. Общие результаты из 50–57 импортировать непосредственно |
| 80 ↔ 81 | Из §1 записки 80 выделить операторы на пересечениях. Затем получить скалярность при $m=4$ по 81 и подставить её в условный вариант 80 |

## Литература и места применения

Источники собраны по ссылкам в записках, четырём спискам литературы о ранге 3 и [библиографии каталога](../Сводка%20текущих%20результатов/refs.txt). Ссылка фиксирует происхождение аргумента. Перед использованием в Lean нужно сверить гипотезы и доказать нужную формулировку либо явно передать её в качестве условия. Обозначения Р3.1–Р3.4 относятся к следующим исходным текстам.

[Р3.1](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203/01%20-%20%D0%9A%D1%80%D0%B0%D1%82%D0%BD%D0%BE%D1%81%D1%82%D0%B8%20%D0%BA%D0%BE%D1%80%D0%BD%D0%B5%D0%B9/toral_rank_3.tex), [Р3.2](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203/02%20-%20%D0%93%D0%B8%D0%BF%D0%BE%D1%82%D0%B5%D0%B7%D0%B0%20P3%20%D0%B8%20%D0%BA%D0%BE%D1%86%D0%B8%D0%BA%D0%BB%D1%8B/p3_cocycles.tex), [Р3.3](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203/03%20-%20%D0%A0%D0%B0%D0%B4%D0%B8%D0%BA%D0%B0%D0%BB%D1%8B%20%D0%B4%D0%B2%D1%83%D0%BC%D0%B5%D1%80%D0%BD%D1%8B%D1%85%20%D1%81%D0%B5%D1%87%D0%B5%D0%BD%D0%B8%D0%B9/p3_radicals.tex), [Р3.4](../%D0%A2%D0%BE%D1%80%D0%B0%D0%BB%D1%8C%D0%BD%D1%8B%D0%B9%20%D1%80%D0%B0%D0%BD%D0%B3%203/04%20-%20%D0%9F%D0%BB%D0%BE%D1%81%D0%BA%D0%BE%D1%81%D1%82%D1%8C%20%D0%A4%D0%B0%D0%BD%D0%BE%20%D0%B8%20%D0%BA%D1%80%D0%B0%D1%82%D0%BD%D0%BE%D1%81%D1%82%D0%B8%20%D0%BA%D0%BE%D1%80%D0%BD%D0%B5%D0%B9/p3_fano.tex).

### Внешние результаты и конструкции

| Публикация | Где и для чего нужна |
|---|---|
| H. Strade, [Simple Lie Algebras over Fields of Positive Characteristic. I. Structure Theory](https://api.pageplace.de/preview/DT0400.9783110197945_A19083985/preview-9783110197945_A19083985.pdf), 2004, лемма 1.2.6 | 03, 26, 27, Р3.1–4. Аддитивность максимальной размерности тора по ограниченному идеалу |
| S. Skryabin, [Toral Rank One Simple Lie Algebras of Low Characteristics](https://dspace.kpfu.ru/xmlui/handle/net/133351), J. Algebra 200 (1998), 650–700. A. Grishkov, [On the toral rank of simple Lie algebra over a field of characteristic 2](https://users.ime.usp.br/~grishkov/papers/sk.pdf) | 03, 06–07, 16, 19, 26, 30, Р3.1–4. Разрешимость при ранге 1 в характеристике 2 |
| E. Shult, J. I. Hall, классификация котреугольных пространств. Изложение J. C. H. W. in ’t Panhuis, [Lie algebras, extremal elements, and geometries](https://pure.tue.nl/ws/portalfiles/portal/2976481/200612932.pdf), 2009, теоремы 1.33 и 1.35, лемма 1.34 | 01, 03. В 01 при ссылке указан E. Postma. Имя в этой строке и [DOI](https://doi.org/10.6100/IR643504) приведены по титульной карточке самого PDF |
| J. McLaughlin, *Some subgroups of* $SL_n(\mathbb F_2)$, Illinois J. Math. 13 (1969), 108–115. [Изложение Kantor–Seress](https://pages.uoregon.edu/kantor/PAPERS/ksfinal.pdf), ссылка на 3.6 в 03 | 03, 06–08. Альтернативы для неприводимых групп, порождённых трансвекциями |
| P. Etingof, [18.745. Lie Groups and Lie Algebras, I](https://math.mit.edu/~etingof/lnlg.pdf) | 05. Классификация систем корней ADE |
| A. Grishkov, M. Guerreiro, W. F. de Araujo, [On the classification of simple Lie algebras of dimension seven over fields of characteristic 2](https://doi.org/10.1007/s40863-020-00180-6), 2020 | 19 и 41. Верхняя оценка числа классов после установления ранга 3 |
| A. Elduque, [Flexible composition algebras](https://personal.unizar.es/elduque/Talks/Flexible.pdf) | 26, §2. Расщеплённые композиционные алгебры. В записке предложено и прямое доказательство единственности |
| A. Grishkov, M. Guerreiro, [New simple Lie algebras over fields of characteristic 2](https://users.ime.usp.br/~grishkov/papers/textmar.pdf), §3 | 37, 41. Построение 28-мерной модели при параметре 1 |
| N. Jacobson, *Lie Algebras*, Interscience, 1962 | Р3.2–4. Слабо замкнутые множества нильпотентных операторов |
| T. Purslow, [Maximal Subalgebras of the Exceptional Lie Algebras in Low Characteristic](https://pure.manchester.ac.uk/ws/portalfiles/portal/66045052/FULL_TEXT.PDF#page=136), 2018, предложение 5.3.3, приложение B.4 | Р3.1–4. Конкретный пример для оценки кратности |
| А. А. Премет, [О подалгебрах Картана p-алгебр Ли](https://www.mathnet.ru/eng/im1535), 1986, теоремы 1, 2(ii) | Сертификаты максимальности самоцентрализующегося тора в каталоге |

Другие результаты, которые в тексте названы без точной библиографической ссылки, следует учитывать отдельно. В 03 и 15 используется вариант теоремы Энгеля для градуировок, в 04 — Артин–Веддерберн и внутренность автоморфизмов матричной алгебры, в 11 — открытость этального отображения, в 13 и 25 — лемма Шура, в 35 и 75 — критерий Бёрнсайда, в 36–37 — лемма Накаямы, в 81 — теорема Кэли–Гамильтона.

### Постановки, сравнения и данные

- P. Zusmanovich, [Questions about simple Lie algebras in characteristic 2 by Alexander Grishkov](https://web.osu.cz/~Zusmanovich/questions/grishkov-questions.pdf), §3. Записки 08–09 и Р3.1.
- J. J. Rotman, P. M. Weichsel, [Simple Lie Algebras and Graphs](https://doi.org/10.1006/jabr.1994.1307). Связь геометрий и алгебр в 01.
- G. Benítez, C. R. Payares Guevara, E. O. Quintero Vanegas, [Lie 2-algebras of toral rank 3](https://arxiv.org/abs/2406.07554v2), лемма 3.1 и теорема 3.5. В Р3.1–2 отдельно отмечены условия ограниченности и триангулируемости.
- A. Grishkov, P. Zusmanovich, [Deformations of current Lie algebras. I. Small algebras in characteristic 2](https://arxiv.org/abs/1410.3645), 2017, §1.8. Р3.1 и каталог.
- М. И. Кузнецов, Н. Г. Чебочко, [Deformations of classical Lie algebras with homogeneous root system in characteristic two. I](https://doi.org/10.1070/SM2005v196n09ABEH003647). N. Chebochko, [Deformations of Lie algebras of type D](https://arxiv.org/abs/1712.01810). Сопоставление деформаций в 29.
- S. Bouarroudj, P. Grozman, D. Leites, [Classification of finite dimensional modular Lie superalgebras with indecomposable Cartan matrix](https://www.mathnet.ru/eng/sigma406), раздел о wk(3;a). Сравнение параметров в 34.
- D. Cushing, G. W. Stagg, D. I. Stewart, [A Prolog assisted search for new simple Lie algebras](https://arxiv.org/abs/2207.01094) и [исходные таблицы](https://github.com/cushydom88/simple-lie-algebras/tree/f98fbf2eff538a74a8868272863040f851e96144). Сопоставление с каталогом в 17. Формы над конечным полем и классы над алгебраическим замыканием учитываются отдельно.

<details>
<summary>Полный перечень из каталога, 35 записей с исходными кодами</summary>

- **Q** · [P. Zusmanovich, Questions about simple Lie algebras in characteristic 2 by Alexander Grishkov (2021)](https://web.osu.cz/~Zusmanovich/questions/grishkov-questions.pdf)
- **PR** · [А. А. Премет, О подалгебрах Картана p-алгебр Ли (1986)](https://www.mathnet.ru/eng/im1535)
- **SK** · [S. Skryabin, Toral Rank One Simple Lie Algebras of Low Characteristics, J. Algebra 200 (1998), 650–700](https://dspace.kpfu.ru/xmlui/handle/net/133351)
- **GR** · [A. Grishkov, On the toral rank of simple Lie algebra over a field of characteristic 2](https://users.ime.usp.br/~grishkov/papers/sk.pdf)
- **GG** · [A. Grichkov, M. Guerreiro, On simple Lie algebras of dimension seven over fields of characteristic 2 (2010), 93–107](https://pdfs.semanticscholar.org/7ae2/38bb99067ef868723a7beba9f5b6be48711b.pdf)
- **GGA** · [A. Grishkov, M. Guerreiro, W. F. de Araujo, On the classification of simple Lie algebras of dimension seven over fields of characteristic 2 (2020)](https://doi.org/10.1007/s40863-020-00180-6)
- **GZ** · [A. Grishkov, P. Zusmanovich, Deformations of current Lie algebras. I. Small algebras in characteristic 2 (2017)](https://arxiv.org/abs/1410.3645)
- **GGRZ** · [A. Grishkov, H. Guzzo Jr., M. Rasskazova, P. Zusmanovich, On simple 15-dimensional Lie algebras in characteristic 2](https://arxiv.org/abs/2104.01400)
- **VL** · [M. Vaughan-Lee, Simple Lie Algebras of Low Dimension Over GF(2) (2006)](https://doi.org/10.1112/S1461157000001248)
- **EI** · [B. Eick, Some new simple Lie algebras in characteristic 2 (2010)](https://www.sciencedirect.com/science/article/pii/S0747717110000805)
- **EM** · [B. Eick, T. Moede, Computing subalgebras and ℤ₂-gradings of simple Lie algebras over finite fields (2022)](https://doi.org/10.46298/cm.10193)
- **CSS** · [D. Cushing, G. W. Stagg, D. I. Stewart, A Prolog assisted search for new simple Lie algebras](https://arxiv.org/pdf/2207.01094)
- **DB** · [Cushing, Stagg, Stewart. Приложение с матрицами и таблицами](https://github.com/cushydom88/simple-lie-algebras/tree/f98fbf2eff538a74a8868272863040f851e96144)
- **BE** · [T. Brough, B. Eick, Graded Lie algebras of Cartan type in characteristic 2](https://arxiv.org/abs/1510.02289)
- **PA** · [C. R. Payares Guevara, F. A. Arias Amaya, Classical simple Lie 2-algebras of odd toral rank and a contragredient Lie 2-algebra of toral rank 4 (2021)](https://doi.org/10.33044/revuma.1555)
- **BPQ** · [G. Benitez, C. R. Payares Guevara, E. O. Quintero Vanegas, Lie 2-algebras of toral rank 3 (версия 2026)](https://arxiv.org/abs/2406.07554)
- **ST** · [R. Steinberg, Automorphisms of classical Lie algebras (1961)](https://msp.org/pjm/1961/11-3/pjm-v11-n3-p28-p.pdf)
- **KL** · [A. Krutov, A. Lebedev, On Gradings Modulo 2 of Simple Lie Algebras in Characteristic 2 (2018)](https://doi.org/10.3842/SIGMA.2018.130)
- **BM** · [D. Burde, W. Moens, A Zassenhaus conjecture and CPA-structures on simple modular Lie algebras](https://homepage.univie.ac.at/dietrich.burde/papers/burde_67_modular.pdf)
- **AMM** · [P. Alberca, D. Martín, C. Martín, Inner derivations of exceptional Lie algebras in prime characteristic](https://arxiv.org/abs/1402.2212)
- **WK** · [S. Bouarroudj, P. Grozman, D. Leites, Classification of finite dimensional modular Lie superalgebras with indecomposable Cartan matrix (2009)](https://www.diva-portal.org/smash/get/diva2%3A390756/FULLTEXT01.pdf)
- **BLLS** · [S. Bouarroudj, A. Lebedev, D. Leites, I. Shchepochkina, Lie algebra deformations in characteristic 2 (2015)](https://arxiv.org/abs/1301.2781)
- **B16** · [S. Bouarroudj, P. Grozman, A. Lebedev, D. Leites, I. Shchepochkina, New Simple Lie Algebras in Characteristic 2 (2016)](https://arxiv.org/abs/1307.1551)
- **B20** · [S. Bouarroudj, P. Grozman, A. Lebedev, D. Leites, I. Shchepochkina, Simple Vectorial Lie Algebras in Characteristic 2 and their Superizations (2020)](https://arxiv.org/abs/1510.07255)
- **KKC** · [А. В. Кондратьева, М. И. Кузнецов, Н. Г. Чебочко, Non-alternating Hamiltonian Lie algebras in characteristic 2. I](https://arxiv.org/abs/1812.11213)
- **K3** · [А. В. Кондратьева, Non-alternating Hamiltonian Lie algebras in three variables](https://arxiv.org/abs/2101.00398)
- **KK14** · [М. И. Кузнецов, А. В. Кондратьева, Н. Г. Чебочко, Простые 14-мерные алгебры Ли в характеристике 2 (2017)](https://www.mathnet.ru/rus/znsl6475)
- **KK25** · [А. В. Кондратьева, М. И. Кузнецов, Фундаментальные представления ортогональной алгебры Ли и новые простые подалгебры неальтернирующих гамильтоновых алгебр Ли (2025)](https://doi.org/10.15507/2079-6900.27.202501.25-33)
- **GG31** · [A. Grishkov, M. Guerreiro, New simple Lie algebras over fields of characteristic 2](https://revistas.usp.br/resenhasimeusp/pt_BR/article/download/75257/78804/101932)
- **GM** · [A. N. Grishkov, New series of simple finite dimensional Lie algebras in characteristic 2 and 3](https://users.ime.usp.br/~grishkov/papers/adva.pdf)
- **RKK** · [М. М. Рабиа, М. И. Кузнецов, А. В. Кондратьева, Простые подалгебры неальтернирующих гамильтоновых алгебр Ли характеристики 2 (2020)](https://lie-school.ru/2020/Thesis_full_2020.pdf#page=60)
- **BR** · [G. Brown, Families of simple Lie algebras of characteristic two (1995)](https://doi.org/10.1080/00927879508825259)
- **LIN** · [L. Lin, Non-alternating Hamiltonian algebra P(n,m) of characteristic two (1993)](https://doi.org/10.1080/00927879308824569)
- **KC** · [М. И. Кузнецов, Н. Г. Чебочко, Deformations of classical Lie algebras with homogeneous root system in characteristic two. I](https://www.mathnet.ru/eng/sm1423)
- **LW** · [B. Lancellotti, Th. Weigel, The projective indecomposable modules for the restricted Zassenhaus algebras in characteristic 2](https://arxiv.org/abs/1409.4310)

</details>
