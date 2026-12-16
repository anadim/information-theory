# When do two uses suffice for broadcast sum capacity?

**A one-use loss, exact attainment at two uses, and convergence without
finite attainment are different phenomena.** The following are explicit
finite memoryless channels, not worst-case ratios, estimators or claims of
efficient physical decoding. Logs are base two except where nats are specified.

| Channel | What can be achieved or computed? | What fails? | Evidence |
|---|---|---|---|
| Three inputs, two binary observations (Section 1) | A physical two-use law exceeds 0.76087352777627 bit/use. A 98,304-use law exceeds 0.7608766583604186121890. | Even optimized over clouds and priors, the one-use sum is at most 0.760846276440824745. Neither the two-use optimum nor capacity is identified. | Analytic reduction and computer-assisted enclosures |
| Strictly positive three-input, three-binary-output channel (Section 2) | The private tuples $`(0.50126896,0.25959698,2^{-38})`$ and $`(0.50039003,0.26048057,2^{-38})`$ are feasible on two-use superletters, in bits/use. | Their sums beat the full seven-layer one-use sum by more than $2^{-16}$ and $1/50000$ bit/use, respectively. No exact capacity claim. | Analytic projection and computer-assisted rate bounds |
| Five input bits, three receivers (Section 3) | Exact sum capacity 4, with limiting private corner $`(3/2,3/2,1)`$. | Every finite seven-layer level misses; the deficit per use has order $n^{-1/2}$. The order, not the leading constant, is sharp. | Analytic |
| Paired ternary questions with finite tags (Section 4) | Exact sum capacity $`\frac12\log_2(121\cdot17^{94}(1+18^8)/2592)`$, attained by the two-use functional with constant cloud. | The one-use deficit exceeds 0.01 bit/use. Equality holds **exactly at positive even lengths**. | Analytic with a finite integer inequality |

These examples answer existence questions, not universal capacity
algorithms. Section 5 treats **different** channel families: even a
two-use exact channel can have odd exact lengths. It is not needed for
the four results above. None of the results is Lean 4 checked.

## Model and classical tools

Messages are independent and private; decoders are separate. There is no
feedback, assistance or input cost. The error criterion is vanishing average
error. Rates are in closure. A finite law specifies a random coding
construction, not a code of that physical length at a specified error.
For two receivers put

```math
J=I(U;Y^n\mid C)+I(V;Z^n\mid C)-I(U;V\mid C),\qquad
 R_n=J+\min\{I(C;Y^n),I(C;Z^n)\},\qquad M_n=\sup R_n .
```

The supremum is over all finite joint laws of $C,U,V,X^n$, followed
by the channel. In particular the prior is free and the encoder can be
stochastic. The cloud is counted once and may carry private data. The
minimum is **outside** the cell average. $`M_n`$ is in bits **per block**.
Marton coding on superletters gives $`M_n/n\le C_\Sigma`$ [1-4]:
the individual caps $I(C,U;Y^n),I(C,V;Z^n)$ are nonnegative and their
sum exceeds or equals $`R_n`$ by
$`\max_O I(C;O^n)+I(U;V\mid C)`$, so a nonnegative sum can be split.
Conversely, use a code's messages as satellites and a constant cloud.
The debit vanishes and Fano's inequality gives
$`(1-p_e)(\log N_1+\log N_2)\le M_n+2`$, with $`p_e`$ the larger
marginal error. Thus $`C_\Sigma=\sup_n M_n/n=\lim_n M_n/n`$;
independent products give superadditivity, not monotonicity of $`M_n/n`$.

**Attainment at fixed length.** A useful elementary version of the
finite-support argument [5] avoids any assumption about optimizers. In a
cloud cell keep the input marginal fixed and vary row weights preserving
the conditionals given $U$. The first information is affine and
$`I(V;Z^n)-I(U;V)=H(V\mid U)-H(V\mid Z^n)`$ is convex. A vertex with
at most $`d=|\mathcal X|^n`$ occupied rows is no worse. Reduce columns
likewise. Preserve the mean input law, the mean cell score and both mean
cell output entropies by mixing at most $d+3$ cells (Caratheodory).
Continuity on the resulting compact simplex gives a maximum. This also
works for the arithmetic mean of the two endpoints instead of their
minimum. For rational tables these bounds and continuity of finite
entropies give a terminating mesh calculation of each fixed $`M_n`$, not
a uniform stopping test for the regularized sum.

**Three receivers.** $`M_n^{(7)}`$ denotes the unnormalized sum for the
exhaustive splitting scheme [12], not just three satellites or a mandatory
common root. Each nonempty $`S\subseteq\{1,2,3\}`$ has an auxiliary $`U_S`$,
payload $`r_S`$ recovered by **each** member of $S$, redundancy $`b_S\ge0`$
($`b_{123}=0`$), and $`g_S=H(U_S\mid U_{\text{strict supersets of }S})`$.
Use any joint law and encoder, closure and time sharing. Before elimination,
the covering inequalities for any collection $D$ at one nonroot level
and packing inequalities for any nonempty downset $D$ of
$`\mathcal A_i=\{S:i\in S\}`$ are respectively

```math
\sum_{S\in D}(g_S-b_S)\le H(U_D\mid U_{\text{all higher levels}}),
 \qquad
 \sum_{S\in D}(r_S+b_S)\le
 \sum_{S\in D}g_S-H(U_D\mid Y_i^n,U_{\mathcal A_i\setminus D}).
```

Here a collection subscript denotes a tuple. These are **scheme**
constraints, not converses for arbitrary codes. Singleton layers alone
can carry a code's independent messages as auxiliaries. Together with
achievability, this again gives $`C_\Sigma=\sup_n M_n^{(7)}/n`$.

**Prior work and scope of novelty.** The coding bounds [1-4,12],
finite-support and concave-envelope methods [5,6,9], binary-input
evaluations [7], product-channel tests [8], outer bounds [10,11],
universal hashing [16] and early numerical evaluations [17] are prior
work. In particular [8] discusses the two-letter test and products of
*different* channels. The optimizer conjecture and counterexamples
[18,19] concern a restriction on the dual optimizer, not by themselves
an operational separation. See [13] for three-user coset coding and
[14] for a ternary fixed-input-law separation and a construction removing
the input constraint. We do **not** claim the first failure of Marton's
bound. Section 1 certifies a free-prior sum separation directly on a
small rational table squared with **itself** and on six positive variants.
The other contributions are the explicit positive three-private-rate
separation, the fixed-channel convergence order and the capacities with
specified exact lengths. None is a claim about a binary-input counterexample.

## 1. A ternary input and two binary outputs

Use input order $0,1,2$, column order $0,1$, and the independent
coupling of the following marginals (the comparison uses only marginals):

```math
W_Y={1\over24}\begin{pmatrix}1&23\\22&2\\22&2\end{pmatrix},
 \qquad
 W_Z={1\over24}\begin{pmatrix}3&21\\14&10\\24&0\end{pmatrix}.
```

The certified comparisons in bits/use are

```math
\begin{split}
 0.760846276440824687&< M_1\le0.760846276440824745
                         <0.76084627644082476,\\
 0.760868867006165757&< R_2^{\,a}/2<0.760868867006165758,\\
 0.76087352777627&< R_2^{\,b}/2<0.76087352777628,\qquad R_2^{\,b}\le M_2,\\
 0.7608766583604186121891&< C_\Sigma\le0.781297377 .
\end{split}
```

The first two-use law alone certifies a gap of **more than
0.0000225905653409** bit/use even if one quotes only the shorter floor
0.76086886700616575 and ceiling 0.76084627644082476. The second gives
**more than 0.00002725133544**.
Both gaps are lower bounds, not evaluations of the optimal gap. The upper
on $`M_1`$ is not an upper on $`C_\Sigma`$. If one output were constant,
data processing and subadditivity would reduce every level to ordinary
unicast capacity per use. Thus the output sizes are minimal. Three inputs
suffice; this argument proves neither input minimality nor least denominator.

### Exact witnesses

Each line below is one cloud cell. The first integer is the number of
columns. Read the list of input words and the list of joint counts in the
same row-major order, with satellite values the row and column indices.
Divide **all** counts of a law by its indicated denominator; there are no
other atoms. This is the encoder, not a proposed product output distribution.

```text
One use, denominator 10^32
2  0 2
   177453943165230076155351315730 850680672494636941758911315226
1  0 1
   12860811059279811974807329646267 3545045915969341115451980328154
2  0 2 1 2
   31161937922353167273345022189041 5720525092522398583173411773558
   19297503200293181394752631974805 26386042193922232640555361457219

Two uses, law a, denominator 10^16
3  00 02 20 11 12 21
   17741756637822 86468124441485 86468139078705
   2169622526157 37447084404116 37447113437878
1  00 01 10 11
   260736012884983 71871138870133 71871138870133 19811074601223
2  00 02 01 02 10 12 11 12
   342283336591242 62834359679471 211964153183761 289824804351930
   94349426244902 17320112171583 58427314740294 79889381336729
2  00 20 01 21 10 20 11 21
   342283337385063 62834359825196 94349426463717 17320112211751
   211964153675347 289824805024090 58427314875798 79889381522008
4  00 02 20 22 01 02 21 22 10 12 20 22 11 12 21 22
   996284398398506 182892024062440 182892024062440 33574240969170
   616964240619527 843593304074732 113258662809971 154861891961531
   616964240619527 113258662809971 843593304074732 154861891961531
   382064473573109 522407962100796 522407962100796 714303730765704
```

For each arm $O$ and corresponding $L=U,V$, accumulate
$`p(c,l,o^n)=\sum_{u,v:L=l}p(c,u,v)\prod_i W_O(o_i\mid x_i(c,u,v))`$.
Evaluate both physical endpoints, debit $`I(U;V\mid C)`$ once and
take the lesser. Bounds on individual trials use both directions of
interval arithmetic. With $r=2,4$ independent copies of law a and a
uniform global permutation **in the cloud**, the scores per use exceed
0.760869581842 and 0.760869785882 respectively. Conditional charges add;
the shuffled output entropy is $`H(S)+\mathbb E\log\binom{2r}{S}`$
where $S$ counts ones. Increasing trial scores do not order the optima.

Law b uses the four joint mask tables `MASK_LAW` in the companion checker.
Their cloud weights are
$(37411488569885,686593237507537,230672470747342,45322803175236)/10^{15}$.
In each table normalize its $(u,v,k)$ weights $k$ by **their own sum**
(respectively $10^{15}-1,10^{15},10^{15},10^{15}+1$). Transmit 2 at
each set bit of $v$, and the bit of $u$ elsewhere, low bit first.
Include an independent fair coordinate swap in the cloud and permute the
transmitted word accordingly. This last step matters: one of the four
conditional laws is asymmetric. It is not free side information.

### Why the one-use ceiling is global

Take $`\alpha=60703404088473884682660058578547/10^{32}`$, and let
$`r_Y,r_Z`$ be the strictly positive unconditional output laws of the
one-use witness. In a single cell with input prior $q$, denote its private
score by $`J_c`$. The identity
$`\mathbb E_c D(q_{O|c}\Vert r_O)=I(C;O)+D(q_O\Vert r_O)`$
and the weighted upper on the minimum give

```math
M_1\le\sup \Phi,\qquad
 \Phi=J_c-\alpha H(Y)-(1-\alpha)H(Z)+a\cdot q,\qquad
 a_x=-\sum_{O=Y,Z}\alpha_O\sum_o W_O(o\mid x)\log r_O(o)
```

with $`(\alpha_Y,\alpha_Z)=(\alpha,1-\alpha)`$. The references do
**not** fix the optimizing prior.

Here is the needed affine-price specialization of the support method
[6]. At fixed satellite masses the output terms are
$`(1-\alpha)I(U;Y)-\alpha H(Y\mid U)+\alpha I(V;Z)-(1-\alpha)H(Z\mid V)`$,
convex in the encoder. A deterministic table suffices. Under arbitrary
finite alphabet caps take a maximizer of minimal occupied row plus column
count $s+t$. With $m$ available inputs, if $s+t>m+1$, there are
centered row and column multipliers $`d_u,e_v`$, not both zero, with
$`\sum_u p(u,x)d_u=\sum_v p(v,x)e_v`$ for every $x$: there are at most
$m-1$ constraints in dimension $s+t-2$. Vary rows by $`1+\lambda d_u`$
or columns by $`1+\lambda e_v`$ on their common nonnegative interval.
The two paths have identical input variation. With $`D_0=H(Y)-H(Z)`$,
their scores apart from the affine term are respectively

```math
(1-\alpha)D_0-H(Y\mid U)+H(V\mid U)-H(V\mid Z),\qquad
 -\alpha D_0-H(Z\mid V)+H(U\mid V)-H(U\mid Y).
```

The weighted combination with weights $`\alpha,1-\alpha`$ cancels
$`D_0`$; the middle pair of terms on each path is affine and the last
is convex. Both endpoints must maximize, and both weights are positive.
One path loses a label, a contradiction. Hence $`s+t\le m+1`$ independently
of the original caps. This is a **free-prior priced supremum**, not an
unconvexified fixed-prior reduction.

For $m=3$ one satellite is constant or the table is $`2\times2`$.
In the former case use the input itself for the remaining satellite.
If a table uses at most two inputs, the same lemma on that image reduces
its supremum to a unilateral case. For the remaining surjective tables
there are $36/4=9$ orbits under row and column flips; neither exchanging
receivers nor relabeling inputs is a symmetry being assumed.

The checker implements the following closed cover. Work in nats here.
With $Y$ unilateral the expression is
$`(a-H(W_Y))\cdot q+(1-\alpha)[H(Y)-H(Z)]`$, with the row-entropy vector
understood; interchange the arms for the other chart. For either
orientation $(A,B)$, write $c$ for an integer column of an arm
before division by the common denominator. The checker verifies

```math
\sum_{c\in W_A}\frac{(d\cdot c)^2}{\min_x c_x}
 < \sum_{c\in W_B}\frac{(d\cdot c)^2}{\max_x c_x}
```

omitting zero numerators. For $A=Y$ take $d=(0,-1,1)$;
for $A=Z$ take $(10,-21,11)$ at denominator 24 and
$(17,-47,30)$ at denominator 5000 below. In the open triangle
the negative directional second derivative of $`H(qW_A)`$ is the
left sum with $`q\cdot c`$ in place of the minimum, divided by the
channel denominator. The comparison makes $`H(qW_A)-H(qW_B)`$
convex along $d$. Move to an edge, using continuity at its ends.
This avoids assuming that an arm with more than two outputs has a
nontrivial left kernel.

On a bilateral table the expression is

```math
a\cdot q+(1-\alpha)H(Y)+\alpha H(Z)+H(U,V)-H(U,Y)-H(V,Z).
```

Write the cell masses as
$((1-u)s,(1-u)(1-s),ut,u(1-t))$. Cover $[0,1]^3$ in these
coordinates. If $s,t$ are both in $[0,1/8]$ or both in $[7/8,1]$
the column mass is in an end band, covered in the transposed coordinates
with arms and weights interchanged. Every face is included.

For binary entropy on an interval of width $d$, with
$`p_*=\min p(1-p)`$ on it, an upper on the chord error is

```math
\min\{0.7d,\ d^2/(8p_*)\},
```

omitting the second term at zero. Indeed the gap is the information in
a mixture of the two endpoints; their common mass $1-d$ needs no
information and the rest costs at most $`d\ln2`$. The quadratic bound
follows by the second derivative. This charge covers **both** output
events when using one binary probability. For a larger alphabet sum the
charges over all atoms $`-p\ln p`$, replacing $`p_*`$ by the minimum
of the atom. The same linear bound works since translating the interval
right decreases its curvature and the error at the origin is at most
$d/e$, where $e$ is the base of natural logarithms.

Interpolate $u$ first. The row-path identity above shows that
**only** $`(1-\alpha)H(Y)`$ needs a chord charge: $`H(V\mid U)`$
and $`H(Y\mid U)`$ are affine in $u$, and both $`-H(V\mid Z)`$
and $-H(Z)$ are convex. Then at each endpoint of $u$ interpolate
$s,t$. The score minus $H(U,V)$ is affine plus
$`-H(U\mid Y)-\alpha H(Y)-H(V\mid Z)-(1-\alpha)H(Z)`$, hence convex
in the masses. Only the two binary conditional entropies in $H(U,V)$
need charges, with weights $1-u,u$. Output means are separately
affine, so corner ranges bound all denominators and directional widths.
When one $u$-endpoint is an empty row face the unilateral bound
already pays for it. At fraction $`\lambda`$ toward the other one,
curvature costs at most $`\lambda(1-\lambda)d^2/(2p_*)`$; if all
denominators are positive, charge $`d^2/(2p_*)`$ to the other endpoint
alone, with the appropriate weights. Bisect until every required
corner plus its charges clears the ceiling. This is a continuum proof,
not a sampled maximum.

### Six strictly positive two-receiver examples

Choose $`Y_i,Z_j`$ from the dictionary, using the six shapes below.
Rows are ordered by input, separated by semicolons; divide by 5000
and take the product coupling. Every row is strictly positive.

```text
Y2   15 4985; 4709 291; 4711 289
Y3   10 4985 5; 3414 291 1295; 3416 289 1295
Y4   10 3500 1485 5; 2200 200 91 2509; 2202 199 90 2509
Y5   6 4 3500 1485 5; 1400 800 200 91 2509; 1402 800 199 90 2509
Z2   258 4742; 3300 1700; 4999 1
Z3   258 3000 1742; 3300 1100 600; 4998 1 1
Z4   158 100 3000 1742; 2100 1200 1100 600; 3200 1798 1 1
```

| $`(i,j)`$ | $`M_1`$ at most | Physical $`R_2/2`$ above | $`M_2/2-M_1`$ above |
|---|---:|---:|---:|
| $`(2,2)`$ | 0.893229133934490009 | 0.893247478643576155 | 0.00001834470908613 |
| $`(3,2)`$ | 0.893240858419055653 | 0.893258920898318859 | 0.00001806247926319 |
| $`(3,3)`$ | 0.892606775787643888 | 0.892624594485099790 | 0.00001781869745589 |
| $`(4,3)`$ | 0.892728459960805846 | 0.892743878603080647 | 0.00001541864227478 |
| $`(4,4)`$ | 0.892743023493724975 | 0.892758361256076537 | 0.00001533776235155 |
| $`(5,4)`$ | 0.892745832387714810 | 0.892761124332503766 | 0.00001529194478894 |

For each row the companion `INTERIOR` gives the price numerator at
scale $10^{30}$, three rate comparators and the two arrays of
**joint** counts. The ten one-use counts, denominator $10^{30}$,
fill the two-column tables $A=(0,2), B=(0,2;1,2), C=(0,0;1,2)$
in row-major order. Take the references from that law. The 74 two-use
counts, denominator $10^{16}$, first fill the six entries
$(00,02,20;11,12,21)$ and then the five product maps
$AA,BB,BC,CB,CC$. Enumerate the first map's cells outside the second's;
use the pair of row indices and the pair of column indices as labels.
The **maps**, not necessarily the masses, are products. The same
affine-price proof, edge test and closed boxes certify each upper.
The one-use trial lies strictly between the displayed ceiling minus
$`57\cdot10^{-18}`$ and that ceiling minus $`56\cdot10^{-18}`$.

Exact nonzero minors certify maximal marginal ranks and rank three of
the concatenated matrix. All rows within an arm are distinct and no
two columns are proportional. Thus the common left kernel is zero
throughout, and **both individual** left kernels vanish in exactly the
last four rows. In each fixed shape these properties and strict gaps
persist locally: freeze the positive references and price, maximize the
continuous priced score over the finite list of compact charts, and
keep the physical two-use law fixed. Both values are continuous. No
uniform radius across shapes is asserted.

### Separate operational bracket

Return to the denominator-24 channel. For the lower bound use three
tile types $A,B,T$ of lengths $(1,1,2)$ and **site** shares
\((1613048726251695095980785,7986359557874413601007016,
400591715873891303012199)/10^{25}\).
An entry $(a,b,d,k)$ denotes total mass $k/10^{25}$, split uniformly
over the mask pairs with sizes $a,b$ and intersection size $d$.
Use the same mask encoder as above.

```text
A  (0,0,0,7896921194384298837568786) (1,0,0,2103078805615701162431214)
B  (0,0,0,3747877012529521923884431) (0,1,0,690719748494056196286348)
   (1,0,0,2345904005455347188324322) (1,1,1,3215499233521074691504899)
T  (0,0,0,665642853415828881003380) (0,1,0,6448022761968833844032603)
   (2,0,0,81748766654943974503836) (2,1,1,2804585617960393300460181)
```

Make an integral schedule with these shares $`w_i`$, repeat independently,
and put a uniform permutation of all sites in the cloud. Let $`P_{io}`$
be tile $i$'s output law on arm $o$, $`p_o`$ its overall weighted mean
zero fraction, $`h_i`$ the tile length and $`J_i`$ the tile's private score.
Conditional bills add. The zero fraction concentrates at $`p_o`$; given
the count the shuffled output is uniform, so its entropy per site tends
to $`h_2(p_o)`$ by the binomial type bounds. The two limiting endpoints are

```math
B_o=h_2(p_o)+\sum_i w_i[J_i-H(P_{io})]/h_i .
```

The smaller is strictly between 0.7608766583604186121891 and
0.7608766583604186121897. This is an achievable **limit**, not the
score of a two-site mixture or an asserted optimum of a restricted
family. No stationarity claim about the rational masses is needed.

**Finite realization near the limit.** At length $L=48$ put a
lottery over $(i,k)$ in the cloud, followed by a uniform shuffle.
Use $i$ copies of $A$, $k$ of $T$, and $L-i-2k$ of $B$,
independent conditional on the lottery. The support in order is

```math
(8,0),(12,0),(17,0),(5,1),(8,1),(13,2),(4,4),(0,6),(0,7).
```

For each arm $o$ let $`S_o`$ count output zeros. Specify **one**
lottery by normalization and the eight equations
$`\mathbb E\binom{S_o}{j}=\binom Lj p_o^j,\ 1\le j\le4`$.
The checker convolves the actual tile count laws, solves this rational
system, verifies uniqueness, strict positivity and the expected site
shares, and checks both physical endpoints. At this length, or after
$m$ independent repetitions and one global cloud shuffle, the exact
per-use endpoint is

```math
B_o-\frac{D(\mathcal L(S_o^{(m)})\Vert{\rm Bin}(Lm,p_o))}{Lm},
```

where $`S_o^{(m)}`$ is the sum of the counts. Indeed the shuffled root
is uniform on count classes, and its conditional bills have not been
symmetrized. For $m=1$ the rate exceeds **0.76087665821858**.

For a short certificate at $m=2048$, fix an arm, $`p=p_o`$ and
$v=p(1-p)$. Define

```math
1+\sum_{j=5}^{48}a_j z^j=
 \mathbb E\big[(1+(1-p)z/\sqrt v)^{S_o}
                 (1-pz/\sqrt v)^{48-S_o}\big].
```

The missing coefficients vanish by the moment equations. Before
division by $v^{j/2}$ the coefficients are rational. Using
$`2v\le\sqrt v`$ on the last factor for odd $j$, the checker
certifies $`\eta=\sum|a_j|<3/4`$ and
$`D_1=\sum a_j^2/\binom{48}j<10^{-8}`$. For an exchangeable word,
the chi-square divergence $`D_m`$ from the product reference is

```math
\sum_{\ell>0}\frac{([z^\ell](1+\sum a_j z^j)^m)^2}{\binom{48m}\ell}.
```

Indeed the products of distinct standardized zero indicators form
an orthonormal basis under the product law. The coefficient is the
sum of the $`\binom{48m}\ell`$ equal expectations on that level
after the shuffle. Parseval gives the formula, also for the counts.

In this weighted Euclidean norm group terms by the number $b$ of
nonconstant factors. For $b=1$ the squared norm is at most
$`m^{-3}D_1`$, since $`\binom{48m}j\ge m^j\binom{48}j`$. For each
$b$, $`5b\le\ell\le48b`$ implies
$`\binom{48m}\ell\ge\binom mb^5`$: choose $b$ entries from each of
five disjoint $m$-sets and fix the rest outside them. Thus the
norm is at most $`\eta^b\binom mb^{-3/2}`$. Sum over $`2\le b\le m-2`$
using $`\binom mb\ge\binom m2`$, then over $m-1,m$ separately.
Triangle inequality followed by Cauchy-Schwarz gives

```math
D_m\ \le\ 3\left[m^{-3}D_1+
       \frac{\eta^4}{(1-\eta)^2\binom m2^3}+4\eta^{2m-2}\right].
```

Jensen bounds the bit divergence by $`\log_2(1+D_m)\le3D_m/2`$.
The debit per use is below $`8\cdot10^{-23}`$ on each arm. In
particular **$`M_{98304}/98304>0.7608766583604186121890`$**. Neither
this comparison nor the trial scores at shorter lengths establishes
strict increases between unrestricted optima.

For the upper bound introduce a comparison receiver [11] with rows

```math
W_K=10^{-5}\begin{pmatrix}
 7375&1333&14202&77090\\60818&9067&21112&9003\\97353&0&2647&0
 \end{pmatrix}.
```

Write $`i_o(q)=I_q(X;O)`$, $`f_o=i_K-i_o`$, $`a_Y=0.72,a_Z=0.28`$,
$`v_o=1-a_o`$. For a length $l$ code put
$`A_o=I(X^l;O^l)`$, $`\Delta_o=A_K-A_o`$, with $`\Delta_o\mid M_o`$
denoting the conditional difference. Independence gives
$`\sum_o I(M_o;K^l)\le A_K`$, so the sum of intended informations is at
most $`\sum_o[a_o A_o+(\Delta_o\mid M_o)-v_o\Delta_o]`$.
Telescope each difference using the same physical past and comparison
future. Memorylessness gives, at each site, the expected $`f_o`$ of the
input posterior, refined by $`M_o`$ in the conditional term. The coarser
posterior is the conditional mean of the finer.

Let $`P_o(q)=\min_s q\cdot s`$, with the two banks `PLANES` in the
checker at scale $10^8$. On the entire closed input triangle it verifies

```math
f_o(q)\le P_o(q)+1/200000,\qquad
 P_o(q)-v_of_o(q)\le q\cdot\mu_o+1/400000,
```

where $`10^8\mu_Y=(4400805,20968404,10439480)`$,
$`10^8\mu_Z=(1030296,17992616,3415159)`$.
The first inequality passes to the coarse posterior by concavity.
For the first test on a triangle pay only the positive $`H(qW_K)`$
chord errors; a scalar atom $`-x\ln x`$ on $[b,b+d]$ costs at most
$`\min(3d/8,d^2/(8b))`$, dropping the quadratic at zero. Translation
right reduces curvature and the zero-based maximum is $d/e$.
For the second test use one plane on the whole triangle and charge only
$`v_o H(qW_o)`$. Quartering gives 7,509 and 8,233 triangles, including
internal nodes. Finally $`A_o`$ is at most the sum of the row divergences
to a fixed output reference. With reference zero probabilities
$(51909948,53455187)/10^8$, Fano and the preceding two payments give

```math
C_\Sigma\le\max_x\sum_{o=Y,Z}
 [a_o D(W_o(\cdot\mid x)\Vert r_o)+\mu_o(x)+3/400000]
 \le0.781297377.
```

These references and weights are separate from the one-use certificate.

## 2. A strictly positive triple, all private rates positive

Let $`\tau=2^{-18},\ a=2^{-2097152},\ e=2^{-30}`$. Specify the zero
columns as

```math
Y=(1,22,22)/24,\qquad Z'=e+(1-2e)(3,14,24)/24,\qquad D=(a,\tau,a).
```

Use complements for the other columns and multiply the three marginals
conditional on each input. All 24 entries are strictly positive rational
numbers. The smallest **marginal** entry is $a$; the smallest **joint**
entry is $ae/12$, at input 2. The huge dyadic denominator is intentional,
not a rounding to zero. This channel already has a nonadditive two-arm
seed; the separation does not require all three receivers to be present.

**Upper on the full one-use scheme.** Combine
$`T=(U_{123},U_{12}),\ A=(U_{13},U_1),\ B=(U_{23},U_2)`$.
Full pair-level covering and bottom covering for just singletons 1,2 give
$`\sum_{S\ne\{3\}}(g_S-b_S)\le H(T,A,B)`$. Pack all incident layers
at 1 and the downset $`\{23,2\}`$ at 2. These disjoint cuts count those
six payloads once. Subtract $`H(T,A\mid Y)+H(B\mid T,Z')`$ from the
joint entropy above. Reverse the order for a second inequality on the
**same law**. The two right sides are

```math
I(T;O)+I(A;Y\mid T)+I(B;Z'\mid T)-I(A;B\mid T),\quad O=Y,Z'.
```

Singleton packing at 3 costs at most its unicast capacity $C(D)$.
An input-independent flag of probability $`\tau-a`$ can choose an
informative binary experiment (a click only at input 1); otherwise
click independently with probability $`a/(1-\tau+a)`$. Revealing the
flag gives $`C(D)\le\tau-a`$. Since $Z'$ is $Z$ followed by a
binary symmetric channel,

```math
M_1^{(7)}(Y,Z',D)\le M_1(Y,Z')+C(D)<0.7608463+\tau .
```

Simply deleting auxiliaries decoded at 3 would not prove this. Separately,
averaging the third independent message into an ordinary pair encoder gives
the operational upper $`C_\Sigma(Y,Z',D)\le0.781297377+\tau`$.

**Lower on two-use superletters.** Use either law a or law b of Section 1
on a fraction $`1-\tau`$. Set $`U_{12}=C,U_1=U,U_2=V`$; allocate the
cloud to user 1 and debit $`I(U;V\mid C)`$ to user 2. All other books
are constant. The individual conditional credits are positive. After
scheduling, the credits for the first two users are

```math
{1-\tau\over2}\big(I(U;Y^2\mid C)+\min_{O=Y,Z'} I(C;O^2),\
 I(V;{Z'}^2\mid C)-I(U;V\mid C)\big)
```

and strictly dominate the first two target coordinates below. The
second column is the lesser physical endpoint per use **before**
scheduling, evaluated on the *modified* rows. It is not multiplied
by $`1-\tau`$ twice.

| Pair law | Pair score above | Scheduled target tuple (bits/use) | Gain over $`M_1^{(7)}`$ above |
|---|---:|---|---:|
| a | 0.760868856982331 | $`(0.50126896,0.25959698,2^{-38})`$ | $2^{-16}$ |
| b, including the swap in the cloud | 0.760873517722300 | $`(0.50039003,0.26048057,2^{-38})`$ | $1/50000$ |

On the remaining fraction $`\tau`$ use two independent fair choices from
$`\{0,1\}`$ as $`U_3`$ and transmit them. The click has probability
$`(a+\tau)/2`$; posterior error on a click is $`a/(a+\tau)<1/64`$.
Even bounding the other posterior entropy by 1, a fair input therefore
earns more than $`\tau/4`$ bit/use because $`h_2(1/64)<1/2`$.
This gives the third-rate floor $`\tau^2/4=2^{-38}`$, stronger than
the elementary quadratic-information floor $`\tau^3/8=2^{-57}`$.
The schedule is fixed in advance, or use a zero-payload time-sharing
root. For example, law a gives in closure

```math
\frac{M_2^{(7)}}2\ge 0.50126896+0.25959698+2^{-38}
 >0.7608463+\tau+2^{-16}>M_1^{(7)}+2^{-16}.
```

**A quantitative neighborhood for the two rate statements.** Let
$`\delta=2^{-40}`$, $`h=h_2(\delta)`$. Change each binary marginal
by at most $`\delta`$ in maximum row total variation from its value
on the displayed triple. For the same upstream law use a maximal
coupling at each site. For any auxiliary $B$ and context $L$,
the change of $`I(B;O^n\mid L)`$ is at most $nh$: in each direction
use $`I(B;O^n\mid {O'}^n,L)\le H(O^n\mid {O'}^n)\le nh`$.
At one use join the cloud to the satellite on the arm paying the
cloud credit, so each endpoint changes by at most $2h$. The span
of the third click probabilities is at most $`\tau+2\delta`$; the
same visible flag argument applies, interpolating between extreme rows.
Hence uniformly over the full scheme

```math
M_1^{(7)}\ \le\ 0.7608463+2h+\tau+2\delta .
```

In the scheduled lower allow losses $2h,h$ per active physical use
for users 1,2 respectively (the debit is unchanged). For user 3 the
click probability on fair input is at least $`(\tau-\delta)/2`$,
with click posterior error at most $`2\delta/(\tau-\delta)<1/64`$.
Since $`h_2(1/64)<1/4`$, the scheduled third rate is at least
$`3\tau(\tau-\delta)/8>2^{-38}`$. The checker verifies both pairs of
individual credits after these losses and subtracts the displayed
ceiling from each *target sum*. The two differences exceed
0.000015825 and 0.000020485, respectively. Thus a fixed, rational
two-use encoder and allocation suffice throughout this ball. Membership
requires just rational row comparisons, not solving a three-user
optimization. This radius is for the **rate separation**, not for
strict positivity or the next property, and is not asserted optimal.

**No receiver is covered by a visible input-independent mixture of the
other two in the more-capable order.** At fair inputs on $`\{0,1\}`$,
$Y$ beats $Z'$ and $`\tau`$; on $`\{1,2\}`$, $Z'$ beats $Y$
and $`\tau`$, by the binary entropy formula. Give row 1 probability
$p$ against row 0. The right derivative at $p=0$ is
$`D(W_1\Vert W_0)`$ by differentiation. It is at most $`\log 24`$
on both first arms and at least $`\tau\log(1/a)-h_2(\tau)\ge7`$
on the third. Thus for some common small $p>0$ the third beats both.
A visible mixture averages the profiles. Strict positivity and these
three strict comparisons persist in some relative open neighborhood
by continuity at the three fixed priors. No radius is claimed for that
joint assertion. This is not a test deciding all channels.

## 3. Capacity four, but no exact seven-layer level

Input $`(a,b,c_1,c_2,c_3)\in\{0,1\}^5`$. Write
$`(l_1,l_2,l_3)=(a,b,a\oplus b)`$. For each row choose
$`(F,J_1,J_2,J_3)`$ uniformly from the 16 binary quadruples and set

```math
Y_i=(F,\ l_i\text{ if }F=1\text{ else }*,\ J_i,\ c_i\oplus J_i l_i).
```

This prints a $`32\times12\times12\times12`$ table: 16 joint atoms of
mass $1/16$ per row, all other entries zero. The common flag fixes a
coupling, not transmitter side information. Even erased sites have masked
payloads. This is not a two-user example with an independent third pipe:
if the two-user component is already one-use exact with a cloud, the
seven-layer scheme can put it in the pair layer and close that product.

Let $`K\sim{\rm Bin}(n,1/2)`$, $`m_n=\mathbb E|2K-n|`$. For **every**
positive integer $n$,

```math
\boxed{\quad
 {m_n\over16n}\le 4-{M_n^{(7)}\over n}
 \le {3m_n/4+3+n-2\lfloor n/2\rfloor\over n}.\quad}
```

The parity correction in the upper bound cannot be dropped from this
proof. In particular this is a statement on **one fixed table** for
all lengths, not a separate adversarial choice at each length.

**The cost of decoded portions.** For a reliable code of $N$ physical
uses reveal all flags $`\mathcal F`$. Denote each raw revealed word on
$`S=\{t:F_t=1\}`$ together with its displayed payloads by $`V_i`$.
Any pair determines the third raw view. Hence for each pair

```math
H(V_1,V_2,V_3\mid\mathcal F)
 \le 2\mathbb E|S|+3N-I(V_i;V_j\mid\mathcal F)
 =4N-I(V_i;V_j\mid\mathcal F).
```

Pooled Fano gives the operational upper 4. A tuple $B$ decoded at both
arms satisfies \(H(B)\le I(V_i;V_j\mid\mathcal F)+
H(B\mid V_i,\mathcal F)+H(B\mid V_j,\mathcal F)\), by independence
of flags and messages. The last terms are $o(N)$.
Apply this to outer codes realizing split rates on the fixed $n$-use
channel and let the outer length grow first. In bits per superletter let
$`R=\sum r_S,\ P=\sum_i r_{\{i\}},\ \delta=4n-R`$.
Each pair shares at most $`\delta`$ payload bits, so $`R-P\le3\delta`$.
This charges actual decoded portions, not auxiliary entropy.

Write $G$ for all nonsingleton labels and $`G_i`$ for the incident
ones. Subtract bottom full covering from the three singleton packing
inequalities, then condition their negative entropies on all of $G$.
With $`{\rm TC}(U)=\sum_i H(U_i)-H(U_1,U_2,U_3)`$ this gives

```math
P\le\sum_i I(U_i;Y_i^n\mid G)-{\rm TC}(U\mid G)
 \le F_n:=\sup\big[\sum_i I(U_i;Y_i^n)-{\rm TC}(U)\big].
```

The last step averages true conditional laws; the supremum allows
correlation and arbitrary stochastic encoders. Thus $`4\delta\ge4n-F_n`$.
No pair auxiliary with zero message but positive bin rate was discarded.

**Nested erasures.** Fix one law for $`F_n`$, and let $`L_i,C_i`$ be its
raw and payload words. For deterministic $s$ put $`X_s^0=(A_s,B_s)`$
for the raw inputs on $s$. The displayed payloads with complementary
masks $`j,\bar j`$ XOR to $`L_i`$. Subadditivity and uniform masks give

```math
H(C_i\oplus(J_i\odot L_i)\mid U_i,L_{i,s},J_i)
 \ge \tfrac12 H(L_i\mid U_i,L_{i,s}).
```

Set $`U=(U_1,U_2,U_3)`$ and

```math
E(s)=\sum_i I(U_i;L_{i,s})-{\rm TC}(U),\quad
 \eta_s=2|s|-H(X_s^0),\quad
 d(s)=2|s|-E(s)+\tfrac12\sum_i H(L_i\mid U_i,L_{i,s}).
```

The private deficit is at least $`\mathbb E d(S)`$, since each displayed
payload costs at most $n$ bits unconditionally. Expansion gives

```math
2|s|-E(s)=\eta_s+H(X_s^0\mid U)+{\rm TC}(U\mid X_s^0)
                 +\sum_i I(U_i;X_s^0\mid L_{i,s}).
```

For $`s\subseteq t`$, attach $`L_{i,t}`$ to $`U_i`$, project onto the
attached variables, and use this identity. Then

```math
{\rm TC}((L_{i,t})_i\mid X_s^0)
 \le {\rm TC}(U\mid X_s^0)+\sum_i H(L_{i,t}\mid U_i,X_s^0)\le2d(s).
```

Conversely every conditional pair entropy is $`H(X_t^0\mid X_s^0)`$,
also the joint entropy. Sum the three pair subadditivity inequalities:
the same total correlation is at least
$`\frac12H(X_t^0\mid X_s^0)\ge |t|-|s|-\eta_t/2`$.
Thus $`2d(s)+d(t)/2\ge |t|-|s|`$.
Sort the prefixes of lengths $K,n-K$ of a single independent uniform
permutation into $`s\subseteq t`$. Each **unsorted** prefix has the law
of $S$, and the law being tested is unchanged. By nonnegativity
$`4\mathbb E d(S)=2\mathbb E[d(s)+d(t)]\ge m_n`$.
Taking the supremum proves the claimed lower deficit.

**A constructive matching order.** Set $`k=\lfloor n/2\rfloor`$ and
choose a binary $`k\times n`$ matrix $H$. Use independent uniform
vectors $a',b'$ and payload words $`C_i`$, set $`A=a'H,\ B=b'H`$
over $`\mathbb F_2`$, and use independent satellites
$`(a',C_1),(b',C_2),C_3`$. No binning is needed. With
$`r_S={\rm rank}(H_S)`$ the first two informations are each
$`n+\mathbb E r_S`$. The third is at least $`n-(k-\mathbb E r_S)`$:
the interfering raw word is a word of the same code, with at most
$`k-r_S`$ residual bits given its revealed part.

For an iid fair $H$ and $`|s|\ge k`$, the expected number of nonzero
left-kernel vectors of $`H_s`$ is $`(2^k-1)2^{-|s|}<1`$, bounding the
expected dimension. Transpose for $`|s|<k`$. Hence a deterministic matrix
(e.g. the first minimizing exact average nullity) has
$`k-\mathbb E r_S\le1+\mathbb E(k-K)_+\le1+m_n/4`$.
The sum is at least $`3n+2k-3(1+m_n/4)`$, proving the upper deficit,
capacity 4 and the stated limiting corner. Exhaustive choice here is
finite, not claimed polynomial time.

Telescoping the binomial tails using
$`(2j-n)\binom nj=n[\binom{n-1}{j-1}-\binom{n-1}j]`$ gives
$`m_n=n2^{1-n}\binom{n-1}{\lfloor(n-1)/2\rfloor}`$.
Thus $`\sqrt{n/2}\le m_n\le\sqrt n`$: use Cauchy-Schwarz above and
$`\binom{2j}j/4^j\ge1/(2\sqrt j)`$ below (induct from $j=1$ using
$`(2j+1)/(2j+2)\ge\sqrt{j/(j+1)}`$; check $n=1$ separately).
Consequently the first $`h(\epsilon)`$ with $`M_n^{(7)}/n\ge4-\epsilon`$
satisfies

```math
\left\lceil {1\over512\epsilon^2}\right\rceil
 \le h(\epsilon)\le
 \max\left\{1,\left\lceil{9\over4\epsilon^2}\right\rceil,
                 \left\lceil{8\over\epsilon}\right\rceil\right\}.
```

The lower bound excludes every earlier length and the upper works for
the entire subsequent tail, without monotonicity. This is a sharp order
for **superletter approximation**, not a dispersion law or a blocklength
claim for fixed-error physical codes [15].

## 4. A rational channel with exact two-use closure and only even hits

Here the input alphabet is very large. There is no parameter exception
for this table. In bits/use, put

```math
C_*=\tfrac12\log\!\left(\frac{121\cdot17^{94}(1+18^8)}{2592}\right),
 \qquad g=\log(125/124)-\tfrac4{4913}\log 3 .
```

Then

```math
M_1<C_*-g<C_*-1/100,\qquad C_\Sigma=M_2/2=C_*,
 \qquad M_n=nC_*\ \Longleftrightarrow\ 2\mid n .
```

In particular $`206.57996<C_*<206.57997`$. The formula computes the
capacity to arbitrary precision **on this instance**. For odd $n$,
appending a one-use trial to $(n-1)/2$ pairs gives
$`0<C_*-M_n/n\le (C_*-M_1)/n`$. There is no uniform positive
per-use loss at odd lengths.

### 4.1 Exact row printer and two-use trial

Take

```math
D=17^3,\quad \mathcal L=(\mathbb Z/D)^6\times\mathbb Z/D,\quad
 N=D^7,\quad m=18^8,\quad \sigma=1/18,\quad c=11/102,\quad
 \kappa=1/(18\sqrt2).
```

The input is any $`(x,\ell,a,y,r,b,C_A,C_B,E)`$, with $x,a,y,b$
ternary, tags $`\ell,r\in\mathcal L`$, intercepts in $`\mathbb Z/D`$,
and offset in $`\mathbb Z/(m+1)`$. Set $`S=(x,\ell),T=(y,r)`$ and

```math
u=3{\bf1}_{x=b}-1,\quad v=3{\bf1}_{a=y}-1,\quad
 h=9+3(u+v)-uv,\qquad H_{xa,yb}=h/33.
```

For zero, one or two matches $h=2,14,17$, respectively. For
$`\ell=(z,i),r=(z',i')`$, find $`z\cdot z'+i+i'\bmod D`$ in the
successive intervals of lengths

```math
(d_0,d_1,d_2)=(t,D-325t,324t),\qquad t=17-h,
```

starting at zero. Its interval index is $j=0,1,2$. Draw independent
uniform slopes $`F_A,F_B\bmod D`$, a fair activation $`\Delta`$, and
conditionally independent noise $`\Xi`$ with mass $`1-p_j`$ at 0 and
$`p_j/m`$ at each nonzero offset, $`p_j=(j+1)/4`$. Return

```math
Y=(S,F_A,C_A+F_Aa,\Delta,\ E+\Xi\text{ if }\Delta=1\text{ else }*),
 \qquad Z=(T,F_B,C_B+F_Bb).
```

The seeds are fresh. In particular each consistent inactive atom has
probability $1/(2D^2)$, and for an active atom multiply this by the
noise probability at the observed difference. All entries are rational;
$`\kappa`$ appears only in the proof. The tags are input coordinates,
not shared randomness. Thus the table has alphabet sizes
$`81N^2D^2(m+1),\,3ND^2(m+2),\,3ND^2`$ in input, left, right
order. A row's $D^2$ slope pairs each have inactive mass
$1/(2D^2)$ and total active mass $1/(2D^2)$.

Let $`Q_j=(1-p_j,p_j)`$, $`\omega=(1/2,1/2)`$. Either tag uniform
against any fixed opposite tag gives frequencies $`d_j/D`$ by the last
coordinate. The two extreme masses become equal after tilting:

```math
\sum_j(d_j/D)\sigma^j=cH_{xa,yb}=h/306,\quad
 \sum_j(d_j/D)\sigma^j Q_j=cH_{xa,yb}\omega,\quad
 2^{(\sum_o Q_j(o)\log\omega_o-p_j\log m)/2}=\kappa\sigma^j .
```

Writing $`P_0=2\log D+\frac12\log(m+1)`$, one has
$`C_*=P_0+\log(3N)+\log(Nc\kappa)`$.

At two sites swap the local questions:
$`a_1=x_2,a_2=x_1,b_1=y_2,b_2=y_1`$. The two entries of $H$ agree.
Sample $`(x_1,x_2,y_1,y_2)`$ with probability
$`H_{x_1x_2,y_1y_2}^2/9`$; the **entrywise** square has every row and
column sum one since $`4\cdot2^2+4\cdot14^2+17^2=33^2`$.
Independently per site given these questions sample the tag pair with
probability $`\sigma^{j_i}/(N^2cH_i)`$. Single tag marginals are
uniform and, given the questions and all left tags, the noise indicators
are iid fair. The header density and entropy are

```math
p(S^2,T^2)=\frac{\sigma^{j_1+j_2}}{9N^4c^2},\qquad
 H(S^2,T^2)=\log(9N^4c^2)+2\log18 ,
```

using tilted mean $`j_i=1`$ in expectation. Use independent uniform
intercepts and offsets, constant cloud and satellites
$`U=(S^2,C_A^2,E^2),\ V=(T^2,C_B^2)`$.
Each arm knows its answers from its headers and can undo its slopes.
Uniform offsets give uniform active reads before conditioning on $U$;
the expected remaining noise entropy equals that of one site. The only
debit is $I(S^2;T^2)$, no greater than either header entropy, so it
can be charged to the right satellite while leaving both rates positive.
Hence the physical score is

```math
2P_0+H(S^2,T^2)-(1+\tfrac12\log m)=2C_* .
```

These are correlated auxiliaries, not correlated messages. Independent
products attain all even lengths.

### 4.2 A tensor inequality

Let $`P=\mathbf1\mathbf1^{\mathsf T}/3,\ Q=I-P,\ \rho=8/11`$ and

```math
K_{aa'}=\rho+(1-\rho){\bf1}_{a=a'},\quad
 K=(27/11)(P+Q/9),\quad G=I_3\otimes K,\quad L=P+Q/3 .
```

With $`J_0`$ the swap of the tensor factors,

```math
H=G^{1/2}(I-2Q\otimes Q)J_0G^{1/2}.
```

Indeed $`\sqrt K=\sqrt{27/11}\,L`$; after the swap the middle
calculation gives $`(27/11)(L\otimes L-2Q\otimes Q/9)`$.
The factor between the square roots is orthogonal.

For $`s=(x,\ell),t=(y,r)`$, $`o\in\{0,1\}`$ define

```math
\mathcal D_{sao,tb}={\sigma^j Q_j(o)\over Nc\sqrt{\omega_o}},
 \quad (G_L)_{sao,s'a'o'}={\bf1}_{s=s',\,o=o'}K_{aa'},\quad
 (G_R)_{tb,t'b'}={\bf1}_{t=t'}K_{bb'} .
```

On tag constants the matrix has entries
$`H_{xa,yb}\sqrt{\omega_o}/N`$; the remainder has zero sums along both
tags in every block. The mean has norm one after whitening by the two
inverse Gram square roots. For the remainder a block is a function of
$`z\cdot z'+i+i'`$, divided by $N$, minus its mean. Before centering,
nonnegativity bounds every normalized Fourier coefficient by the mean
$`H_{xa,yb}\sqrt{\omega_o}`$. Distinct frequencies have orthogonal
domain and range spaces because of $i,i'$. For a character of order
$`r_0`$, the matrix $`(\chi(vw)/D)_{v,w}`$ times its adjoint has entries
$`{\bf1}_{v=v'\bmod r_0}/D`$, of operator norm $`1/r_0`$.
The last-coordinate factor has norm one. The six bilinear coordinates
therefore give $`r_0^{-3}\le1/D`$ at every nonzero frequency. The
Frobenius norm of the array of block bounds is $3/D$, since
$`\sum H_{xa,yb}^2=9`$. Passing to input block norms gives the same
ordinary norm bound on the remainder. Whitening costs at most
$`(1-\rho)^{-1}=11/3`$, leaving strict contraction off the mean.
Tensoring and Cauchy-Schwarz now give, for every length,

```math
l^{\mathsf T}\mathcal D^{\otimes n}r
 \le \|l\|_{G_L^{\otimes n}}\|r\|_{G_R^{\otimes n}},\qquad
 \|l\|_A^2=l^{\mathsf T}Al.                                      \tag{1}
```

Positive equality at unit norms forces both vectors constant in all
tags: every tensor sector with a centered tag has norm strictly below
one, and the invertible Gram roots commute with tag projections.

**Smoothing arbitrary answers.** Set $`\alpha=1-2/D`$. At a fixed
header and indicator word the answer kernel in (1) is
$`k_{ab}=\rho^{d_H(a,b)}`$. Changing one answer letter reduces an entry
by a factor no worse than $`1/972>\rho^{24}`$, and
$`\alpha>48/49`$. In general let the exponent be $`r_*=24`$ and
$`\alpha>2r_* /(2r_*+1)`$. For any answer prior $p$, put
$`v=kp,\ l_a=p_a/\sqrt{v_a}`$. Then $`l^{\mathsf T}kl\le1`$ by
$`1/\sqrt{v_av_b}\le(1/v_a+1/v_b)/2`$. For any positive $h$ with
$`h_b/h_a\ge k_{ab}^{r_*}`$,

```math
{\sum_b l_b h_b\over h_a}
 \ge {\sum_b p_b k_{ab}^{r_*+1/2}\over\sqrt{v_a}}
 \ge {\max(p_a,v_a^{r_*+1/2})\over\sqrt{v_a}}
 \ge p_a^{2r_* /(2r_*+1)}\ge p_a^\alpha .                         \tag{2}
```

Use $`v_b\le v_a/k_{ab}`$ by the triangle inequality, then the
diagonal and Jensen, then split at $`v_a=p_a^{2/(2r_*+1)}`$.
The last comparison is strict when $`0<p_a<1`$.

On the left allow an indicator-word template $`\pi_a(o)`$.
Normalize $`p_a\pi_a(o)^{1/(2\alpha)}`$ by its sum $`Z_o`$, apply (2)
and scale the resulting vector by $`Z_o^\alpha`$ (zero at $`Z_o=0`$).
This gives

```math
\sum_b l_{bo} h_b\ge p_a^\alpha\sqrt{\pi_a(o)}h_a,\qquad
 \sum_o l_{\cdot o}^{\mathsf T}k l_{\cdot o}
 \le\sum_o Z_o^{2\alpha}\le1 .                                  \tag{3}
```

The last step is convexity, strict if templates differ on the support.
The chosen vectors depend only on the priors and templates, never on
the opposite header.

### 4.3 From the physical score to (1)

In this subsection single symbols also denote whole words. A fresh
uniform slope $F$ gives

```math
H(C_A+FA\mid F,L_0)\ge\alpha H(A\mid L_0)
```

for any context jointly independent of the slope with the input.
In one letter concavity reduces to $`C_A`$ a function of $A$ at
fixed context. Each answer is ambiguous for at most two slopes since
nonzero answer differences are units modulo $D$. On ambiguous reads
bound posterior entropy by cross entropy against the prior; the total
loss is at most $`2H(A\mid L_0)/D`$. For words replace one read at a
time by an independent retention of that answer with probability
$`\alpha`$, conditioning on the other reads and all seeds. The
one-site inequality pays for each replacement. A random retained
subset has expected entropy at least the retention probability times
the word entropy, by conditioning on **all** preceding letters in the
chain rule.

Fix a cloud cell, write $A,B$ for the answer words, $`L_0=(S,U)`$,
and $`J_\Delta`$ for the active shifted reads. Apply the slope bound
conditional on those reads. The left payload entropy given $`L_0`$
and the seeds is at least

```math
H(J_\Delta\mid\Delta,L_0)+\alpha H(A\mid J_\Delta,\Delta,L_0)
 \ge\alpha H(A\mid L_0)+\tfrac12 H(\Xi\mid L_0,A).
```

Indeed one may first condition the reads further on $A$, with
excess $`(1-\alpha)I(A;J_\Delta\mid\Delta,L_0)`$. Given the other
reads and context, a shifted mixture consists of a constant vector of
entries $`\bar p/m`$ plus nonnegative masses at the possible shifts
totaling $`1-\bar p-\bar p/m`$, where $`\bar p`$ is the conditional
mean of $`p_j`$. It is a mixture of permutations of the unshifted
distribution. Replacing each shifted read by the unshifted one cannot
increase entropy. Use the retained-subset argument at probability
$1/2$. This handles correlated input offsets.

Bound the cloud minimum by its half-sum. The positive output entropy
terms are half the sum of unconditional and cell-conditional output
entropies. Bound their payloads by $`nP_0`$; the seed entropies cancel.
With the preceding lower charges on the negative terms the score is at
most

```math
nP_0+\tfrac12[H(S)+H(T)]+\mathbb E_C\Phi ,
```

where the outside entropies are unconditional and in a fixed cell

```math
\Phi=I(U;S)+I(V;T)-I(U;V)-\tfrac12[H(S)+H(T)]
 -\alpha H(A\mid S,U)-\alpha H(B\mid T,V)-\tfrac12 H(\Xi\mid S,U,A).
```

Put $`p_{su}(a)=P(A=a\mid s,u),p'_{tv}(b)=P(B=b\mid t,v)`$, and
let $`\pi_{sua}`$ be the law of the noise indicator word given $s,u,a$.
Its nonzero tail symbols are conditionally uniform and independent.
By the calibration in Section 4.1 the last term equals the input and
auxiliary expectation of

```math
\sum_i\log(\kappa\sigma^{j_i})+
 \mathbb E_{o\sim\otimes_i Q_{j_i}}\log
             \sqrt{\pi_{sua}(o)/\omega^{\otimes n}(o)} .
```

Move the inner expectation inside the log for an upper. Expand
$`I(U;S)+I(V;T)-I(U;V)=H(STUV)-H(U\mid S)-H(V\mid T)-H(ST\mid UV)`$
and drop the last subtraction. Write negative entropies as expected
log probabilities, maximize over the two answers at each $s,t,u,v$,
then apply $`H(X)+\mathbb E\log z_X\le\log\sum_x z_x`$ to $X=STUV$.
It follows that

```math
{2^\Phi\over(Nc\kappa)^n}\le
 \sum_{s,t,u,v}\sqrt{P_S(s)P_T(t)}P(u\mid s)P(v\mid t)
 \max_{a,b}\left[
 p_{su}(a)^\alpha p'_{tv}(b)^\alpha
 \sum_o\sqrt{\pi_{sua}(o)}(\mathcal D^{\otimes n})_{sao,tb}
 \right].                                                       \tag{4}
```

Null conditionals may be completed arbitrarily. Freeze one $u$ per
$s$ and one $v$ per $t$ independently with the displayed laws;
the sum is an average over these choices. For each choice (3) applied
in $a$, then (2) in $b$, dominates each maximum by the corresponding
bilinear sum. Multiply the vectors by the square roots of the header
masses. Their Gram norms are at most one since distinct headers and
distinct row indicators are orthogonal. Hence (1) bounds (4) by one.
The two outside header entropies are at most $`n\log(3N)`$ each.
This proves $`M_n\le nC_*`$ **without** assuming the encoder uses
local answers.

**Quantitative one-use gap.** For every pair of ternary maps $f,g$
form $`A_{xy}=h(x,f(x),y,g(y))`$, $`B=A^{\mathsf T}A`$,
$`v=B^2\mathbf1`$. The complete $27^2$-case integer check is

```math
0<10000 Bv<(99\cdot33)^2v
```

componentwise. Weighted row sums give $`\|A/33\|_2<99/100`$.
In (4) at $n=1$ bound the maximum by the sum over answers, normalize
the two powered priors, and average deterministic choices per header.
Each powered total costs at most $`3^{1-\alpha}`$. For each choice
the ordinary vectors have norm one, so the centered part costs at most
$3/D$. On the mean, the indicator affinity is at most one. Group the
weights as $`N^{-1/2}\sum_\ell\sqrt{P_S(x,\ell)}`$ and similarly on
the right; their norms are at most one. Within each group the normalized
weights average over choices of the **base** answer, so the integer
test bounds the mean even for tag-dependent choices. Thus (4) is at
most $3^{4/D}(99/100+3/D)<3^{4/D}(124/125)=2^{-g}$.
The strict bound $g>1/100$ follows from
$(125/124)^{100}>11/5$ and $(11/10)^D>3^{400}$.

### 4.4 Why odd words cannot attain

If equality holds at fixed $n$, take a maximizing trial by the initial
support argument. Every live cell and every positive-probability frozen
choice in (4) must saturate. On each live header its answer prior must be
a point mass. For a mixed right prior (2) would be strict on the maximizing
positive answer. A mixed left prior either loses norm by strict convexity
in (3), or has identical templates and then loses strictly in (2) on
any positive indicator. Equality in (1) now makes both vectors constant
in every tag, so the answers ignore the tags and the header masses are
uniform over tags at fixed base words. Using the tag mean in (4) and
bounding indicator affinity by one leaves

```math
1\le \xi^{\mathsf T}\left[\prod_i H_{x_i f_i(x),y_i g_i(y)}\right]_{x,y}
       \eta\le1 ,                                                \tag{5}
```

for whole-word maps $f,g$ and the unit square roots $`\xi,\eta`$ of
the base marginals. The upper follows from the Gram factorization:
chosen answers at distinct questions are orthogonal.

Embed $`\xi,\eta`$ on the selected answers. Equality in Cauchy-Schwarz
identifies the two Gram-rooted vectors through the orthogonal factor.
Canceling $(27/11)^{n/2}$, applying the swap and dividing by the
common total mass (reflections preserve sums) gives two probability laws

```math
\mathsf A(x,y)=\mu_x\prod_i L_{y_i,f_i(x)},\qquad
 \mathsf B(x,y)=\nu_y\prod_i L_{x_i,g_i(y)},\qquad
 \mathsf A=\bigotimes_i(I-2Q\otimes Q)\,\mathsf B .
```

They agree on any marginal keeping at most one of $`X_i,Y_i`$ per
site, since summing out either kills $`Q\otimes Q`$. In particular both
question marginals have full support by positivity of $L$.

**No self-dependence.** Fix $`X_{-i}`$, set $`F(z)=f_i(X_{-i},z)`$
with $z$ inserted at site $i$, and under $`\mathsf B`$ form
$`\Gamma_{zw}=\Pr(g_i(Y)=z,Y_i=w\mid X_{-i})`$.
Put $`\beta=\Gamma\mathbf1,\ m_z=2/9+\beta_z/3`$ and
$`v_w=\sum_{F(z)=w}m_z`$. The conditional tables for $`X_i,Y_i`$ are
$`A_{zw}=m_zL_{w,F(z)}`$, $`B=L\Gamma`$. Summing out $`Y_{-i}`$
leaves $A=B-2QBQ$; right-centering gives
$`AQ=(P-Q/3)\Gamma Q`$. Inverting gives

```math
\Gamma_{zw}=\beta_z/3+\tfrac49(v_w-1/3)
                       -m_z({\bf1}_{F(z)=w}-1/3).
```

At $w=F(z)$ nonnegativity requires $`\beta_z+4v_{F(z)}\ge8/3`$.
Each used label has mass at least $5/12$ and
$`\sum_z v_{F(z)}\ge7/4`$. With three images the latter sum is 1;
with two it is at most $2-5/12<7/4$. Thus $F$ is constant.
The reflection is its own inverse, so $`g_i`$ also ignores its own site.

Each log density now sums functions of marginals on which the laws agree.
Their symmetrized divergence therefore vanishes: $`\mathsf A=\mathsf B`$,
fixed by the reflection. A product of centered one-symbol contrasts
has zero mean if an odd number of sites carry contrasts on **both**
symbols, by its eigenvalue $-1$. In particular this applies to
$`u(X_i)v(Y_i)h(X_{-i})`$ for arbitrary $h$, centered $u$ and
$v=(2,-1,-1)$. Given $X$, the mean of $`v(Y_i)`$ is
$`v(f_i(X))/3`$, nonzero and independent of $`X_i`$ at fixed
$`X_{-i}`$. Thus $`X_i`$ is uniform given all the others. Both full
marginals are uniform by symmetry.

Comparing the equal densities pointwise, the two distinct entries of
$L$ imply $`d_H(y,f(x))=d_H(x,g(y))`$. Taking $y=f(x)$ gives
inverse Hamming isometries. Varying only $`y_i`$ in the distance
identity determines the ternary symbol $`f_i(x)`$ by three possible
differences; the right side depends only on the one coordinate where
the two $g$-words differ. Bijectivity thus gives
$`f_i(x)=\tau_i(x_{\pi(i)})`$ for symbol permutations $`\tau_i`$
and a coordinate permutation $`\pi`$, with no fixed points.
If $`\pi(i)=j,\pi(j)=k`$ are three distinct sites, the product

```math
v(Y_i)v(Y_j)v(\tau_i(X_j))v(\tau_j(X_k))
```

has a double contrast only at $j$, hence mean zero. Conditional
independence given $X$ instead gives the strictly positive mean
$`\mathbb E[v(\tau_i(X_j))^2v(\tau_j(X_k))^2]/9`$. Every cycle must
therefore be a transposition. Section 4.1 provides the converse attainment
for every even length. This is an exact-length theorem for the full
cloud-inclusive hierarchy, not an inference from testing small powers.

## 5. Supplement: other exact-length sets and an integer-capacity path

The examples here are **not** the channel of Section 4. We give the
finite printers and a qualitative equality proof. The proof uses fixed
length attainment, not a quantitative stability or undecidability
theorem. In particular, none of the following printers is used to
identify the capacity or the exact lengths of the channel in Section 4.
The printers can be enormous: one step is a proved terminating finite
search, not a claim that the tables were materialized.

### 5.1 The length test

A palette of $`m\ge1`$ tiles specifies two directed relations $`E_r,E_u`$.
A model of size $n$ is a coloring $`m_i`$ and commuting permutations
$`\sigma_r,\sigma_u`$ of the $n$ sites such that
$`E_g(m_i,m_{\sigma_g(i)})`$ for $g=r,u$. No transitivity is required.
Define

```math
\begin{gathered}
 K=4(1+256m),\quad t_0=(10^6K)^2,\quad q=t_0^4,\quad L=16q^8,\quad
 A_*=(16m)^4q^8,\\
 d=11+\lceil\log A_*\rceil,\quad r_0=5+\lceil\log(LA_*)\rceil,\quad
 B=2^{44},\quad J_0=2\cdot50^4\cdot32^8(B-1)^2,\\
 2^{2C_m^0}=(1+2^{352})\,2^{4d-217}5^{16}q^{32}J_0^{4(2r_0+1)}.
\end{gathered}
```

The core channel below has $`M_n\le nC_m^0`$, with equality exactly
on this finite test. A coloring on commuting permutations with $`b_0`$
sites violating an edge requirement gives $`M_n\ge nC_m^0-b_0`$.

Here are useful consequences, with the proof of the printer following.

* A horizontal 2-cycle with vertical self-edges gives exactly even hits.
  Take instead disjoint horizontal cycles $(12)(345)$, with the same
  vertical rule. Each cycle must have equal counts at each of its tiles,
  and disjoint copies work. Thus the five-tile table has
  $`M_1<C_\Sigma=C_5^0=M_n/n`$ for **all $`n\ge2`$**. Using only the
  3-cycle makes the first hit three. In fact every nonempty additive set
  of positive integers is obtained: use cycles of the least member and
  of the least member in each other occupied residue class modulo it.
  These generate the set; additivity is necessary by products of trials.
* For any plane tiling, place its labels at
  $`(i\bmod h,\lfloor i/h\rfloor)`$, $`0\le i<n,\ h=\lceil\sqrt n\rceil`$,
  and use additions by 1 and $h$ modulo $n$. Only the row ends and
  final wrap can fail, at most $2h$ sites. Thus capacity is $`C_m^0`$
  and $`M_n/n`$ is within $2h/n$, even if no finite model exists.
  Thus $`n\ge\lceil(4/\epsilon)^2\rceil`$ suffices for per-use error
  at most $`\epsilon>0`$ on plane-tileable instances.
* For that last case use the classical multiplier idea [20], not a
  claim of a new aperiodic tiling method. Take 26 tiles: choose
  $(p,b)=(2,1)$ or $(1,3)$,
  bottom and top digits $`a,a'\in[6]=\{1,\ldots,6\}`$, carries
  $`c,c'\in\{1-p,\ldots,b-1\}`$, and require $pa+c=ba'+c'$.
  Match digits vertically, and carries and multiplier horizontally.
  A plane exists: take a bi-infinite orbit of the bijection of $[1,6)$
  mapping $s$ to $s'=2s$ below 3 and $s/3$ otherwise. Use digits
  $`\lfloor(i+1)s\rfloor-\lfloor is\rfloor`$, and similarly for $s'$,
  and carry $`p\lfloor is\rfloor-b\lfloor is'\rfloor\in(-p,b)`$.
  A finite model would pull back to a periodic rectangle using the two
  permutation orders. Each row multiplies the positive mean digit by
  2 or $1/3$, whose nonempty product cannot be one. This gives the
  empty exact-length set with an explicit numerical approximation bound.

### 5.2 A rigid binary dictionary

Use the first lexicographic list of $K$ binary $`q\times q`$ matrices
$`D_k`$, $s=q/5$ ones in every row and column, satisfying two finite
tests. Distinct labeled rows (within or across matrices) have intersection
in $`[\lambda-\Delta,\lambda+\Delta]`$, where
$`\lambda=q/25,\ \Delta=t_0^3`$; likewise for columns. Every table made
of dictionary rows and also of dictionary columns must be one original
matrix in the original order. The latter test may enumerate all labeled
row lists.

**Why the search terminates.** Choose independent uniform regular matrices
with the stated margins. For a pair of rows let $`p_j`$ be the probability
of intersection $j$. For rows in different matrices

```math
p_{j+1}=r_jp_j,\qquad
 r_j={(s-j)^2\over(j+1)(q-2s+j+1)} .
```

Within one matrix the equality becomes $`\le`$. Choose columns with
patterns $10,01$ on the two rows. Swap the second row and compensate
in a third row. If $`a=s-\lvert{\rm col}_1\cap{\rm col}_2\rvert`$,
there are $a-1$ forward choices versus $a$ reverse choices from a
common and an absent column. Weight each switch by $1/a$, invariant
under it. This proves the upper ratio; transpose for columns.
For $`j\ge\lambda+\Delta/2`$, $`r_j\le1-1/(2t_0)`$ by expansion.
Iterating $`\Delta/2`$ times and union bounding gives upper-exception
probability at most $`B_0=A_0\exp(-t_0^2/4)`$ with
$`A_0=2(Kq)^2(q+1)`$.
Off these exceptions $`a\ge q/10`$. For $`j\le\lambda-\Delta/2`$,
$`r_j\ge1+1/(3t_0)`$; counting only the good switches gives
$`p_{j+1}\ge(1+1/(4t_0))(p_j-B_0)`$. Iterating backwards gives total
failure probability at most

```math
B_0+A_0(\exp(-t_0^2/16)+\Delta B_0/2)
 \le48t_0^{32}\exp(-t_0^2/16)<1/2 .
```

Here $`A_0\le4t_0^{14}`$ and $`t_0\ge10^{12}`$.

On this first property distinct labeled rows, and columns, have distance
greater than $q/4$. A row used $a$ times in a proposed table satisfies
$`s^2\ge as+(q-a)(\lambda-\Delta)`$, by summing intersections against
it; thus $`a\le7\Delta`$. The same holds for columns. A table different
from $`D_k`$ has a differing column, hence more than $q/4$ rows
differing at their original indices. For fixed row and column label
lists of a foreign table at least $q^2/4$ requested bit equalities
are therefore nontrivial: a tautology needs both labels aligned at the
same key. Each underlying bit occurs at most $`14\Delta`$ times, so
greedy selection leaves at least $`q^2/(112\Delta)=qt_0/112`$ disjoint
pairs. Under iid Bernoulli $1/5$ bits each pair matches with probability
$`17/25<\exp(-1/4)`$. Conditioning on all regular margins costs at
most $(q+1)^{2qK}$. Indeed each row hits a binomial mode and, given
row totals, the balanced column vector is most probable: fix all but
two columns and balance their remaining counts using the binomial
coefficients of the rows with one unplaced one. Union bounding over
lists, the second failure together with the first property costs at most

```math
(Kq)^{2q}(q+1)^{2qK}\exp(-qt_0/448)<\exp(-qt_0/500)<1/2 .
```

For the strict estimate use $`2\ln(Kq)+2K\ln(q+1)<t_0(1/448-1/500)`$.
The two success requirements consequently have positive joint probability.

### 5.3 The core matrix and channel

Use slots $g=e,r,u,w$ and eight ports $g+,g-$. A base question is
a four-sign payload and eight markers in $[q]$, written $(x,X)$
or $(y,Y)$. A left answer $A$ supplies a predicted payload $`p_g`$
and tile $`\widehat m_g`$ for each slot and an index $`a_h\in[q]`$ for
each port. A right answer $D$ supplies a tile $m'$, predictions
$`z_g`$ and indices $`b_h`$. Dictionary keys are

```math
\begin{array}{c|cc}
 &g+&g-\\\hline
 k_h^L &(+,g,p_g,y,\widehat m_g)&(-,g)\\
 k_h^R &(-,g)&(+,g,x,z_g,m').
\end{array}
```

Set $`\beta=1`$ if $`p_e=x,\widehat m_e=m'`$ and
$`E_g(\widehat m_e,\widehat m_g)`$ for $g=r,u$; otherwise
$`\beta=1/2`$.

Each of the two ordered quadruples
$(a,b,c,d')=(e,u,r,w),(e,r,u,w)$ uses its own two sign lanes.
Let $`K_0(v\mid s,t)`$ be fair for unlike signs, otherwise equal to
the common sign with probability $49/50$. Multiply four independent
coins, two for each quadruple, to form $`P_A(y)`$ and
$`\widetilde P_D(x)`$ as follows:

```math
\begin{array}{c|cc}
 &1&2\\\hline
 P_A &K_0(y^1\mid p_a^1,p_b^2)&K_0(y^2\mid p_c^1,-p_{d'}^2)\\
 \widetilde P_D &K_0(x^1\mid z_a^1,z_c^2)&K_0(x^2\mid z_b^1,-z_{d'}^2).
\end{array}
```

The base matrix is $`H=\beta H^\circ`$, where

```math
H^\circ=\sqrt{P_A(y)\widetilde P_D(x)}
 \prod_h {1\over q}
 \begin{cases}
 7/20,&D_{k_h^L}(a_h,Y_h)=D_{k_h^R}(X_h,b_h)=0,\\
 8/5,&\text{otherwise}.
 \end{cases}
```

It is rational: each of eight coin square roots is $1,5$ or $7$
divided by $`\sqrt{50}`$.

Apply the printer of Section 4.1 with base questions $(x,X),(y,Y)$
and the new answers, tags $`(\mathbb Z/J_0)^{2r_0}\times\mathbb Z/J_0`$
of size $`N=J_0^{2r_0+1}`$, and both affine reads in
$`\mathbb F_{2^d}`$ using injective answer indices. Use lexicographic
indices and the first monic irreducible polynomial of the field degree
in binary coefficient order. Keep the fair activation and $`p_j`$,
replace $m$ in the noise alphabet by $B^8$, and use

```math
M=(8/(5q))^8,\quad c=1/(BM),\quad \sigma=1/B,\quad
 \kappa=1/(B\sqrt2),\quad z=H/M,\quad v=(1-z)/(B-1)^2 .
```

The residue of the tag dot product plus the two final coordinates
modulo $`J_0`$ uses interval lengths $`J_0(v,1-(1+B^2)v,B^2v)`$.
They are nonnegative integers since \(2/B<(7/32)^8/(2\cdot50^4)\le
z\le1\) and the denominator divides $`2\cdot50^4\cdot32^8`$.
The same tilt identities hold, and

```math
C_m^0=2d+\tfrac12\log(1+B^8)+\log(LN)+\log(Nc\kappa).
```

These channels have hard zeros. The large rational dictionary only
chooses indices; all random transition probabilities are dyadic.

### 5.4 Why the finite test is exact

**Tensor comparison with possibly singular Grams.** Set
$`F_k=(3/4+(5/4)D_k)/q`$, with the constant applied entrywise.
Its rows and columns are probabilities of squared norm
$`\ell^2=5/(4q)`$. In the space of arrays on $(x,X,y,Y)$, use
unit vectors supported on the respective fixed questions, with entries

```math
\ell^{-8}\sqrt{P_A(y)}\prod_h F_{k_h^L}(a_h,Y_h),\qquad
 \ell^{-8}\sqrt{\widetilde P_D(x)}\prod_h F_{k_h^R}(X_h,b_h).
```

Distinct questions on the same side are orthogonal. For a common
question, distinct answers differ in at least one dictionary label or
index at every fixed opposite payload. Normalized squared distance on
that port exceeds $5/16$ by the dictionary, so the inner product is at
most $`27/32<\rho=7/8`$, also after averaging the coins by Cauchy-Schwarz.
Reflect the right vector by $`I-2Q\otimes Q`$ at each marker pair,
$`Q=I-\mathbf1\mathbf1^{\mathsf T}/q`$. The cross Gram is exactly
$`H^\circ`$: on levels $`v,w\in\{3/4,2\}`$ the port factor is
$[vw-2(v-1)(w-1)]/(5q/4)$.

For (1) first inflate the new $`\mathcal D`$ entrywise by $`1/\beta`$;
its mean uses $`H^\circ`$. The centered norm is at most
$`LA_*2^{-r_0}\le1/32`$ by the Fourier block argument of Section 4.2
(every nonconstant character has order at least 2). Let $G$ denote a
within-side Gram, with separate row indicators, and $`K_\rho`$ its
upper matrix replacing each answer block by diagonal 1 and off-diagonal
$`\rho`$. On the tag mean projection $P$ and its complement define

```math
\widehat G=G\otimes P+I\otimes(I-P)/16,\qquad
 \widehat K=K_\rho\otimes P+I\otimes(I-P)/16 .
```

The inflated cross map factors through the two $`\widehat G`$ Grams
with a contraction: on the mean use the actual vector maps and on the
complement use $I/4$ on each side and 16 times the centered operator.
Both hatted matrices are entrywise nonnegative with
$`\widehat G\le\widehat K`$ **entrywise**. Also
$`\widehat K\preceq K_\rho\otimes I`$ in semidefinite order, strictly
off the mean since $`1-\rho=1/8`$. Tensor the entrywise comparisons
on nonnegative vectors, then use the orthogonal tag sectors for the
last comparison. This proves (1) on the needed vectors for the original
matrix, without inverting a singular Gram; equality forces tag constants.
The slope and smoothing proof works with \(\alpha=1-(A_*-1)/2^d>
1024/1025,\ r_*=512,\ \rho^{512}<1/(3B^2)\).

Consequently the **half-sum** of endpoints is at most $`nC_m^0`$.
At equality the unconditional headers are uniform. In each live cell
(4) forces deterministic answers on live headers and removes tag
dependence as before. Use the mean of the **uninflated** matrix to
obtain (5). Its selected matrix is positive and a contraction, since
the unshaved selection has orthonormal vectors on each side and
entrywise reduction decreases the norm of a nonnegative matrix.
Equality forces full support (the positive matrix sends each witnessing
unit vector to the other), so every $`\beta=1`$. In particular both
identity tiles agree for every question pair and are fixed per site.

**Extracting the permutations.** Equality of the two unit Gram
combinations, after reflection, holds pointwise. Fix both sign words
and normalize their two marker arrays by their common sum. They are
related by the product reflection. Given $X$, the first law samples
the $`Y_i`$ independently from the selected rows, and given $Y$ the
second samples the $`X_i`$ independently from selected columns; here
$i$ indexes all $8n$ port positions. As in Section 4.4, condition
on $`X_{-i}`$. For common conditional marginals $`m_z,v_w`$ the tables
obey $`A_{zw}+D_{zw}=2m_z/q+2v_w/q-2/q^2`$. On a high row entry
$`A_{zw}=2m_z/q`$, while $`D_{zw}\ge3v_w/(4q)`$, so
$`v_w\ge8/(5q)`$. Everywhere $`v_w\ge3/(4q)`$. Two distinct high sets
would have union at least $7q/20$, requiring mass at least
$419/400>1$. Neither row nor column selection reads its own marker.
The log-density argument now equates the laws. Their marker marginals
are uniform by the contrast argument: for
$`v(w)={\bf1}_{w=1}-1/q`$ the conditional mean is either $1/q$ or
$-1/(4q)$, never zero.

Writing $`S_i(X),T_j(Y)`$ for the selected high sets, equality of the
densities with uniform marginals gives

```math
\sum_i {\bf1}_{Y_i\in S_i(X)}=\sum_j{\bf1}_{X_j\in T_j(Y)} .
```

Fix $`Y_i=w`$ and average uniformly over $`Y_{-i}`$. Each bit
$`{\bf1}_{w\in S_i(X)}`$ is additive in the individual $`X_j`$, so can
vary in at most one coordinate (two independent changes give at least
three values). Its mean over $X$ is $1/5$ by uniformity of $`Y_i`$,
so it does vary. All bits in the row use the same coordinate: otherwise
two independent changes would alter disjoint bit sets, each of size
greater than $q/4$, exceeding possible distance $2q/5$. Similarly
for columns. After subtracting $1/5$ the terms are nonzero and
centered in each of their two coordinates, hence orthogonal for distinct
coordinate pairs under uniform words. Matching equal terms gives a
permutation $`j=\pi(i)`$. Each matched table uses dictionary rows and
columns, so the no-paste property forces the same key and raw indices
$`X_j,Y_i`$ in the original order.

The common law thus factors over edges $`(X_{\pi(i)},Y_i)`$. Each edge
has centered contrasts with positive product mean (center indicators of
a high cell). A cycle longer than two would give a product on two
consecutive edges of positive expectation by independence but a double
contrast at only one position, impossible by reflection. There are no
fixed points. The raw copies force the same permutation for all payload
pairs, since one map sees only $x,X$ and the other only $y,Y$.
Matching keys therefore gives

```math
\pi(i,g+)=(\sigma_g(i),g-),\quad p_{g,i}=x_{\sigma_g(i)},\quad
 \widehat m_{g,i}=m_{\sigma_g(i)},\quad z_{g,j}=y_{\sigma_g^{-1}(j)} .
```

The identity and neighbor tests then force $`\sigma_e=1`$ and the
required directed edges.

**Why a cloud cannot conceal noncommutation.** The matched marker
products agree. Uniformity of the marker marginals at fixed signs now
makes the selected unit weights constant over markers at fixed signs.
Equating total marker masses and squaring gives

```math
p(x)\prod_i P_{A_i}(y_i)=p'(y)\prod_i\widetilde P_{D_i}(x_i)
```

for the actual cell sign marginals. The sign coin is
$`(\sqrt7)^{v(s+t)}/Z(s,t)`$, with $Z=2$ on unlike signs and
$50/7$ on like signs. The exponents agree after reindexing the
copied predictions. Thus $p(x)$ is proportional to

```math
(25/7)^{S(x)/2},\qquad
 S(x)=\sum_{\rm quadruples}\sum_i
 (x^1_{\sigma_a(i)}x^2_{\sigma_b(i)}
  -x^1_{\sigma_c(i)}x^2_{\sigma_{d'}(i)}).
```

The uniform mean of $S$ and its all-plus value are both zero. Strict
convexity bounds every cell's all-plus mass by $16^{-n}$. The
unconditional header is uniform, so each cell must attain equality.
Hence $`S\equiv0`$. Orthogonality of distinct sign monomials on
disjoint lanes yields \(\sigma_b\sigma_a^{-1}=
\sigma_{d'}\sigma_c^{-1}\) on each quadruple, i.e.
$`\sigma_w=\sigma_u\sigma_r=\sigma_r\sigma_u`$.
Both sign partitions are then constant (on the right the equivalent
relation is $`\sigma_c^{-1}\sigma_a=\sigma_{d'}^{-1}\sigma_b`$).
Thus both cell headers are uniform. Equality in the positive payload
entropy bounds also makes each old output ideal in every cell:
given the seeds all available fields are uniform and independent.
In particular **both old cloud informations vanish**. Any prescribed
lists of allowed identity tiles in a cell are respected because the
extracted answers lie in the actual conditional supports.

Conversely wire any commuting model by the displayed copies. The sign
partitions coincide and are constant. The matched marker product is
fixed by reflection: expand each kernel as a constant plus a doubly
centered part; each matched transposition contributes either zero or
two doubly centered positions. So the two uniform unit combinations
agree and the selected $`H^\circ`$ word matrix is doubly stochastic.
Its entries divided by $L^n$ give the base pair law. Even with
$`b_0`$ failed neighbor sites the same construction works with
$`\prod_i\beta_i=2^{-b_0}`$. Use the conditional tag law and independent
uniform intercepts and offsets of Section 4.1. The header density is
$`\prod_i B^{-j_i}/[(LN^2c)^n\prod_i\beta_i]`$; the entropy is
$`n\log(LN^2c)+n\log B-b_0`$. The same noise computation gives
the claimed $`n C_m^0-b_0`$, with constant cloud.

### 5.5 A fixed path with an exceptional odd hit

Use the core printer on the following disjoint components, forbidding
cross-edges. Symbols in this paragraph denote tile types, not flags.

* Four tiles of type F, $(c,b)$ binary, require right successor
  $`c'=c\oplus b`$; vertical pairs are free. In a model the F bits have
  even parity, and any even word works on a horizontal cycle.
* Three tiles of type D require right and up successors $(12)$
  and $(23)$ acting on their labels. The compositions differ at every
  label, so no commuting model uses D.
* Nine tiles $`(i,j)\in(\mathbb Z/3)^2`$ require right and up to add
  the respective unit vectors; their types are $ab$ with
  $`a={\bf1}_{i\ne0}, b={\bf1}_{j\ne0}`$.
* For the 18-tile version include two tiles of type P with a horizontal
  2-cycle and vertical self-edges. Omit this component for 16 tiles.

Let $`t\in[0,1]`$,
$`\psi_0=-t,\psi_1=(1-t)^2,\ v_{ab}=\psi_a\psi_b`$, and
$`v_{\rm F}=v_{\rm P}=0,\ v_{\rm D}=-1`$.
Read the identity tile type $z$ of the left answer. The input bit
$`B_i`$ is its designated bit on F and freely chosen elsewhere. The
key $`K_i=(z,B_i)`$ is indexed injectively in $`\mathbb F_{32}`$
in the order F, D, P, 00, 01, 10, 11 and then bit order. Add two
free field intercept inputs $`C_Y,C_Z`$. Put
$`\mathcal J=\{\mathrm F,\mathrm D,00,01,10,11\}`$,
$`V_*=\sum_{j\in\mathcal J}v_j=(\psi_0+\psi_1)^2-1`$.
The fresh public seed $F$ has this row-independent distribution:

| Outcome | Probability | Left is clean when |
|---|---|---|
| L | $`(20+V_*)/64`$ | always |
| R | $`(20-V_*)/64`$ | never |
| $(j,+)$, $`j\in\mathcal J`$ | $`(2+v_j)/64`$ | $z=j$ |
| $(j,-)$, $`j\in\mathcal J`$ | $`(2-v_j)/64`$ | $`z\ne j`$ |

These are positive and normalized since $`|v_j|\le1,-1\le V_*\le0`$.
The left is clean with probability $`1/2+v_z/32`$; the other arm is
clean on the complementary event. The clean arm reads $`B_i`$, the
other a fresh fair coin. Do not separately disclose which is clean.
Write $`D_j`$ for these reads and $`X_j`$ for the old outputs, now
using $j=Y,Z$ as an arm index. With fresh uniform independent field
slopes $`G_j`$ give each arm

```math
X'_j=(X_j,F,D_j,G_j,L_j),\qquad L_j=C_j+G_j\iota(K_i).
```

The only varying probabilities are those of the 14 seed outcomes,
polynomials of degree at most four with dyadic coefficients. In
particular dyadic parameters give dyadic tables of fixed support.

**Upper and exactness.** Use word notation and cloud $R$. Let $A'$
be the half-sum of endpoints on this table and $A^0$ that on the
core with enlarged cloud $(R,K)$ and the same satellites. Define

```math
\begin{split}
 a_j&=n-H(D_j\mid X_j,F),& h_j&=H(K\mid R,X_j,F,D_j),\\
 b_j&=5n-H(L_j\mid X_j,F,D_j,G_j),&
 c_j&=5n-H(L_j\mid R,X_j,F,D_j,G_j).
\end{split}
```

All are nonnegative. With $`\alpha=1-13/32=19/32`$,

```math
A'\le A^0+\tfrac{21}2n-H(K\mid R,U,V)
      -\sum_j[(\alpha-1/2)h_j+(a_j+b_j+c_j)/2].                 \tag{6}
```

To verify this, expand both scores. In a fixed $R$-cell removing
conditioning on $K$ from the old terms, **including binning**, changes
them by
$`-H(K\mid U,V)+\sum_j[H(K\mid X_j,U_j)-H(K\mid X_j)/2]`$
with $`U_Y=U,U_Z=V`$. Adding the cell bit terms
$`H(D_j\mid X_j,F)/2-H(D_j\mid X_j,U_j,F)`$ changes each bracket to

```math
-H(D_j\mid K,F)/2-H(K\mid X_j,F,D_j)/2
                      +H(K\mid X_j,U_j,F,D_j).
```

At most 13 other keys can collide at a slope, so the negative slope
term pays at least $`\alpha`$ times the final entropy by Section 4.3.
Bound the remaining fraction by removing $`U_j`$. The two bit-noise
entropies sum to $n$; the unconditional positive bit terms give
$`n-\sum_j a_j/2`$ and the positive slope terms give
$`10n-\sum_j(b_j+c_j)/2`$. This proves (6).

The ceiling before padding is $`C'_m=C_m^0+21/2`$. At an exact hit
take an actual attaining trial. Both endpoints tie; (6) forces all
deficits zero and equality in the old half-sum. Each live old cell
has a model compatible with its key word, and $`I(R,K;X_j)=0`$ by
Section 5.4. On the all-blank seed word for an arm, $`h_j=0`$ implies
$`H(K\mid R,X_j)=0`$, hence $`H(K\mid R)=0`$. On the all-clean word
$`a_j=0`$ gives uniform $B^n$, so $`H(R)\ge n`$.
In fact chain rule gives

```math
I(R;X'_j)=I(R,K;X_j)+n-H(D_j\mid K,F)-H(K\mid R)
                           +h_j-a_j+c_j-b_j .
```

The tie thus implies $`\mathbb E\sum_i v_{z_i}=0`$ and both cloud
informations are $n/2$.

On seed word all $`(\mathrm F,+)`$, $`a_Y=0`$ makes $`D_Y`$ uniform,
so $`\prod_i(1+3(-1)^{D_{Y,i}})`$ has mean 1. Conditional on the key
word, averaging the blank positions leaves the product over F sites
of $4$ or $-2$. Even parity makes this one if there are no F sites
and at least two otherwise. Hence F is absent almost surely, even in a
mixture of site sets. D is impossible. Each nine-tile orbit uses all
nine labels equally often by bijectivity; its size is a multiple of
nine and its contribution per nine sites is

```math
(\psi_0+2\psi_1)^2=((2t-1)(t-2))^2 .
```

P contributes zero and has even size. Thus a test orbit is allowed at
equality only for $t=1/2$. Conversely use any allowed model, its old
trial, independent uniform intercepts appended to the satellites and
a uniform $n$-bit cloud $B^n$. The keys are then known in each
cell. The slopes contribute $10n$ private bits; the two cloud credits
are $`n/2\pm\sum_i v_{z_i}/32`$. This attains the ceiling on the
indicated lengths, with minimum cloud entropy $n$ and support $2^n$.

For **every** $n$ there is also a trial with total block deficit
$2^{-n}$: use only F, a uniform even-parity bit word in the cloud
and a horizontal cycle carrying its potentials. Old outputs are ideal
in every cell. Every proper subset of the bits is uniform. The only
entropy loss per arm is one bit when all its sites are clean, probability
$2^{-n}$; the expected conditional noise remains $n/2$.
This proves the operational answer even on a path with no finite hit.

### 5.6 Integer normalization

For each pair

```math
(x,e)=(1+2^{352},1),(5,16),(q,32),(J_0,4(2r_0+1))
```

write $x=2^v p$ with $p$ odd. Take $`f=2\lceil\log p\rceil+2`$,
$`h=(-2^{f+1})\bmod p,\ b=3p^2-3h,\ c=hp^2`$, and
$d'=(2^{f+2}-6p^2+2h)/p$. Use four disjoint symbol groups of sizes
$(3,b,c,d')$, with respective weights per symbol $(p,1/p,1/p^3,1)$.
The group sizes are integers, $`b\ge2,d'\ge4`$. A private input selects
four distinct symbols with group counts $(3,0,1,0),(2,2,0,0)$ or
$(0,0,0,4)$, omitting the first if $c=0$. Output a uniform one of
the four. Total symbol weight $Z=2^{f+2}/p$; every row has product
of its four weights one, hence divergence $`\log(Z/4)=f-\log p`$ to
the normalized weights. This upper is attained: mix patterns with
probabilities $4c/(p^3 Z),2b/(p Z),d'/Z$ and choose subsets uniformly
in each group. The output equals the reference by $3p=b/p+3c/p^3$.
Independently erase with probability $1/2$ and show the flag.

Append $e$ independent such erased links to the left arm only for
each pair. Each adds its capacity times $n$ to $`M_n`$: the two
increments are $`I(R,U;\text{link}\mid X'_Y)`$ and
$`I(U;\text{link}\mid R,X'_Y)`$, bounded by the link capacity in block
units by freshness, with equality using independent optimal link inputs
appended to $U$. At a hit both increments are equal, so the link
adds no cloud information. Since $`2^{2C'_m}=2^{4d-196}\prod x^e`$,
the final answers are

```math
R_m=\tfrac12[4d-196+\sum e(v+f)],\qquad
 M_1<C_\Sigma=R_m,\qquad 0\le nR_m-M_n\le2^{-n}.
```

| Printer | $`R_m`$ in bits/use | Exact lengths at $t=1/2$ | Exact lengths elsewhere in $[0,1]$ |
|---|---:|---|---|
| 16 tiles | 4,590,924 | positive multiples of 9 | none |
| 18 tiles | 4,613,948 | $2,4,6,8$ and every $`n\ge9`$ | positive even integers |

Indeed $9a+2b$, $`a,b\ge0`$, gives every positive even length and
all odds at least nine. The 18-tile path always has $`M_2/2=C_\Sigma`$.
The qualification at $t=1/2$ applies to this path, **not** to the
paired channel in Section 4. The last error bound is per **block**.
Consequently $`n\ge\max(1,\lceil\log_2(1/\epsilon)\rceil)`$
suffices for per-use error $`\epsilon>0`$ along both paths. Numerical
approximation can be easy even when exact finite attainment fails;
no decision procedure for general channels follows.

## Reproduction and proof status

Run the companion Python 3.10+ file with `python3 -B -I -O` followed by
its filename. It reads no external packets and uses only the standard
library. A failed inequality, exhausted subdivision budget or unresolved
grid interval raises an error even under `-O`. The constants `ONE`,
`TWO`, `LEFT_ROWS`, `RIGHT_ROWS`, `INTERIOR`, `MASK_LAW`, `TILES`,
`COMPARISON`, `PLANES` and the functions
`paired_probability` and `flagged_row` specify the corresponding data.
The four base mask tables are expanded to eight cloud states to account
for the fair swap. The certificate is self-contained; in particular
no stored list of accepted boxes or floating-point optimum is used.

Entropy atoms are enclosed in integer ticks of $2^{-112}$ nat, then
converted to signed rational interval sums. For a ratio $`a/b\ge1`$
remove a power $2^e$ of two and split the reduced ratio $`x\in[1,2)`$
into $j/4096$ and $4096x/j$, $`j=\lfloor4096x\rfloor`$. Cache
the first logarithm. Write each factor as $(1+z)/(1-z)$,
$`0\le z\le1/3`$. The first 40 odd terms of
$`2\sum_{j\ge0}z^{2j+1}/(2j+1)`$ omit at most
$2z^{81}/[81(1-z^2)]$, below one tick. Flooring $z$ and then
its square costs less than $5/3$ ticks in the square. Power error
obeys $`e_{\rm next}\le e/9+5/9+1`$, hence is below two ticks; even
after flooring the division each term loses less than three. Once the
stored power is zero all subsequent stored terms are zero. An allowance
of 256 ticks per factor, also for each copy of $`\ln2`$, suffices;
thus $256(e+2)$ ticks cover the whole log. The covers use upper
cost endpoints and a downward threshold.

At denominator 24 the one-use certificate visits 288 edge intervals
and 34,369 bilateral boxes. In the order of the six denominator-5000
rows the counts are $(216,226,226,216,216,214)$ and
$(120745,120581,121433,121655,121567,121535)$, including internal
nodes. All start from the **closed** charts; no maximizer location
or optimizer tolerance is supplied. The two additional finite shuffle
checks solve a single lottery shared by both receivers and bound its
amplification, not the capacity of a tile alphabet.

The small-channel results are computer-assisted: all seven original
ternary comparisons also have independent outward fixed-point and
directed 256-bit MPFR replays at their original precision. The tighter
displayed one-use ceilings use the closed-box proof given here. The
denominator-24 all-code comparison uses
separate posterior inequalities, not the one-use certificate. The
three-receiver projection and the arbitrary-length arguments are
analytic. The checker tests finite inputs to those arguments, including
all 729 one-site selections, the reflection identity at all simplex
vertices, both integer capacity normalizations, the 32 transition rows,
linear-code controls through length five and binomial identities through
length 129. It does not extrapolate the parity or convergence theorems
from these lengths, perform the enormous dictionary search, or verify
the coding theorems in a proof assistant.

## References

[1] T. M. Cover, "Broadcast channels," *IEEE Transactions on Information
Theory* 18(1), 2-14, 1972. [DOI](https://doi.org/10.1109/TIT.1972.1054727).

[2] K. Marton, "A coding theorem for the discrete memoryless broadcast
channel," *IEEE Transactions on Information Theory* 25(3), 306-311,
1979. [DOI](https://doi.org/10.1109/TIT.1979.1056046).

[3] A. El Gamal and E. C. van der Meulen, "A proof of Marton's coding
theorem for the discrete memoryless broadcast channel," *IEEE Transactions
on Information Theory* 27(1), 120-122, 1981.
[DOI](https://doi.org/10.1109/TIT.1981.1056302).

[4] A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge
University Press, 2011, ch. 8. [DOI](https://doi.org/10.1017/CBO9781139030687).

[5] A. A. Gohari and V. Anantharam, "Evaluation of Marton's inner bound
for the general broadcast channel," *IEEE Transactions on Information
Theory* 58(2), 608-619, 2012. [DOI](https://doi.org/10.1109/TIT.2011.2169537).

[6] V. Anantharam, A. Gohari and C. Nair, "On the evaluation of Marton's
inner bound for two-receiver broadcast channels," *IEEE Transactions
on Information Theory* 65(3), 1361-1371, 2019.
[DOI](https://doi.org/10.1109/TIT.2018.2880241). Earlier version:
"Improved cardinality bounds on the auxiliary random variables in Marton's
inner bound," *IEEE ISIT*, 1272-1276, 2013.
[DOI](https://doi.org/10.1109/ISIT.2013.6620431).

[7] C. Nair, Z. V. Wang and Y. Geng, "An information inequality and
evaluation of Marton's inner bound for binary input broadcast channels,"
*IEEE ISIT*, 550-554, 2010. [DOI](https://doi.org/10.1109/ISIT.2010.5513519).
Journal article of that title: Y. Geng, V. Jog, C. Nair and Z. V. Wang,
*IEEE Transactions on Information Theory* 59(7), 4095-4105, 2013.
[DOI](https://doi.org/10.1109/TIT.2013.2253511).

[8] Y. Geng, A. Gohari, C. Nair and Y. Yu, "On Marton's inner bound and
its optimality for classes of product broadcast channels," *IEEE
Transactions on Information Theory* 60(1), 22-41, 2014.
[DOI](https://doi.org/10.1109/TIT.2013.2285925).

[9] C. Nair, "Upper concave envelopes and auxiliary random variables,"
*International Journal of Advances in Engineering Sciences and Applied
Mathematics* 5, 12-20, 2013. [DOI](https://doi.org/10.1007/s12572-013-0081-7).

[10] C. Nair and A. El Gamal, "An outer bound to the capacity region of
the broadcast channel," *IEEE Transactions on Information Theory* 53(1),
350-355, 2007. [DOI](https://doi.org/10.1109/TIT.2006.887492).

[11] A. Gohari and C. Nair, "Outer bounds for multiuser settings: The
auxiliary receiver approach," *IEEE Transactions on Information Theory*
68(2), 701-736, 2022. [DOI](https://doi.org/10.1109/TIT.2021.3128136).

[12] R. Tang, S. Xie and Y. Wu, "On the achievable rate region of the
K-receiver broadcast channels via exhaustive message splitting,"
*Entropy* 23(11), article 1408, 2021. [DOI](https://doi.org/10.3390/e23111408).

[13] A. Padakandla and S. S. Pradhan, "Achievable rate region for three
user discrete broadcast channel based on coset codes," *IEEE ISIT*,
1277-1281, 2013. [DOI](https://doi.org/10.1109/ISIT.2013.6620432).
Journal version: *IEEE Transactions on Information Theory* 64(4),
2267-2297, 2018. [DOI](https://doi.org/10.1109/TIT.2018.2798669).

[14] M. Huang, Y. Liu and Y. Liu, "Sub-optimality of Marton's inner bound
for the two-receiver broadcast channel," preprint,
[arXiv:2608.19869v1](https://arxiv.org/abs/2608.19869v1), 2026.

[15] For the different fixed-error coding problem: Y. Polyanskiy,
H. V. Poor and S. Verdu, "Channel coding rate in the finite blocklength
regime," *IEEE Transactions on Information Theory* 56(5), 2307-2359,
2010. [DOI](https://doi.org/10.1109/TIT.2010.2043769).
M. Hayashi, "Information spectrum approach to second-order coding rate
in channel coding," *IEEE Transactions on Information Theory* 55(11),
4947-4966, 2009. [DOI](https://doi.org/10.1109/TIT.2009.2030478).

[16] J. L. Carter and M. N. Wegman, "Universal classes of hash functions,"
*Journal of Computer and System Sciences* 18(2), 143-154, 1979.
[DOI](https://doi.org/10.1016/0022-0000(79)90044-8).

[17] B. E. Hajek and M. B. Pursley, "Evaluation of an achievable rate
region for the broadcast channel," *IEEE Transactions on Information
Theory* 25(1), 36-46, 1979. [DOI](https://doi.org/10.1109/TIT.1979.1055989).

[18] A. Gohari, Y. Liu and C. Nair, "A conjecture regarding the
optimizers of Marton's inner bound for the two-receiver broadcast channel,"
*IEEE ISIT*, 1-6, 2025. [DOI](https://doi.org/10.1109/ISIT63088.2025.11195215).

[19] Y. Liu and M. Huang, "Counterexamples to the Markovity conjecture
for the two-receiver broadcast channel," preprint,
[arXiv:2608.13170v1](https://arxiv.org/abs/2608.13170v1), 2026.

[20] J. Kari, "A small aperiodic set of Wang tiles," *Discrete
Mathematics* 160(1-3), 259-264, 1996.
[DOI](https://doi.org/10.1016/0012-365X%2895%2900120-L).
K. Culik II, "An aperiodic set of 13 Wang tiles," *Discrete Mathematics*
160(1-3), 245-251, 1996.
[DOI](https://doi.org/10.1016/S0012-365X%2896%2900118-5).
