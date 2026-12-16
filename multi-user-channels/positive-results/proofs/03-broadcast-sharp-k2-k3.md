# How much private broadcast capacity can a fixed Marton construction recover?

**What can we achieve?** With two receivers, one-letter Marton coding retains
at least **three quarters of operational sum capacity**. More precisely, it can retain
$`1-\theta(1-\theta)`$ of **both** rates of any achievable pair with shares
$`\theta=R_1/(R_1+R_2)`$ and $`1-\theta`$. These are **rate shares**, not
weights in a linear objective. With three receivers, the guaranteed sum
fraction depends on who decodes each layer.

| Receivers | Layers permitted in one use | Sharp worst-case fraction of sum capacity | Proof of the guarantee |
|---|---|---:|---|
| 2 | Private satellites only | $1/2$ | Analytic; unicast suffices |
| 2 | Both private satellites and a common cloud | $3/4$ | Analytic |
| 3 | Private satellites only | $1/3$ | Analytic; unicast suffices |
| 3 | Private satellites and one cloud decoded by **all three** | $1/2$ | Analytic |
| 3 | All seven nonempty decoding sets, including the three pairs | $`11/18=61.11\ldots\%`$ | Analytic reduction and exact rational computer-assisted proof |

**What is impossible within these constructions?** No larger channel-independent
fraction works in any row, even allowing binning and stochastic encoders.
The sum fractions in the table are infima, not ratios attained by the
listed optima on finite positive-capacity channels. A smaller nested
construction can attain its own worst ratio (Section 6.4). Even choosing
the best of any prescribed finite list of superletter lengths cannot
raise these worst-case fractions. This does
**not** bound the performance of arbitrary codes, rule out better algorithms,
or make a channel stay bad at all lengths. The numbers are **achievable rate
guarantees**, not errors of numerical estimators or exact capacity formulas.
The matching examples use growing alphabets. In particular the two-user
guarantee improves uniformly at each fixed input size (Section 7).

**What can we compute?** On rational tables the two-user Marton sum and a
three-user nested superposition sum are computable achievable values. They
give one-sided factors $4/3$ and $18/11$, respectively (Section 6.4).
Computing the latter does not require optimizing arbitrary correlated
seven-layer laws. Neither factor is a polynomial-time claim.

## 1. Scope, notation and prior work

Use finite discrete memoryless broadcast channels, one encoder, independent
uniform private messages, separate decoders, vanishing average error, no
feedback, assistance or input constraint. Logs are base two except $`\ln`$.
Regions include closure, convexification and downward closure. A common or
pair layer may carry independent portions of its members' private messages;
no external common rate is required. Only the receiver marginals matter:
recoupling the noises independently given the input preserves each decoder's
error, and their sum bounds the probability of any error.

Write $`C=C_\Sigma`$ for operational sum capacity and $`C_\theta`$ for the
largest sum on the ray $`(\theta s,(1-\theta)s)`$. Omit zero denominators.
The two-user Marton sum on $k$ uses, in **bits per block**, is

```math
M_k=\sup\{\min(I(T;Y^k),I(T;Z^k))+I(U;Y^k\mid T)
         +I(V;Z^k\mid T)-I(U;V\mid T)\},
 \quad (T,U,V)-X^k-(Y^k,Z^k).
```

The supremum is over finite auxiliaries and arbitrary input kernels. A
negative net private sum cannot improve on the cloud alone. Otherwise the
binning cost can be divided between the two private packing budgets.
For the full private region [2-4], impose the displayed sum cap for each
law and the two caps $`I(T,U;Y^k)`$ and $`I(T,V;Z^k)`$ on its respective
coordinates, then take the closed convex hull of the union. Let
$`M_{k,\theta}`$ be the largest **block** sum in this region on the same ray.
For each integer $`b\ge1`$ and each $`0\le\theta\le1`$,

```math
\begin{aligned}
 \inf_W\max_{1\le k\le b}\frac{M_k}{kC}&=\frac34,\\
 \inf_W\max_{1\le k\le b}\frac{M_{k,\theta}}{kC_\theta}
 =\inf_W\max_{1\le k\le b}\frac{M_k}{kC_\theta}
 &=f(\theta):=1-\theta(1-\theta)=\frac34+(\theta-\tfrac12)^2 .
\end{aligned} \tag{1}
```

The same answers hold for any single fixed $k$, and on strictly positive
rational channels. In particular $`\sup C/M_1=4/3`$. The denominator for
a prescribed split is **not** generally $C$. On an axis the fraction is one:
send only to that receiver, and for equality with unrestricted numerator
make the other output input-independent. The three-user claims concern the
**unweighted sum**, not three prescribed positive rates or all directions.

**Prior work and new content.** Broadcast superposition, Marton coding and
message splitting [1-4,26], the directional broadcast converse [5,24], and
the coding and entropy tools in [6] are classical. One-letter evaluation,
gaps to outer bounds and special classes of exactness [7-11] do not determine
an operational ratio. In particular Huang, Liu and Liu [12] already proved
strict two-receiver suboptimality by a two-letter improvement. The distinction
between coding with and without superposition also predates these bounds [13].
For three receivers we use the **pre-elimination** inequalities of Tang,
Xie and Wu [14, preprint Sec. V-A5], specified below. Padakandla and
Pradhan [17] already showed a structured-code advantage over a natural
three-user extension of Marton coding. Their coset codes, other superposition
orders [15] and degraded message demands [16] are not the objects of these
upper bounds. The new conclusions are **quantitative**: the sharp curve,
its persistence at every fixed horizon, and the sharp sum fractions for
the specified decoding sets. Compare the different, additive objective in [18].

Superletter coding gives $`M_k/k\le C`$. Conversely the independent messages
of a reliable code are themselves block satellites with zero correlation
penalty, so Fano's inequality gives $`\sup_k M_k/k=C`$. Product trials imply
superadditivity and hence $`M_k/k\to C`$ for each fixed channel. This explains
the order of quantifiers in (1). Explicitly, for each horizon $b$ and
$`\epsilon>0`$ one channel suffices for **all** $`k\le b`$ to be within
$`\epsilon`$ of the infimum, with the channel allowed to depend on $b$,
$`\epsilon`$ and, for the ray law, $`\theta`$. This is not the fixed-error
finite-blocklength problem [27]: coding across many superletters is allowed.
The same product and message-satellite arguments give convergence to
$C$ for each of the three-receiver constructions on a fixed channel.

## 2. Two directions, one cloud

Take a reliable length $N$ code with rates $`R_1,R_2`$, sum $s$, and uniform
site $J$. At its averaged prior $`X=X_J`$ put $`y=I(X;Y)`$ and $`z=I(X;Z)`$.
The two directional converses give $A,B$ at this **same** prior with

```math
\begin{aligned}
 I(A;Y)&\ge R_1,& d_1&=I(A;Y)+I(X;Z\mid A)\ge s,\\
 I(B;Z)&\ge R_2,& d_2&=I(B;Z)+I(X;Y\mid B)\ge s.
\end{aligned} \tag{2}
```

Here and below reliable-code inequalities suppress vanishing normalized
Fano allowances. For the first direction start from
$`Ns\le I(M_1;Y^N)+I(X^N;Z^N\mid M_1)+o(N)`$, where $`M_i`$ in a code
denotes a message. Telescope the difference of the two output entropies [25]
conditional on $`M_1`$, switching coordinates one at a time, with conditioning
$`(M_1,Y^{t-1},Z_{t+1}^N)`$ at $t$. Subadditivity of $`H(Y^N)`$ and
memorylessness give (2) with this tuple and $J$ in $A$. The same tuple
dominates the individual decoding information. Reverse the roles for $B$.
One may take limits of posterior splits on the compact prior simplex, or
keep all errors until taking the rate limit.

With probability $t$ put $A$ in the cloud and use $X$ as the satellite
for $Z$; otherwise use $B$ and the satellite $X$ for $Y$. The unused
satellite is constant. Put the selector **inside** $T$. The two branches
of the sum minimum are

```math
t d_1+(1-t)y,\qquad t z+(1-t)d_2 .
```

Their losses from $s$ are at most $`(1-t)R_2`$ and $`tR_1`$. At $`t=R_2/s`$
this gives $`s-R_1R_2/s=s f(R_1/s)`$. Taking the minimum separately
before mixing would lose the guarantee. For the rate split, each individual
satellite plus all divisible common bits has cap

```math
\begin{aligned}
 &\min\{t I(A;Y)+(1-t)y,\ t I(A;Z)+(1-t)d_2\}\ge R_1,\\
 &\min\{t d_1+(1-t)I(B;Y),\ t z+(1-t)I(B;Z)\}\ge R_2.
\end{aligned}
```

The private rectangle plus a divisible common simplex has exactly these
individual caps and the sum cap: after using the private budgets, the
positive parts of the two remaining demands must fit the one common budget.
These successive-decoding caps suffice even though the full region can use
joint decoding. Thus the scaled **pair** is achievable, with conditionally
independent satellites and at most one active satellite per branch.
Independent copies give all the finite $k$ lower bounds in (1).

Two **orientations** do not mean two cloud **letters**: the cloud must
also carry the selected auxiliary. In either orientation alone, say with
only a satellite for $Z$, the sum is at most
$`I(T;Z)+I(X;Z\mid T)=z`$. External time sharing of such sums gives no
more than the better unicast. With a fixed bound $r$ on the number of
cloud letters, even binning cannot guarantee more than $1/2$ uniformly:
on the equal two-arm examples in Section 4, (11) at each posterior
allows at most $`h+\Delta_2`$ private bits while the root adds at most
$`\log r`$, against capacity at least $2h-E$. Unicast guarantees $1/2$.

### Two useful principles

**A common price.** A trial vector has coordinates $`I(T;Y_i)+D`$, with
the same achievable residual sum $D$ after the root in every coordinate.
Whenever a selector in the root can combine the trials, each convex
combination is dominated coordinatewise by a mixed trial: the selector's
own information is nonnegative. The best sum $M$ is therefore at least
the maximum of the minimum coordinate on the closed convex hull. Separating
that hull from $`(M,\infty)^K`$ gives **one** probability vector $`\lambda`$
such that every trial satisfies $`\sum_i\lambda_i I(T;Y_i)+D\le M`$.
This is a price for the decoding minimum, not a weighting of the original
private rates.

**Saturated cuts on a fixed finite channel.** Suppose along a sequence of
codes $`I(X_J;Y_i)-R_i\to0`$ for every $i$ in a set $A$. Then private,
independent single-letter satellites with time sharing can achieve their
limiting rates simultaneously. To see this, let $`S_{it}`$ name the distinct
transition row of receiver $i$ at input $`X_t`$. Concavity and Fano imply

```math
I(S_i^N;Y_i^N\mid M_i)=I(X^N;Y_i^N)-I(M_i;Y_i^N)=o(N).
```

The left side dominates $`\sum_t I(S_{it};Y_{it}\mid M_i,S_i^{t-1})`$:
the clean past can simulate the noisy past. For the fixed channel on
distinct rows, the minimum input information over priors of entropy at
least $`\epsilon>0`$ is strictly positive whenever this compact set is
nonempty. Splitting the conditional priors at that threshold and sending
$`\epsilon`$ to zero gives $`H(S_i^N\mid M_i)=o(N)`$.

Write $`\mathrm{TC}(U)=\sum_i H(U_i)-H(U)`$ for total correlation, and
similarly conditional on another variable. Message independence implies
$`\mathrm{TC}((S_i^N)_{i\in A})\le\sum_{i\in A} H(S_i^N\mid M_i)=o(N)`$
by adjoining the messages. Apply coordinate conditioning as in the
wringing method [19,20]. Starting with an empty transcript $F$, append
the tuple $`S_{A,t}`$ at any site with $`\mathrm{TC}(S_{A,t}\mid F)>\epsilon`$.
The chain rule decreases conditional word total correlation by at least
that amount: expand each word beginning with that coordinate and condition
the remaining words on the entire tuple. Thus $`H(F)=o(N)`$ at fixed
$`\epsilon`$, and every remaining site has conditional total correlation
at most $`\epsilon`$ (the appended ones have zero).

Giving $F$ to the decoders and using memorylessness gives
$`NR_i\le\sum_t I(S_{it};Y_{it}\mid F)+o(N)`$. At each $`(t,F)`$ replace
the tuple of row labels by the product of its marginals, keeping the
conditional input kernel and extending it legally on null tuples.
Pinsker's inequality and Jensen give mean total variation at most
$`\sqrt{\epsilon\ln 2/2}`$. Information changes by $`o_\epsilon(1)`$ in
mean by uniform continuity on these fixed finite alphabets. Time-share
the resulting independent trials and let $`\epsilon\downarrow0`$. In
particular, small **word** dependence was not assumed to imply small
single-site dependence.

For an interior two-user ray, equality in the lower bound at $`C_\theta`$
would force $`y=R_1,\ z=R_2`$. Indeed, if $`y>R_1`$, the first branch is
strict and decreasing $t$ slightly makes both branches strict; the
individual caps have slack above $`f(\theta)R_i`$. Reverse for $z$.
Saturation would give the whole pair, a contradiction. For sum equality
the square in (1) forces the balanced split and the same contradiction.
Products give strictness at every finite horizon. Without a cloud, unicast
gives $C/2$ and equality would again force both cuts to be saturated at
$C/2$. Section 4 gives the matching limit for this smaller construction.

## 3. Three receivers: why the guaranteed fraction changes

At the code prior put $`y_i=I(X;Y_i)`$, $`e_i=y_i-R_i\ge0`$ in the limit,
and $`s=\sum_i R_i`$. No symmetry is assumed.

### 3.1 Private satellites and the mandatory root

With no decoded cloud, unicast to a largest-rate user gives $s/3$.
Equality at $s=C$ forces all three rates and all three $`y_i`$ to be
$C/3$, contradicted by saturation. In the mandatory-root construction
the common rate is capped by $`\min_i I(T;Y_i)`$ even if a receiver has
zero requested rate. For correlated satellites, nonnegative redundancies
$`b_i`$ cover $`\sum_{i\in S}b_i\ge\mathrm{TC}(U_S\mid T)`$ for every
subset; the private rate plus $`b_i`$ must fit $`I(U_i;Y_i\mid T)`$.
Consequently the sum is **at most**

```math
\min_i I(T;Y_i)+\sum_i I(U_i;Y_i\mid T)-\mathrm{TC}(U_{[3]}\mid T).
 \tag{3}
```

No feasibility of this formal sum is presumed when a subset constraint
fails. A constant root gives the private-only version.

Put $L=s/2$. If some $`y_i\ge L`$, unicast suffices. Otherwise put
$`b'_i=L-y_i>0`$. For each $j$, group the other two decoders and apply
(2) to obtain a cloud $`A_j`$ and satellite $X$ for $j$, with
$`I(A_j;Y_{-j})+I(X;Y_j\mid A_j)\ge s`$. At receiver $j$ the branch is
$`y_j`$. At $`i\ne j`$, writing $k$ for the third receiver, it is at least
$`s-y_k=L+b'_k`$, since
$`I(A_j;Y_k\mid Y_i)\le I(X;Y_k\mid Y_i)\le y_k`$ under independent
recoupling. Mix the three trials in the cloud with weights proportional
to $`1/b'_j`$. In row $i$ the unnormalized deficit is one and the surplus
is at least $`b'_j/b'_k+b'_k/b'_j\ge2`$. This proves the guarantee without
binning. Work at limiting cuts, or first subtract the largest Fano error
from $s$.

For clarity, equality is also excluded here. At $s=C$, equality would
require all $`y_i\le L`$ and at least one equality. Use a common price for
the root trials. If $`y_j=L`$ the grouped trial forces
$`\lambda_i b'_k+\lambda_k b'_i=0`$, now allowing zero deficits. Unless
all $`y_i=L`$, these equations force a price supported on a single receiver
$a$ (the unique zero deficit if there is one, the unique positive deficit
if there are two). If all $`y_i=L`$, every same-prior split $T$ satisfies
$`\sum_i\lambda_i I(T;Y_i)\le I(T;Y_j)`$ for every $j$, by using $X$ as
satellite for $j$. Hence equality holds for any $a$ in the price support.
In either case, for every $`j\ne a`$, the direction from $a$ to $j$ in (2)
gives $`R_a+R_j\le L`$: the root information at $a$ equals its priced
information. This forces both other rates to be $L$ and to saturate their
cuts, contradicting Section 2. These arguments apply both to independent
satellites and to the larger binned construction.

### 3.2 What the seven-layer formula permits

Let $M$ denote its one-letter sum. There is one variable $`U_S`$ and a
nonnegative split rate $`r_S`$ for each nonempty $`S\subseteq\{1,2,3\}`$.
The root is $`T=U_{123}`$; $`L_{12},L_{13},L_{23}`$ denote the pair variables;
write $`U_i`$ for singletons. Set $`g_S=H(U_S\mid U_{\mathrm{anc}(S)})`$
where ancestors are strict supersets. The selected variables may have
arbitrary joint law. For each subcollection $E$ of a nonroot level the
redundancies satisfy

```math
b_S\ge0,\quad b_{123}=0,\qquad
 \sum_{S\in E}b_S\ge\sum_{S\in E}g_S-H(U_E\mid U_{\rm higher}).
```

For receiver $i$, let $`\mathcal A_i=\{S:i\in S\}`$. For every nonempty
downward-closed error set $D$ within $`\mathcal A_i`$, impose

```math
\sum_{S\in D}(r_S+b_S)\le
 \sum_{S\in D}g_S-H(U_D\mid Y_i,U_{\mathcal A_i\setminus D}).
 \tag{4}
```

Here $`U_{\rm higher}`$ includes **all** levels above the level of $E$, not
only the parents of its members. At receiver 1 the five error sets are
$`\{1\}`$, $`\{1,12\}`$, $`\{1,13\}`$, $`\{1,12,13\}`$ and $`\mathcal A_1`$,
where digits denote layer labels. These are covering and joint packing
**in this inner bound**, not restrictions on arbitrary codes. For upper
bounds we even allow the weak inequalities on the boundary. Constant
layers are allowed. The lower proof needs only superposition with at
most one active pair and one active satellite in each branch. Given a
root selector, use constant
layers on inactive branches. Conditional packing informations average;
the minimum over a layer's members is taken **after** averaging. Successive
decoding of each active chain suffices. Hence the common-price principle
applies to root informations plus the attainable residual sum.

### 3.3 A partially disclosed observation

Fix the first receiver $i$ and call the others $j,k$. Simulate an
independent copy of the $i$-th output word given $X^N$. Retain its sites
in a Bernoulli $`\rho`$ mask $B$ and put

```math
G=(M_i,B,Y_{i,B}),\quad T=(G,J),\qquad
 u(\rho)=N^{-1}I(X^N;Y_{i,B}\mid M_i,B),\quad
 h_l=N^{-1}I(M_l;G)\quad(l=j,k).
```

The actual site uses a **fresh** output at $i$; receivers $j,k$ have
independent noises given the input. Independence of the messages gives
$`h_j+h_k\le u`$ and $`H(M_j,M_k\mid G)/N\ge s-R_i-u`$. Conditional
single-user converses give $`a=I(X;Y_j\mid T)\ge R_j-h_j`$,
$`b=I(X;Y_k\mid T)\ge R_k-h_k`$; the root informations are $`y_j-a,y_k-b`$.
Moreover

```math
H(M_j,M_k\mid G)\le I(M_j;Y_j^N\mid G)
                 +I(X^N;Y_k^N\mid M_j,G)+o(N).
```

Apply the conditional telescope of (2) in both directions. Above this
same root both directional sums are at least $`c=s-R_i-u`$; no conditional
independence of the remaining messages is required. For any $`0\le v\le1`$
the pair can send at least

```math
V(v;a,b,c)=v^2 a+(1-v)^2 b+2v(1-v)c. \tag{5}
```

If $`c\le\max(a,b)`$ use the stronger unicast. Otherwise equalizing the
two mixed directional lower bounds inside the pair cloud gives
$`c-(c-a)(c-b)/(2c-a-b)=\max_v V(v;a,b,c)`$. These are averages over
the root, not separately optimized pointwise minima.

Differentiating the multilinear expectation over masks gives

```math
u'(\rho)=\frac1N\sum_t I(X^N;Y_{it}\mid M_i,B_{-t},Y_{i,B_{-t}}),
 \qquad B_{-t}=B\setminus\{t\}.
```

Each gain is the difference between including and excluding a site.
More observations reduce its first entropy and do not change the
conditional noise entropy. Thus $u$ is concave, $`u(0)=0`$ and
$`u(1)\le e_i`$ by Fano. In the derivative replace the omitted site by a
fresh observation. Also conditioning on the possibly retained simulated
copy can only reduce its residual information, so $`I(T;Y_i')\ge y_i-u'`$.
The derivative is charged at the root, whereas the residual pair pays $u$.

Fix the common price $`\lambda`$ and any $`0\le L_l\le\lambda_l`$. Put

```math
\begin{aligned}
 c_j&=v^2,\quad c_k=(1-v)^2,\quad \beta=2v(1-v),\quad
 t_l=\min(c_l,L_l)\quad(l=j,k),\\
 \gamma&=\beta+\max(c_j-t_j,c_k-t_k),\\
 B_i&=L_i R_i+c_j R_j+c_k R_k+\beta(s-R_i)+t_j e_j+t_k e_k .
\end{aligned}
```

For example $`L_j(y_j-a)+c_j a\ge c_j R_j+t_j e_j-(c_j-t_j)h_j`$
by $`R_j-h_j\le a\le y_j`$. Thus the priced sum is at least
$`B_i+L_i e_i-L_i u'-\gamma u`$. Averaging $`L_i u'+\gamma u`$ with
density proportional to $`\exp(\gamma\rho/L_i)`$ on $[0,1]$ leaves
$`\gamma u(1)/(1-\exp(-\gamma/L_i))`$ by integration by parts. In particular

```math
M\ge B_i-d(L_i,\gamma)e_i,\qquad
 d(L,\gamma)=\frac{\gamma}{1-\exp(-\gamma/L)}-L .
 \tag{6}
```

Use $`d(0,\gamma)=\gamma,\ d(L,0)=0`$; at zero price the $`\rho=0`$
trial suffices. The erasures here are only used to *construct an
auxiliary*, not to modify the channel. All Fano errors are uniform in
the masks. Take limits of the finitely many cuts, rates, prices and
full-disclosure conditional informations before the closed tests below.

### 3.4 Exhausting prices, including their boundaries

First take $`v=1/2,\ L=\lambda`$. If $`\max_i\lambda_i<3/4`$, set
$`q_i=(3/4-\lambda_i)^{-1}`$. In (6) the rate part is
$`3s/4-(3/4-\lambda_i)R_i`$. Average the three inequalities with weights
proportional to $`q_i`$. The result is at least
$`3s/4-s/\sum_i q_i\ge11s/18`$ since $`\sum_i q_i\ge36/5`$, provided

```math
d(\lambda_i,\gamma_i)q_i\le
 \min(\lambda_i,1/4)\sum_{j\ne i}q_j\qquad(i=1,2,3).
 \tag{7}
```

This exactly cancels or overpays every nonnegative surplus $`e_i`$.
The test includes a neighborhood of the equal price. For closed price
triangles, let $L,H$ be coordinatewise vertex minima and maxima.
The function $d$ increases with $`\gamma`$ and decreases with $L$:
its $L$-derivative is $`[x/(2\sinh(x/2))]^2-1`$ for $`x=\gamma/L`$.
For positive arguments replace $`\exp(x)`$ by its degree-10 lower Taylor
sum $E$ in $`\gamma E/(E-1)-L`$, then round **up** to $10^{-5}$, obtaining
$`\bar d`$. Retain the exact boundary values. To test (7) use $`L`$ in
$`\bar d,\gamma_i`$ and on the right, and $`1/(3/4-H_i)`$ on the left.
Skip this test if any $`H_i\ge3/4`$.

On every other triangle normalize $M=1$ and maximize $s$ over the
following **relaxation**. The twelve nonnegative variables are the three
$`R_i`$, three $`e_i`$, and **one pair** $`a_i,b_i`$ per first receiver,
shared across all $v$ at $`\rho=1`$. Require $`y_i=R_i+e_i\le1`$ by unicast,
$`R_j-e_i\le a_i\le y_j`$, $`R_k-e_i\le b_i\le y_k`$. For each first
receiver take $j<k$ among the others, and $`v=0,1/8,\ldots,1`$.
Every following expression is at most one:

```math
\begin{aligned}
 &L_i y_i+L_j(s-y_k)+L_k(s-y_j),\\
 &L_l y_l+(1-L_l)(R_i+R_l)-(1-L_i-L_l)y_i\qquad(l=j,k),\\
 &V(v;y_j,y_k,R_j+R_k),\\
 &L_i R_i+L_j(y_j-a_i)+L_k(y_k-b_i)+V(v;a_i,b_i,s-y_i),\\
 &B_i-\bar d(L_i,\gamma)e_i .
\end{aligned} \tag{8}
```

The first is the grouped trial of Section 3.1. For the second take the
direction from $i$ to $`l`$ in (2): keep $`L_i I(A;Y_i)+L_l y_l+ (1-L_l)I(X;Y_l\mid A)`$and use$`I(A;Y_i)\le y_i`$. The third takes
only the residual pair. It also implies $`B_i-L_i R_i\le1`$ since
$`t_j\le c_j,\ t_k\le c_k`$ and $`e_j,e_k\ge0`$.
The fourth uses $`u'(1)\le u(1)\le e_i`$; the
last is (6). Lower price endpoints discard only nonnegative root credits.
In particular the prices and full-disclosure cuts must be common across
trials; separate optimizations would not certify the reduction.

Sort prices by symmetry and start with the triangle with vertices
$`(1,0,0),(1/2,1/2,0),(1/3,1/3,1/3)`$. Test (7), then (8). If neither
proves the claim, bisect all edges, covering the parent by four closed
triangles. The exact replay finishes with **10 analytic leaves and 903
rational LP leaves**. The largest LP upper bound is

```math
\frac{1021666149004}{624359202573}<\frac{18}{11}.
```

For each LP $`Ax\le b,\ x\ge0`$ maximizing $c^Tx$, the replay checks the
original rows at a primal point and nonnegative multipliers $z$ with
$`A^Tz\ge c,\ b^Tz=c^Tx`$. The projected double areas sum to $1/6$;
coverage follows from the subdivision itself, not just from that sum.
This is an exact computer-assisted proof, not sampling channels or prices.

**Why the infimum is strict on a fixed table.** In fact the same certificate
gives a little more, with the surpluses at the limiting code prior:

```math
M\ \ge\ \frac{11}{18}s+2^{-18}\sum_i e_i . \tag{8a}
```

On the ten analytic leaves subtract the upper left side of (7) from
the lower right side and divide by $`\sum_j(3/4-H_j)^{-1}`$, an upper
bound on the weight normalizer. The least of these thirty lower bounds
is $8242/6409375>2^{-18}$. On the LP leaves let $u$ be the displayed
maximum. Since $`\sum_i e_i\le3M`$ by unicast and
$`1-(11/18)u>3\cdot2^{-18}`$, (8a) follows there too. At $`s=C>0`$
equality in the $11/18$ guarantee would force all three cuts to be
saturated. Section 2 would then give $M=C$, a contradiction. The surplus
term is not a uniform improvement of the fraction: it can be $`o(C)`$.

## 4. A common sharpness construction

The encoder chooses an edge or a legal triple of vertices. Each receiver
sees a fresh hash of its own endpoint. Reusing the same tuple long enough
recovers nearly all its entropy. In contrast, even arbitrary one-letter
auxiliaries can be reduced, at small information cost, to arrays whose
pair projections are locally sparse.

### 4.1 Finite graph and operational rates

Let $m$ be a power of two at least $64$, $h=m^2$, $`\kappa=2m`$,
$`\ell=\log(4\kappa)`$, and choose

```math
T_0=2^{h(3h+1)},\qquad L=2^h T_0 h^2,\qquad s_0=2L^3 .
```

Use $q=2$ or $3$ informative parts. For a pair choose integers $`i_1,i_2\ge1`$,
$`B=\max i_j`$, $N=Bm^4$, $`r_j=i_j/B`$, $`d_j=Nhr_j`$. For three equal
arms take $N=m^4$, $`r_j=1`$, $`d_j=Nh`$. Put $D=Nh$, $`e_q=\binom q2`$.
Thus each part has $`2^{d_j}`$ vertices and $`\max_j d_j=D`$.

On each pair choose a bipartite graph with exactly
$`2^{d_i+d_j-D/m-1}`$ edges and at most $`\kappa u`$ edges on any $`u\le s_0`$
vertices. Indeed include edges independently with probability $2^{-D/m}$.
By Chebyshev the chance of fewer than half the mean $`\mu`$ is at most
$`4/\mu\le1/4`$. Marking $`\kappa u`$ distinct edges on a bad set gives
failure probability at most

```math
\sum_{u=1}^{s_0}\left(2^{D+1}u^{2\kappa}2^{-\kappa D/m}\right)^u
 \le\sum_{u\ge1}2^{-4u}=1/15,
```

since $`\log s_0\le10h^2`$ and $`1+2\kappa\log s_0-D\le-4`$. Trim excess
edges. For triples independently permute each pair graph's two labels.
The expected number of legal triples is the product of pair densities
times the number of triples. Some relabeling suffices; **densities alone**
would not ensure this without the relabeling. Trim to exactly
$`2^{\sum_j d_j-e_q(D/m+1)}`$ legal tuples. Lexicographically first
qualifying choices specify a finite family, not an efficient constructor.

On retention, arm $j$ reports a fresh uniform seed $`(a,b)`$ and the
$h$-bit value $`\pi_h(a x_j)+b`$ over $`\mathbb F_{2^{d_j}}`$ in a
polynomial basis; $b$ is an independent uniform binary $h$-vector and
$`\pi_h`$ takes the first $h$ coordinates. One may use the first monic
irreducible polynomial of that degree. For distinct vertices multiplication
by the difference permutes the field, so collision probability is $2^{-h}$
[21]. Independently replace the value, not the seed, by a uniform bin
with probability $h^{-2}$. Retain visibly with probability $`p r_j`$,
otherwise output an erasure. Use independent noises and omit impossible
erasures. For rational $`0<p\le1`$ the resulting tables are strictly
positive and rational. The seed is never writable input.

Take $N/p$ integral and repeat a uniform legal tuple that many times.
First ignore replacements. Given $k$ retentions on arm $j$, the expected
candidate count given the true vertex is at most $`1+2^{d_j-hk}`$.
Jensen and the variance bound for $k$ of mean $`Nr_j`$ give conditional
entropy at most
$`1+h\sqrt{Nr_j}`$. Revealing substitution flags and the overwritten clean bins costs
at most $`Nr_j[h_2(h^{-2})+1/h]\le2Nr_j`$, where $`h_2`$ is binary entropy.
Since $`Nr_j\ge m^4`$, the total loss is at most $`1+3Nr_j`$. Use the
endpoints as block satellites with redundancies
$`I(X_j;X_{<j})`$ per block. The chain rule covers every subset, and
$`H(X_j\mid X_{<j})\ge d_j-e_q(D/m+1)`$ by the tuple count. Thus the
net rates are positive for sufficiently large $m$ at fixed proportions,
and the dependence is paid only once. A negative individual net can
always be omitted: sample the omitted endpoints conditionally on the
rest; their removal only reduces the remaining chain charges.
Equivalently the second moment
of the count of jointly typical bin choices has overlap exponent
$`\mathrm{TC}(X_S)-\sum_{j\in S} b_j`$ for indices shared on $S$; take
strict slack and then closure. Thus, with $`R=\sum_j r_j`$,

```math
H=hR,\qquad E=e_q(h/m+1/N)+3R+q/N,\qquad
 C\ge p(H-E),\qquad C_j\le p h r_j . \tag{9}
```

The upper cuts count retained value bits, never seed bits. The scaling
in the lower bound comes from this repetition construction, **not**
from a capacity-scaling assumption for general channels.

### 4.2 A uniform bound over all private auxiliaries

Write $`Y_j^0`$ for the clean, always retained seeded output. For any law
on an endpoint define $`J_h(P)=\mathbb E\min(h,-\log P(X_j))`$.
Then, writing $`a_j=I(X;Y_j^0)`$ for the legal tuple input $X$,

```math
J_h(P)-1\le a_j\le J_h(P)+1. \tag{10}
```

The expected bin mass seen at vertex $x$ is at most $`P(x)+2^{-h}`$;
apply Jensen to minus log. For the upper bound reveal each vertex of
mass at least $2^{-h}$ or one light flag of mass $w$. The flag adds
at most $`w\log(1/w)<1`$ beyond $`J_h`$. A coarsening cannot increase
$`J_h`$. Thus if endpoint $i$ determines endpoint $j$, $`a_i\ge a_j-2`$
**at every posterior on this support**. Pairwise collisions suffice;
mutual independence of all bins is not assumed.

For every joint auxiliary law and stochastic encoder we claim

```math
F_q=\sum_j I(U_j;Y_j^0)-\mathrm{TC}(U)
 \le h+\Delta_q,\qquad \Delta_q=e_q\ell+2(q-1)+3q . \tag{11}
```

First suppose each pair projection uses at most $`s_0`$ vertices. Peel
vertices of degree at most $`2\kappa`$, orienting the remaining edges
out of each removed vertex. The pair's tail side and outgoing slot
form a tag of at most $`4\kappa`$ values. With all pair tags $G$ fixed,
every pair of endpoint partitions is comparable by refinement, hence
there is a finest-to-coarsest order. Disclosing $G$ costs at most
$`H(G)\le e_q\ell`$ in $`F_q`$, since
$`\sum_j I(U_j;G)-\mathrm{TC}(U)=I(U;G)-\mathrm{TC}(U\mid G)`$.
Inside a tag let $j$ be finest. From
$`\mathrm{TC}(U)=\mathrm{TC}(U_{-j}\mid U_j)+\sum_{l\ne j}I(U_l;U_j)`$
and the chain rule,

```math
F_q\le I(U_j;Y_j^0)+\mathbb E_{U_j}F_{q-1\mid U_j}
      \le a_j+2(q-1).
```

The induction starts at data processing; use (10) at each posterior
to replace the next finest input information by that of $j$ plus two.

For arbitrary supports, if $`\mathrm{TC}(U)>qh`$ there is nothing to
prove. Otherwise draw under a reference law independent lists, each of
$L$ iid samples from the corresponding marginal $`P_{U_j}`$. For every
index tuple independently sample a legal input from the given encoder,
extending it on null tuples. Denote the lists and array by $`B_0`$.
Choose independent uniform indices $`I_j`$ and change measure by
$`w=P_U/\prod_j P_{U_j}`$ evaluated at the selected entries. The selected
entries and input have exactly the desired law. The divergence from
the reference equals $`\mathrm{TC}(U)`$, so by the chain rule
$`\mathrm{TC}(I\mid B_0)\le\mathrm{TC}(U)`$. Also

```math
I(U_j;Y_j^0)\le I(I_j;Y_j^0\mid B_0)+I(B_0;Y_j^0).
```

For a fixed seed and bin of original probability $z$, the joint
book/bin mass relative to the reference book law is the array mean
of $`w\,\mathbf1_{\rm bin}`$, of expectation $z$. Truncate at $`w\le T_0`$.
Over bins the removed mean is at most $`(\mathrm{TC}(U)+1)/\log T_0`$
because the negative part of the tilted mean log density is below one
bit. Disjoint-index entries are independent, at most $q/L$ of ordered
pairs overlap in any coordinate, and each overlapping truncated product
has mean at most $`T_0z`$. Hence variance is at most $`qT_0z/L`$.
Cauchy-Schwarz over the bins, restoring the removed mean and mass,
gives total variation from the reference book times the original
seeded observation at most

```math
\delta\le\frac{\mathrm{TC}(U)+1}{\log T_0}
              +\frac12\sqrt{2^h q T_0/L}\le 2/h . \tag{12}
```

The seed is independent of the book. Conditional entropy of the
**value** changes by at most $`\delta h+h_2(\delta)`$, by splitting two
laws into their common and residual parts and revealing the binary flag
(compare [22]). Thus $`I(B_0;Y_j^0)\le3`$ regardless of seed or auxiliary
sizes. Each book uses at most $2L^q$ vertices per pair. Apply the
small-support bound to its **indices** and add $3q$. This proves (11).
In particular, for two equal informative arms with $p=1$, private-only
coding has ratio at most $`(h+\Delta_2)/(2h-E)\to1/2`$ even with binning.

## 5. Sharpness on every two-user ray and finite horizon

First let $`p=1`$ in (9), retain the unequal $`r_j`$, and call this channel
$W$. For an upper bound remove smoothing. Price the root minimum at
$`\lambda=r_1/R`$ on the first arm and $`1-\lambda`$ on the second. Write
$`d_{\ast}=r_1r_2/R`$. At each cloud posterior let $`u_j=I(U_j;Y_j^0)`$ and
$`a_j=I(X;Y_j^0)`$. Expanding the root gives at most
$`h[\lambda r_1+(1-\lambda)r_2]`$ plus the mean of

```math
\begin{aligned}
 &r_1u_1+r_2u_2-I(U_1;U_2)-\lambda r_1a_1-(1-\lambda)r_2a_2\\
 &\qquad\le d_*(u_1+u_2)-I(U_1;U_2)
 \le d_* F_2\le d_*(h+\Delta_2).
\end{aligned}
```

Here $`a_j\ge u_j`$ and $`(1-\lambda)r_1=\lambda r_2=d_{\ast}\le1`$.
In particular the binning penalty was **not** thinned. This yields

```math
M_1(W)\le U=H-hd_*+d_*\Delta_2 . \tag{13}
```

Now visibly thin $W$ by $p$, identifying repeated erasure labels where
appropriate. Write $`c=p(1-p)^{k-1}`$. For every $k$,

```math
\frac{M_k(W_p)}{k}\le c M_1(W)+(p-c)\,[C_1(W)+C_2(W)] .
 \tag{14}
```

Indeed combine the cloud with its own satellite in each of the two
branches. Condition the two positive information terms on their
respective independent thinning patterns. Each specified singleton
has probability $c$; patterns of size at least two have mean total size
$`k(p-c)`$ and cost at most their size times the individual capacity,
also for conditional informations. For the singletons put a uniform
site $J$ in the unary cloud $`(T,J)`$, use $`X_J`$ as input and keep the
two block satellites. Its two branches dominate the corresponding site
averages. Its penalty is the original $`I(U;V\mid T)`$, and $`kc\le1`$.
Take the smaller branch. This proves (14) without a product input or
an additivity assumption.

For rational $`\theta=i_1/(i_1+i_2)`$ let $`r_{\min}=\min r_j>0`$.
By the other user's cut, (9) gives each rate at least
$`p(hr_j-E)`$ on one and the same pair. Trimming to the ray gives
$`C_\theta(W_p)\ge pH(1-E/(h r_{\min}))`$. Take $`p=1/(bm)`$ so
$N/p$ is integral and $`1-c/p\le(k-1)p<1/m`$ for all $`k\le b`$.
From (13)-(14),

```math
\frac{M_k(W_p)}{kC_\theta(W_p)}
 \le\frac{f(\theta)+\theta(1-\theta)(\Delta_2/h+1/m)}
          {1-E/(h r_{\min})}
 \longrightarrow f(\theta). \tag{15}
```

For an irrational interior ray trim a pair on a rational ray $`\theta'`$
by the sum factor $`\min(\theta'/\theta,(1-\theta')/(1-\theta))`$ and
take a diagonal limit. The balanced case gives the sum result since
$`C\ge C_{1/2}`$. This proves (1). One can instead take $`p=1/H`$, for
which $N/p$ is integral, $`C\to1`$ and the same estimate holds for every
$`k\le m`$. Thus the obstruction does not need vanishing capacity.

**Finite check.** With $m=65536$, equal arms and $p=1$,
$`\log|\mathcal X|=2^{97}-2^{80}-1`$ and each affine output has log size
$2^{96}+2^{33}$. Equations (9) and (13) imply

```math
C\ge\frac{158455115992028596115655884797}{18446744073709551616},
 \qquad M_1\le\tfrac32 h+27=6442450971,\qquad
 C/M_1>1.33332315428 .
```

The displayed conservative upper pays all of $`\Delta_2=19+2+6=27`$.
The two-bit refinement allowance in (10) must not be deleted merely
because the affine hashes are pairwise independent. Instead (13) prices
the **whole** private bound by $`d_{\ast}=1/2`$, giving the stronger
$`M_1\le12884901915/2`$ and $`C/M_1>1.33332315708`$ on this same example.
This receipt is for **sum** capacity, not an untrimmed balanced-ray
receipt. After thinning as above
the finite sum ratio is below $0.75002$ throughout the prefix. At the
same $`m`$, (15) is within $`1/1000`$ of $`f(\theta)`$ whenever
$`r_{\min}\ge1/8`$. No exponentially large graph has to be stored.

**Prescribing capacity instead.** For every real $`c_0>0`$ the supremum
of $`C-\max_{k\le b} M_k/k`$ at $`C=c_0`$ is $`c_0/4`$. For the balanced
family take $`p_+=N/\lfloor N(H-E)/c_0\rfloor`$ for sufficiently large
$`m`$. Then (9) gives $`C(W_{p_+})\ge c_0`$ and $`p_+H\to c_0`$.
Capacity is continuous in the thinning probability: for $p<q$, couple
nested masks and disclose the extra retained sites. For any length $n$
code the change of each message information is at most
$`n(q-p)C_j(W)`$ by conditional memorylessness; the added mask labels
alone are independent of the messages given the old mask and readings.
Use the messages as independent block satellites on the thinner channel
and Fano on the thicker one. Thus some $`p\le p_+`$ has capacity exactly
$`c_0$`. Equations (13)-(14) bound the prefix by `$(3/4+o(1))c_0`$.
The opposite inequality follows from Section 2. This exact real
calibration does **not** promise rational entries for arbitrary $`c_0`$.

### Rate shares, coordinate losses and support weights

On a private point $`(x,y)`$ the construction of Section 2 actually permits
the loss $`D=xy/(x+y)`$ to be divided **arbitrarily** between the two
coordinates: the two individual caps are unchanged and the sum cap loses
at most $D$. Put $D=0$ at the origin. It follows that the simultaneous
contractions $`(x,y)\mapsto(\gamma_1x,\gamma_2y)`$ guaranteed on every
channel are precisely

```math
0\le\gamma_i\le1,\qquad
 \sqrt{1-\gamma_1}+\sqrt{1-\gamma_2}\ge1 .
```

Indeed for $`d_i=1-\gamma_i`$ one needs $`d_1x+d_2y\ge D`$. Multiplying by
$x+y$ gives the nonnegativity test
$`(\sqrt{d_1}x-\sqrt{d_2}y)^2+[(\sqrt{d_1}+\sqrt{d_2})^2-1]xy\ge0`$.
If the condition fails the left side is
negative for some positive rational ratio $x/y$, by minimization and
continuity, including when a $`d_i`$ vanishes. Use that ratio for $`r_1/r_2`$
in (9), (13)-(14): the same operational pair approaches $`(r_1,r_2)`$ in
units of $ph$, whereas every normalized Marton sum through the prescribed
horizon is at most $`r_1+r_2-d_{\ast}+o(1)`$ in those units.

For **support weights** $`w_1,w_2\ge0`$, not both zero, let $`h_{\mathcal R}(w)`$
mean $`\sup_{R\in\mathcal R} w\cdot R`$. The sharp fraction of operational
support is instead

```math
\inf_W\frac{h_{\mathcal M_1}(w)}{h_{\mathcal C}(w)}
 =1-\frac{\min(w_1,w_2)}{(\sqrt{w_1}+\sqrt{w_2})^2}. \tag{15a}
```

Charge all $D$ to a cheapest coordinate. For positive weights,
$`(x+y)(w_1x+w_2y)-xy(\sqrt{w_1}+\sqrt{w_2})^2 =(\sqrt{w_1}x-\sqrt{w_2}y)^2`$. For sharpness combine the preceding
sum cap with the individual caps $`r_j`$ and take rational proportions
$`r_1/r_2\to\sqrt{w_2/w_1}`$. A zero weight needs only unicast.
Thus weights $4:1$ give $8/9$, whereas a prescribed **rate split**
$4:1$ gives $21/25$. Neither is a numerical estimation error.

**Separate extension with an external common message.** For a feasible
triple $`(r_0,x,y)`$, the same private loss rule keeps $`r_0`$ intact.
Alternatively one can send $`(r_0+D,x-D,y-D)`$. In fact both conclusions
hold starting from the full UVW outer bound [24, Bound 3]. Write
$`c=\min\{I(W;Y),I(W;Z)\}`$ for its cloud credit. In (2) condition the
informations on $W$: the individual bounds now dominate $`r_0+x-c`$
and $`r_0+y-c`$, the two sums dominate $`r_0+x+y-c`$, and $`c\ge r_0`$.
Include $W$ in the mixed cloud and use $`t=y/(x+y)`$. The cloud credits
are at least $`c+t(r_0+x-c)`$ and $`c+(1-t)(r_0+y-c)`$, both at least
$`r_0+D`$. Adding the appropriate satellite gives individual totals at
least $`r_0+x,r_0+y`$ and the sum cap is at least $`r_0+x+y-D`$, exactly
as in Section 2. If $x=y=0$ use $W$ alone.

Thus for nonnegative weights $`(w_0,w_1,w_2)`$ with $`w_1+w_2>0`$ replace the numerator
$`\min(w_1,w_2)`$ in (15a) by
$`\max\{0,\min(w_1,w_2,w_1+w_2-w_0)\}`$: choose the better of the two
transfers and use downward closure. This is exact also against UVW.
For the reverse bound, when $`w_0\le\max(w_1,w_2)`$ credit common bits
to a more valuable private user. When $`\max(w_1,w_2)\le w_0\le w_1+w_2`$,
write the objective as

```math
(w_0-w_2)(r_0+x)+(w_0-w_1)(r_0+y)+(w_1+w_2-w_0)(r_0+x+y).
```

The three coefficients are nonnegative. The same two individual cuts
apply to the first two totals and the last is bounded by the private
Marton sum since common bits can be reassigned to one user. Use the same
hash proportions, with the zero-common operational corner as a lower
bound on either denominator. For $`w_0\ge w_1+w_2`$ the second transfer
already proves equality of supports. Exactness against capacity in that
cone is **prior work** [13, Thm. 3 and Remark 1; 28]; the quantitative
formula covers the other directions as well. Common-only is exact, and
zero denominators are excluded. This extension does not assert that the
worst case occurs on every prescribed nonzero common-rate slice.

**Three private weights are different again.** For the seven-layer
region let $`\gamma(w)`$ be the infimum of its support divided by
operational support. With two positive weights and one zero, (15a)
is still exact. For the guarantee, average over the unused message and
place the two-user selector in the corresponding pair cloud. For the
reverse bound append a constant output to the pair witnesses. To see why
extra layers cannot help, group the labels as $`T'=(123,12)`$,
$`U'=(13,1)`$, $`V'=(23,2)`$. Full pair covering and bottom covering for
$`\{1,2\}`$ bound the sum of $`g_S-b_S`$ on these six labels by
$`H(T',U',V')`$. Full packing at 1 and packing $`\{23,2\}`$ at 2 then give
the total rate on these labels at most

```math
H(T',U',V')-H(T',U'\mid Y_1)-H(V'\mid T',Y_2)
 = I(T',U';Y_1)+I(V';Y_2\mid T')-I(U';V'\mid T').
```

Reversing 1 and 2 gives the other Marton branch for the same law. All
bits assigned to these users have been counted, so the pair sum and
individual caps used for (15a) still apply, even with nonconstant layers
of zero message rate.

For three positive weights let $`\alpha_{ij}$` be (15a) for `$w_i,w_j`$.
Each operational triple satisfies $`w_iR_i+w_jR_j\le h_{\mathcal M^{(7)}_1}(w)/\alpha_{ij}`$ by serving just that pair.
Summing gives $`\gamma(w)\ge2/\sum_{i<j}\alpha_{ij}^{-1}`$.
For $`(256,16,1)`$ the factors are $24/25,24/25,288/289$, yielding
$`\gamma(w)\ge576/889>11/18`$. This is a **lower bound**, not the
sharp answer in that direction.

## 6. Matching three-receiver converses

For private satellites use $q=3,p=1$. Equation (11) bounds the sum
even with binning by $`h+\Delta_3`$, against $3h-E$ in (9). For one
mandatory root take $q=2$ equal informative arms, $p=1$, and append a
third receiver seeing a crossover $1/4$ noisy indicator of the first
legal edge. It is nonconstant, requires no extra input, and caps the
**combined** root and third satellite by
$`I(T,U_3;Y_3)\le1`$. In (3) retain at least the first two users'
correlation penalty and use (11) at every cloud posterior. This gives
$`h+\Delta_2+1`$ against $2h-E$. The two ratios tend to $1/3$ and
$1/2$, respectively. These are different witnesses.

**The first two rows for more receivers.** For any fixed $`K\ge3`$, the
same reasoning gives $1/K$ without a cloud and $`1/(K-1)`$ with a mandatory
root, both with independent satellites and with binning. Unicast proves
the first guarantee. For the second use $`L=s/(K-1)`$ and the grouped
trials of Section 3.1. Off the diagonal, row $i$ of trial $j$ earns at least
$`s-\sum_{l\notin\{i,j\}}y_l=L+\sum_{l\notin\{i,j\}} b'_l`$.
When every $`b'_i>0`$, reciprocal weighting gives a surplus of at least
$`(K-1)(K-2)`$ against a deficit of one, by pairing each ratio with its
reciprocal. Otherwise unicast suffices. For sharpness take $q=K$ or
$q=K-1$ equal informative arms, respectively, adding the weak arm in
the second case. In Section 4 use $`T_0=2^{h(qh+1)}`$, $`L=2^h T_0 qh^2`$
for the list length and $`s_0=2L^q`$. Then $`\log s_0=O_q(h^2)`$, so the
graph union bound still closes as $`m\to\infty`$; independent relabellings
on all pairs give the same tuple count formula. Equation (12) costs
at most $`1/h+1/(2h)`$ and (11) follows by the same induction. At $p=1$
the upper is $`h+O_q(\log m)`$ against $`qh-o(h)`$ in (9). This argument
does **not** give a sharp all-subsets constant for $K>3$.

### 6.1 Paying for all pair layers

Use $q=3$ and now $p=h^{-3}$. Let $`P,B,C_0`$ be the totals of private,
pair and root message rates in one feasible seven-layer law. The following
three simultaneous bounds suffice:

```math
\begin{aligned}
 P&\le p(h+\Delta_3),\\
 P+2B&\le p(2h+D_2),\\
 P+2B+3C_0&\le3ph,\qquad
 D_2=3(6+3+T_*)+2T_*+4,\quad T_*=3\ell .
\end{aligned} \tag{16}
```

The full load follows by summing receiver cuts: each independent split
is decoded once at **each** member. Equivalently, in (4) for the whole
incident set, covering of the two incident pairs pays their mutual
information. For the private bound write $L$ for the three pair variables,
$`L_i`$ for the two incident to $i$, $`D_i=(L_i,U_i)`$. Subtract full private
covering from singleton packing:

```math
\begin{aligned}
 P&\le H(U_{[3]}\mid L,T)-\sum_i H(U_i\mid L_i,T,Y_i)\\
  &\le\sum_i I(U_i;Y_i\mid L,T)-\mathrm{TC}(U_{[3]}\mid L,T).
\end{aligned}
```

Only the positive informations acquire the factor $p$ on removing
erasures. Drop smoothing and use (11). The middle load needs a separate
argument: a pair cloud is not constrained by an all-user minimum.

Set

```math
t_L=\mathrm{TC}(L\mid T),\qquad
 t_U=\sum_i H(U_i\mid L_i,T)-H(U_{[3]}\mid L,T).
```

Full covering requires at least $`t_L,t_U`$ in the two levels' redundancies.
Packing the three nonroot incident variables with the root correct gives
right side $`I(D_i;Y_i\mid T)+I(L_{i,1};L_{i,2}\mid T)`$. Each pair
redundancy is counted twice. Any two of the three pair mutual informations
sum to at most $`t_L`$ by the chain rule. Summing yields

```math
P+2B+\tfrac12 t_L+t_U\le p\sum_i I(D_i;Y_i^0\mid T)\le3ph .
 \tag{17}
```

Under a comparison law $Q$ keep the root, generate the pairs independently
given it, then the private variables independently from the original
$`P(U_i\mid L_i,T)`$ kernels, and keep the input kernel (extended legally
on null tuples). The divergence **to** $Q$ is $`t_L+t_U\le6ph`$. Hence
total variation is at most $`\sqrt{3ph\ln2}\le2/h`$. Replacing the law
in each clean information on the right of (17) costs at most
$`2(\delta h+h_2(\delta))\le6`$ bits: compare the two conditional
**value** entropies given the independent seed. Thus product structure
is a consequence of thinning and covering up to a controlled error, not
an assumption about the original optimizing law.

### 6.2 Why there are only two leading payloads below the root

Given $T$, implement $Q$ by six independent random variables: three
pair symbols and three independent private tables with entries for
the possible parent pairs. Each $`D_i`$ is determined by an incidence
set $`E_i`$ of two pair sources and its own table. No source occurs
more than twice. Apply the list construction of Section 4.2 without
tilt or truncation to these six sources, with $`L'=2^h\,8h^2`$.
The overlap bound with $6/L'$ gives book information at most three
bits per receiver, and $`2(L')^6\le s_0`$. Given the book the selected
indices $`J_1,\ldots,J_6`$ are independent. Disclosing the three orientation
tags costs at most $`T_{\ast}`$ bits per receiver and creates conditional
total correlation of mean at most $`T_{\ast}`$: for independent indices,
conditioning on a tag vector increases total correlation by at most
its entropy.

Fix a root, book and tag cell. Write $`D_J=\mathrm{TC}(J_{[6]})`$ there.
For any observation $O$, by the chain rule and the incidence count,

```math
\sum_i I(J_{E_i};O)
 \le\sum_i\sum_{a\in E_i}
 [H(J_a)-H(J_a\mid J_{<a},O)]
 \le2[I(J_{[6]};O)+D_J]. \tag{18}
```

Choose a coarsest endpoint $w$. The input is determined by the indices
and book. At each posterior given $`J_{E_i}`$, (10) lets arm $`i`$ dominate
arm $w$ in input information to within two bits, with no cost for $i=w$.
Using $`a_i=I(X;Y_i^0)`$ inside this cell, (18) gives

```math
\begin{aligned}
 \sum_i I(J_{E_i};Y_i^0)
 &\le \sum_i a_i-3a_w+\sum_i I(J_{E_i};Y_w^0)+4\\
 &\le \sum_{i\ne w}a_i+2D_J+4\le 2h+2D_J+4.
\end{aligned}
```

Restore the law-change, book and tag charges. This proves the middle
bound of (16) for arbitrary auxiliary sizes, including correlated pair
layers and private binning. Multiply the three bounds in their displayed
order by $1/2,1/6,1/3$: a layer decoded $j$ times has total coefficient
$`j\sum_{d\ge j} w_d=1`$. Therefore

```math
M\le p\left(\frac{11}{6}h+\frac{\Delta_3}{2}+\frac{D_2}{6}\right),
 \qquad C\ge p(3h-E).
```

The limit is $`(1+1/2+1/3)/3=11/18`$. Together with Section 3 this
establishes the unrestricted infimum. At $m=2^{20}$ the three finite
upper receipts are respectively below $1/3+10^{-6}$, $1/2+10^{-6}$
and $0.611111695$. None is an equality claim about a finite example.

**A code on the same family.** Put a uniform permutation of the three
receivers in the root. Reveal the endpoints of a uniform legal tuple in
that order, each to the remaining suffix, including the receiver whose
endpoint is now revealed. For any fixed order, each endpoint has entropy
at least $`D-3(D/m+1)`$ conditional on the preceding endpoints. Its
conditional mass exceeds $2^{-h}$ with probability at most
$`z=[3(D/m+1)+1]/(D-h)`$: reveal the heavy-atom flag and use the support
bounds $2^h$ and $2^D$ in the two cases. By (10) and the replacement
allowance, its own conditional information is at least
$`p[h(1-z)-3]`$. For each $`i\in S`$, the probability of suffix $S$ with
$i$ revealed next is $`1/(|S|\binom{3}{|S|})`$. The other credits are
nonnegative, so taking minima after mixing gives $`ph(1/3+1/2+1-o(1))`$
without binning. This explains the three contributions on the examples;
the guarantee on **arbitrary** channels still needs Section 3.4.

### 6.3 A fixed-superletter corollary

The same three infima hold if each formula is applied to $k$ uses as one
symbol and divided by $k$, even taking the best of any fixed finite
prefix. Products give the lower bounds. For the upper bounds thin all
arms by $p=h^{-3}$, **including** the weak one in the mandatory-root
example. In each positive conditional information separate the singleton
patterns, each of probability $`c=p(1-p)^{k-1}`$, as in (14). The other
patterns cost at most $`k(p-c)h`$ per informative arm. Put
$`\epsilon_k=1-c/p\le(k-1)p`$. Use (11) at each singleton site with the
same block auxiliaries: $`kc\le1`$ pays the total correlation. This works
also at each root posterior in (3), with the combined weak-arm credit at
most $kp$. In units of $kp$ the private-only and mandatory-root sums are
therefore at most $`h+\Delta_3+3\epsilon_k h`$ and
$`h+\Delta_2+1+2\epsilon_k h`$, respectively, on their different examples.
Omitting the weak third receiver and the root gives
$`h+\Delta_2+2\epsilon_k h`$ for private-only two-user coding.

For all seven layers, let $`P_k,B_k,C_{0,k}`$ be **block** rates.
The packing argument of (17) gives $`t_L+t_U\le6kph`$ before splitting
the masks. Thus the same comparison law on block auxiliaries has
variation at most $`2\sqrt{k}/h`$, and each clean singleton information
changes by at most $`4\sqrt{k}+2`$. Apply Section 6.2 separately to the
input kernel at each site. For $`1\le k\le h`$ this yields

```math
\begin{aligned}
 P_k/(kp)&\le h+\Delta_3+3\epsilon_k h,\\
 (P_k+2B_k)/(kp)&\le 2h+D_2+12(\sqrt{k}-1)+3\epsilon_k h,\\
 (P_k+2B_k+3C_{0,k})/(kp)&\le3h .
\end{aligned}
```

In the second row only the three law-change charges have changed from
(16), apart from multiple hits. Since $`\epsilon_k h\le1/h`$ and
$`\sqrt{k}\le m`$, the errors are $`o(h)`$ uniformly on this prefix.
Combine the loads with the same weights and use (9). For example at
$m=2^{20}$ the excess over the limiting fraction is below $`2\cdot10^{-6}`$
in each row throughout $`1\le k\le h`$. This does **not** give an upper
bound away from capacity at every length on a single channel.

### 6.4 What is computable

On finite rational tables, the two-user $`M_1`$ is a computable real by
the classical cardinality and evaluation results [7,10]: for
$`a=|\mathcal X|`$, one can use $`|U|,|V|\le a`$ and $`|T|\le a+4`$,
then grid the joint simplex and bound the entropy errors. For three
receivers one need not assume a cardinality bound for arbitrary
correlated overlapping layers. Let $`N_3`$ optimize the nested,
unbinned trees used in Section 3. Start at $`\{1,2,3\}`$. On a branch
each successive decoding set is a strict subset of its predecessor;
the choice of the next set
is part of the preceding decoded symbol. The branch can terminate at
any input distribution. There are twelve credits $`(S,i)`$ with $`i\in S`$.
Accumulate them over branches **before** minimizing over the members of
each set and summing the resulting layer rates. Then

```math
\tfrac{11}{18}C\le N_3\le M\le C .
```

Indeed the lower proof used only these trials, with the common price
available for their optimum as well. At a node splitting input prior
$p$ into $`p_v`$ with probabilities $`\mu_v`$ for set $S$, the immediate
credit at $`(S,i)`$ is $`H(pW_i)-\sum_v\mu_v H(p_vW_i)`$. Keep the mean
of the $`|\mathcal X|-1`$ free coordinates of $`p_v`$ and the vector of
the child's twelve continuation credits with $`H(p_vW_i)`$ subtracted
in the active cells. Caratheodory's theorem retains at most
$`|\mathcal X|+12`$ existing children, preserving all credits. Prune
from the bottom up. The depth is at most three. Enumerate the finitely
many labelled shapes and use rational simplex grids for child weights
and leaf priors. The averages give all internal priors, with no division
by a zero weight; entropy continuity [22] gives an effective mesh error.
This computes $`N_3`$ to any additive precision, not necessarily quickly.

**Nonattainment depends on the numerator.** Suppose the encoder can
choose three bits independently and receiver $i$ sees bit $i$ through
its own binary symmetric channel of crossover $1/4$. Write
$`c=1-h_2(1/4)>0`$. Independent satellites attain all three cuts, so
$M=C=3c$. Yet $`N_3=11c/6`$. Indeed the six orders of the preceding
suffix code, now revealing independent fair bits, give exactly $c/3$
at the root, $c/6$ per pair and $c/3$ per singleton. Conversely, for
$d=1,2,3$ condition on the history just before the first node with
at most $d$ members, charging zero if none occurs. Only these members
can receive later credits, and each member's credits from that node
onwards telescope to at most its conditional input information, at most
$c$. Averaging, the nested rates satisfy
$`\sum_{|S|\le d}|S|r_S\le dc`$. The weights $1/2,1/6,1/3$ again give
$11c/6$. Thus a **finite** table attains the $11/18$ ratio for $`N_3`$,
not for the seven-layer optimum: the last step of the strictness proof
uses simultaneous private satellites, not a single active chain.
Likewise on two such pipes a switched cloud with one active satellite
per cell has $`P\le c`$ and $`P+2C_0\le2c`$. Its best sum is $3c/2$
by mixing the two orders equally, whereas full Marton attains $2c$.

Both $`M_1`$ and $`N_3`$ are **achievable** real lower endpoints with
one-sided factors $4/3$ and $18/11$. Rational rates with any positive
slack in the fractions can be found: detect the zero case by identical
marginal rows and otherwise refine until a unicast trial certifies a
positive lower bound for relative precision. This is not a polynomial
time claim.

**Estimators, not rates.** If $`\alpha C\le A\le C`$ with $C>0$, the
two endpoints give

```math
\frac{|2A/(1+\alpha)-C|}{C}\le\frac{1-\alpha}{1+\alpha},
 \qquad \sqrt\alpha\le\frac{A/\sqrt\alpha}{C}\le\frac1{\sqrt\alpha}.
```

Thus $`8M_1/7`$ and $`36N_3/29`$ estimate the respective sums to relative
error at most $1/7$ and $7/29$. The geometric estimates have symmetric
factors $`2/\sqrt3`$ and $`\sqrt{18/11}`$. This elementary conversion is
not a stronger code: all these estimators can exceed capacity, for
example on a channel with just one informative output.

## 7. Two receivers with a fixed number of inputs: stronger floors

These are **lower bounds only**, not fixed-alphabet sharp constants.
Let $`a=|\mathcal X|\ge2`$. Both logarithms in (19) are **base two**.
Uniformly in all finite output alphabets and all $C>0$,

```math
\frac{M_1}{C}\ \ge\ \frac34+\frac{1}{24\lceil\log_2(16a)\rceil}
 \ >\ \frac34+\frac{1}{333\log_2 a}. \tag{19}
```

One may even replace $a$ in the first bound by
$`m_{\ast}=\min(a,8d)`$, where $`d\ge1`$ is the affine dimension of the
stacked rows $`(W_Y(\cdot\mid x),W_Z(\cdot\mid x))`$. A separate exact
interval calculation below gives $0.764312$ at three inputs and
$0.762944$ at four. These are operational guarantees using conditionally
independent satellites, not ratios to a converse. In this section one
can use that restricted optimum in place of $`M_1`$ throughout: it admits
the same common price, contains every trial used below and does not
exceed $`M_1`$. All normalizations are taken **after** the reliable-code
limit on the channel in question.

### 7.1 Three samples from a prior

For either arm write $`i(p)=I_p(X;O)`$ and $`J(p)=\mathbb E i(\widehat p_3)`$,
with $`\widehat p_3`$ the empirical prior of three iid draws. There is a
single reference prior $`u_{\ast}`$ independent of $p$ such that for
$`0<\alpha\le1/2`$, $`A=\log_2 3`$,

```math
\begin{aligned}
 \alpha i(p)-\beta i(u_*)&\le J(p)\le c\,i(p),\qquad c=2\ln(3/2),\\
 \beta&=m_*\max_{0\le x\le1/3} g(x),\\
 g(x)&=x[\alpha\log(1/x)-A+2x-(2-A)x^2],\quad g(0)=0.
\end{aligned} \tag{20}
```

**Reduction to two row values per output column.** Use nats temporarily.
For a column value $D$ sampled under $p$, with mean $`\mu`$, put
$`l(t)=t\ln t`$, including zero. The column contribution to $`\alpha i-J`$
is $`(\alpha-1)\mathbb E l(D)-\alpha l(\mu)+\mathbb E l(\bar D_3)`$,
where the bar is a three-sample mean. At fixed $`\mu`$ this is convex
in the prior. Indeed

```math
l(t)-t+1=\int_0^\infty
 [e^{-st}-e^{-s}+s(t-1)e^{-s}]\,\frac{ds}{s^2}
```

(differentiate twice and match at one), and the only nonlinear term
is $`(\mathbb E e^{-sD/3})^3`$. A maximum on the fixed-mean simplex
occurs at an extreme point, supported on at most two rows. This is a
column calculation, **not** a two-input reduction of the channel.

Normalize the pair to $1-t,1+t$, $`-1\le t\le1`$, and let $`K_t(x)`$ be
its Jensen gap at mass $x$ on the second row, divided by its midpoint
gap. Constant columns cost nothing. Reflect so $`x\le1/2`$. With
$`G(x,z)=\min(x,z)(1-\max(x,z))`$, integration of the second derivative
with zero endpoint values writes $`K_t(x)`$ as the mean of
$`G(x,z)/G(1/2,z)`$ under the density proportional to
$`G(1/2,z)/(1+(2z-1)t)`$. Use the continuous limit at $t=0$.
If $`\mathcal B_3`$ denotes expectation at $`\mathrm{Bin}(3,x)/3`$, the
integrand for $`\alpha K_t-\mathcal B_3 K_t`$ is

```math
F_x(z)=
 \frac{\alpha G(x,z)-3x(1-x)^2G(1/3,z)-3x^2(1-x)G(2/3,z)}
      {G(1/2,z)} .
```

For $`1/3\le x\le1/2`$ both ratios $`G(y,z)/G(x,z)`$ are minimized
at $z=x$; the subtracted sum divided by $`G(x,z)`$ is at least
$`(1-x)^2+x^2\ge1/2`$. For $`0<x\le1/3`$, $`F_x`$ is constant up to
$x$, nonincreasing from $x$ to $1/3$, and nonpositive thereafter:
on that last interval the subtracted ratio is at least
$`(1-x)(2-x)/2\ge5/9`$. The density relative to the $t=1$ density
is proportional to $`2z/(1+(2z-1)t)`$, nondecreasing in $z$.
Subtract $`\max(0,\mathbb E_1 F_x)`$ from $`F_x`$. Its sign can change
only from positive to negative, and its mean under the $t=1$ density
is nonpositive. Multiplication by the nondecreasing density ratio
preserves that inequality (compare with its value at the crossing).
Thus the positive charge is largest at $t=1$, where
$`K_1(x)=-2x\log x`$ and the difference is $`2g(x)`$. Zero masses follow
by continuity.

**One reference for all columns.** At the uniform prior the column
gap is at least $2/a$ times the midpoint gap of any selected pair,
by conditioning on those two labels. This proves (20) with $a$.
For the rank refinement choose a prior maximizing the determinant
of covariance $`\Sigma`$ in spanning affine coordinates $`z_x`$ of
dimension $d>0$ (the optimal-design principle [23]). Differentiation
of $`\log\det\Sigma`$ toward point mass $x$ gives
$`(z_x-\bar z)^T\Sigma^{-1}(z_x-\bar z)\le d`$. Thus for every column
with range $[l,h]$, $`(h-l)^2\le4d\,\mathrm{Var}(D)`$ at this prior.
Its gap in nats is at least $`\mathrm{Var}(D)/(2h)`$ by curvature,
whereas the midpoint gap at the extremes is at most
$`(h-l)^2/[2(h+l)]`$ by $`\ln u\le u-1`$. Widening endpoints cannot
decrease a midpoint Jensen gap. Hence this prior pays at least
$`1/(4d)`$ of any pair gap. Choose whichever **whole prior** gives the
better bound, then sum over columns, obtaining the stated $`m_{\ast}`$.

**Upper sampling inequality.** Normalize each positive column mean to
one and put $`\phi(t)=t\ln t-t+1`$. Using the same integral, the tangent
inequality for a cube at $e^{-s/3}$ gives

```math
\mathbb E\phi(\bar D_3)\ge 3\,\mathbb E\phi((D+2)/3)
 \ge (1-c)\,\mathbb E\phi(D).
```

For the second step the pointwise difference vanishes at zero and one,
has zero derivative at one, and second derivative
$`1/(t+2)-(1-c)/t`$ changing from negative to positive at
$`2(1-c)/c<1`$. Use the tangent at one on the convex part and the endpoint
chord on the concave part. Subtract from $`\mathbb E\phi(D)`$ and sum
columns. This finishes (20).

### 7.2 Extracting the trial from codes

Use independent messages $`A_1,A_2`$ of rates $R,S$ and a deterministic
encoder of length $`N`$ (fix randomness by averaging). Write $`s=R+S`$,
$`e_Y=y-R,e_Z=z-S`$. Let $w$ be the Section 2 price on $Y$.
Mask a simulated $Z^N$ word retaining each site independently with
probability $`\tau`$; call the mask and readings $E$ and put
$`v(\tau)=I(A_1;E\mid A_2)/N`$. Given $`D=(A_2,E)`$, sample three
conditionally iid copies of $`A_1`$ from its posterior, forming a list
$F$. Each row with $`A_2`$ has the original law, but the whole list
need not be independent of $`A_2`$. Indeed

```math
I(A_2;F)\le\mathrm{TC}(F\mid A_2)\le2Nv,\qquad
 v(0)=0,\quad v(1)\le e_Z .
```

Expand total correlation in list order and use conditional independence
given $D$; the endpoint follows by Fano on $`A_2`$. Simulate fresh $Y^N$
on each of the three rows and retain sites independently with probability
$`\sigma`$. Denote these masks and readings by $E'$. At fixed $`\tau`$ put
$`u(\sigma)=I(A_2;E'\mid F)/N`$. Then $`u(0)=0,\ u(1)\le3e_Y`$:
upper-bound the joint entropy by the sum given each row's own message,
subtract independent noise entropies, and apply whole-word Fano.

The actual cloud is $`T=(J,F,E')`$ for uniform site $J$. The satellites
are an independent uniform row index $I$ for $Y$ and the column tuple
$`V=(X_{1J},X_{2J},X_{3J})`$ for $Z$. Transmit the indexed letter
$`X=X_{IJ}`$ through fresh physical outputs. Neither $`A_2`$ nor $D$ is in
the cloud. For $`P=P_{X_{1J}\mid D,J}`$ the derivative argument of
Section 3.3 gives

```math
\delta_Y=I(X;Y\mid T,I)\le u'(\sigma)/3,\qquad
 \mathbb E i_Z(P)\le v'(\tau).
```

Conditioning also on an optionally retained own-site observation can
only lower the residual information. Decoding $`A_1`$ from a fresh word
given $D$ yields $`\mathbb E i_Y(P)\ge R-v`$. Decoding $`A_2`$ on **one
selected row for the entire word** with side information $F,E',I$
costs at most $`N(2v+u)`$ bits of leakage, so conditional subadditivity
and dropping $I$ from the positive entropy give
$`I(X;Z\mid T)\ge S-2v-u`$.

Given $V$, uniform selection uses exactly the empirical prior. Hence
$`a_Y=I(I;Y\mid T)\ge\mathbb E J_Y(P)-\delta_Y`$ and
$`b_Z=I(I;Z\mid T,V)=\mathbb E J_Z(P)`$. By the chain rule the trial
at price $w$ equals

```math
wy+(1-w)z+w I(X;Z\mid T)+(1-w)a_Y-w\delta_Y-b_Z.
```

Insert (20), using $`i_Y(u_{\ast})\le M_1`$. The disclosure costs are
$`wu+u'/3+\gamma v+c v'`$, with $`\gamma=2w+(1-w)\alpha`$.
As in (6), averaging $tF+dF'$ against the density proportional to
$`\exp(tx/d)`$ for $`F(0)=0`$ costs $`G_d(t)F(1)`$, where
$`G_d(t)=t/(1-e^{-t/d})`$, $`G_d(0)=d`$. Integrate first in $`\sigma`$
at fixed $`\tau`$, then in $`\tau`$. This proves

```math
\begin{aligned}
 M_1&\ge s-(1-w)(1-\alpha)R-(1-w)\beta M_1-P_w e_Y-Q_w e_Z,\\
 P_w&=G_1(3w)-w,\qquad Q_w=G_c(2w+(1-w)\alpha)-(1-w).
\end{aligned} \tag{21}
```

The reflected inequality holds at $1-w$ for the **same** split.
All Fano allowances vanish uniformly under the two integrations.

### 7.3 Uniform and numerical consequences

At a sum-optimal limiting split put $`z_{\ast}=M_1/C`$, $r=R/C$ and
$`u=w(1-w)`$. The two ordinary priced directions in (2) give

```math
0\le e_Y/C\le1-r-(1-z_*)/w,\quad
 0\le e_Z/C\le r-(1-z_*)/(1-w).
 \tag{22}
```

Endpoint prices already give $`M_1=C`$. Otherwise $`u\ge1-z_{\ast}`$.
Write $`\eta=z_{\ast}-3/4`$. If $`\eta>1/64`$ then (19) follows at once.
Else $`3/8\le w\le5/8`$ and $`(e_Y+e_Z)/C\le4\eta`$.

Set $`j=\lceil\log_2(16m_{\ast})\rceil\ge5`$, $`\alpha=4/(3j)\le4/15`$.
On $[1/16,1/8]$ one has $`\alpha\log(1/x)\le16/15<A-1/4`$,
and on $[1/8,1/3]$ it is at most $4/5<A-2/3$. Thus $`g\le0`$
on both intervals, including when $`m_{\ast}=2`$.
For $0<x<1/16$, $A-2x>4/3$, so maximizing
$`x[\alpha\log(1/x)-4/3]`$ gives
$`\beta\le m_{\ast}\alpha 2^{-j}/(\mathrm e\ln2)<\alpha/28`$.
Here $`\mathrm e`$ is the base of natural logarithms. On this band
$`P_w,Q_w\le13/8`$ by $`4/5<c<5/6,\ \gamma\le27/20`$ and
$`G_1(t)\le1+t/2+t^2/12`$ for $`t\ge0`$ (multiply by $e^t-1$ and compare
series). Average (21) and its reflection with weights $w,1-w$.
The two rate shares combine into $u$ and the reference cost is
$`2u\beta z_{\ast}\le49\beta/128`$. Thus

```math
\tfrac{15}{2}\eta\ge\alpha/4-49\beta/128,\qquad
 \frac{8}{45}\left(\frac14-\frac{49}{128\cdot28}\right)
 =\frac1{24}+\frac1{2880}.
```

This proves (19), since $`\lceil\log_2(16a)\rceil\le\log_2 a+5`$
and $`24(\log_2 a+5)<333\log_2 a`$ for $`a\ge2`$.
For smaller input bounds the same argument with tighter controls gives
the following **sufficient** floors. All decimals in the table are exact
rationals. The interval brackets the first stationary point of $g$.

| Upper bound on $`m_{\ast}`$ | $`\alpha`$ | Bracket | Upper $`\beta`$ | Floor $`\rho`$ | Closed price intervals |
|---:|---:|---:|---:|---:|---:|
| 3 | .4734 | [.0475275, .0475276] | .0840941 | .764312 | 84 |
| 4 | .4124 | [.0316402, .0316403] | .0673961 | .762944 | 87 |
| 5 | .3752 | [.0233607, .0233608] | .0578214 | .762056 | 39 |
| 8 | .3155 | [.0126314, .0126315] | .0434564 | .760549 | 33 |
| 65536 | .0811 | [.000000481492, .000000481493] | .003692 | .753285 | 12 |

Here is the finite certificate. The function
$`xg''(x)=-\alpha/\ln2+4x-6(2-A)x^2`$ increases on $[0,1/3]$;
$`g(0)=0,\ g(1/3)<0`$. With derivative positive at the left endpoint
and negative at the right, the first maximum is within the bracket
on the concave part. The tangent at the left evaluated at the right
bounds it above. For logs reduce to $`1\le y\le2`$ and use
$`z=(y-1)/(y+1)`$ in the series $`2\sum_{i=0}^{19} z^{2i+1}/(2i+1)`$
with upper remainder $`2z^{41}/[41(1-z^2)]`$.

In the weighted average of (21) the largest nonnegative slack coefficient is

```math
K=\max(0,F(w),F(1-w)),\qquad
 F(w)=wG_1(3w)+(1-w)G_c(2-(2-\alpha)w)-w.
```

By (22), $`z_{\ast}\le\rho`$ would require $`u\ge1-\rho`$ and

```math
1-u(1-\alpha)-(1+2u\beta)\rho
 \le K[1-(1-\rho)/u]. \tag{23}
```

Bisect $[3/8,1/2]$ adaptively; reflection covers the rest. On $[l,h]$
use $`h(1-h)`$ as the upper $u$, and bound $F$ above by
$`hG_1(3h)+(1-l)G_c(2-(2-\alpha)l)-l`$, likewise on the reflected
interval. The function $`G_d(t)`$ increases in both arguments. Use
$`c\le0.810930217`$ from the log series and the same degree-10 positive
exponential lower sum as in Section 3.4 for upper bounds on $G$.
Each closed interval either fails $`u\ge1-\rho`$ or violates (23)
strictly. There is no minimum channel strength or unchecked interpolation
between price samples.

## 8. Evidence and references

The finite calculations use integer and rational arithmetic. They check
the finite graph parameters and loss budgets, singleton-mask accounting,
the six suffix orders, incidence and load weights, all price triangles
and the surplus in (8a), and the log and price bounds in Section 7.
They do not enumerate the graphs or all channels. The coding reductions,
existence of the graph family and limiting arguments are mathematical
proofs. Neither the analytic arguments nor the computer-assisted parts
are claimed to be Lean 4 formalizations.

1. T. M. Cover, [Broadcast channels](https://doi.org/10.1109/TIT.1972.1054727), *IEEE Trans. Inf. Theory* **18** (1972), 2-14.
2. K. Marton, [A coding theorem for the discrete memoryless broadcast channel](https://doi.org/10.1109/TIT.1979.1056046), *IEEE Trans. Inf. Theory* **25** (1979), 306-311.
3. A. El Gamal and E. C. van der Meulen, [A proof of Marton's coding theorem for the discrete memoryless broadcast channel](https://doi.org/10.1109/TIT.1981.1056302), *IEEE Trans. Inf. Theory* **27** (1981), 120-122.
4. Y. Liang, G. Kramer and H. V. Poor, [On the equivalence of two achievable regions for the broadcast channel](https://doi.org/10.1109/TIT.2010.2090236), *IEEE Trans. Inf. Theory* **57** (2011), 95-100.
5. C. Nair and A. El Gamal, [An outer bound to the capacity region of the broadcast channel](https://doi.org/10.1109/TIT.2006.887492), *IEEE Trans. Inf. Theory* **53** (2007), 350-355.
6. A. El Gamal and Y.-H. Kim, [Network Information Theory](https://doi.org/10.1017/CBO9781139030687), Cambridge University Press, 2011, Ch. 8.
7. A. A. Gohari and V. Anantharam, [Evaluation of Marton's inner bound for the general broadcast channel](https://doi.org/10.1109/TIT.2011.2169537), *IEEE Trans. Inf. Theory* **58** (2012), 608-619.
8. Y. Geng, V. Jog, C. Nair and Z. V. Wang, [An information inequality and evaluation of Marton's inner bound for binary input broadcast channels](https://doi.org/10.1109/TIT.2013.2253511), *IEEE Trans. Inf. Theory* **59** (2013), 4095-4105.
9. Y. Geng, A. Gohari, C. Nair and Y. Yu, [On Marton's inner bound and its optimality for classes of product broadcast channels](https://doi.org/10.1109/TIT.2013.2285925), *IEEE Trans. Inf. Theory* **60** (2014), 22-41.
10. V. Anantharam, A. Gohari and C. Nair, [On the evaluation of Marton's inner bound for two-receiver broadcast channels](https://doi.org/10.1109/TIT.2018.2880241), *IEEE Trans. Inf. Theory* **65** (2019), 1361-1371.
11. A. Gohari, Y. Liu and C. Nair, [The capacity region for classes of sum-broadcast channels](https://arxiv.org/abs/2606.12839), arXiv:2606.12839, 2026.
12. M. Huang, Yanxiao Liu and Yi Liu, [Sub-optimality of Marton's inner bound for the two-receiver broadcast channel](https://arxiv.org/abs/2608.19869v1), arXiv:2608.19869v1, 2026.
13. A. A. Gohari, A. El Gamal and V. Anantharam, [On Marton's inner bound for the general broadcast channel](https://arxiv.org/abs/1006.5166v2), arXiv:1006.5166v2, 2011.
14. R. Tang, S. Xie and Y. Wu, [On the achievable rate region of the K-receiver broadcast channels via exhaustive message splitting](https://doi.org/10.3390/e23111408), *Entropy* **23** (2021), 1408; [preprint, Sec. V-A5](https://arxiv.org/abs/2010.00851v1).
15. H. Romero and M. K. Varanasi, [Rate splitting, superposition coding and binning for groupcasting over the broadcast channel: a general framework](https://arxiv.org/abs/2011.04745v1), arXiv:2011.04745v1, 2020.
16. C. Nair and A. El Gamal, [The capacity region of a class of three-receiver broadcast channels with degraded message sets](https://doi.org/10.1109/TIT.2009.2027512), *IEEE Trans. Inf. Theory* **55** (2009), 4479-4493.
17. A. Padakandla and S. S. Pradhan, [Achievable rate region for three user discrete broadcast channel based on coset codes](https://doi.org/10.1109/TIT.2018.2798669), *IEEE Trans. Inf. Theory* **64** (2018), 2267-2297.
18. R. H. Etkin, D. N. C. Tse and H. Wang, [Gaussian interference channel capacity to within one bit](https://doi.org/10.1109/TIT.2008.2006447), *IEEE Trans. Inf. Theory* **54** (2008), 5534-5562.
19. G. Dueck, [The strong converse of the coding theorem for the multiple-access channel](https://www.math.uni-bielefeld.de/ahlswede/papers/dueck.html), *J. Combinatorics, Information and System Sciences* **6** (1981), 187-196.
20. R. Ahlswede, [An elementary proof of the strong converse theorem for the multiple-access channel](https://pub.uni-bielefeld.de/record/1913152), *J. Combinatorics, Information and System Sciences* **7** (1982), 216-230.
21. J. L. Carter and M. N. Wegman, [Universal classes of hash functions](https://doi.org/10.1016/0022-0000%2879%2990044-8), *J. Comput. Syst. Sci.* **18** (1979), 143-154.
22. M. A. Alhejji and G. Smith, [A tight uniform continuity bound for equivocation](https://doi.org/10.1109/ISIT44484.2020.9174350), *Proc. IEEE ISIT*, 2020, 2270-2274.
23. J. Kiefer and J. Wolfowitz, [The equivalence of two extremum problems](https://doi.org/10.4153/CJM-1960-030-4), *Canadian J. Math.* **12** (1960), 363-366.
24. C. Nair, [A note on outer bounds for broadcast channel](https://arxiv.org/abs/1101.0640), arXiv:1101.0640, 2011, Sec. III, Bound 3.
25. I. Csiszar and J. Korner, [Broadcast channels with confidential messages](https://doi.org/10.1109/TIT.1978.1055892), *IEEE Trans. Inf. Theory* **24** (1978), 339-348.
26. P. P. Bergmans, [Random coding theorem for broadcast channels with degraded components](https://doi.org/10.1109/TIT.1973.1054980), *IEEE Trans. Inf. Theory* **19** (1973), 197-207.
27. Y. Polyanskiy, H. V. Poor and S. Verdu, [Channel coding rate in the finite blocklength regime](https://doi.org/10.1109/TIT.2010.2043769), *IEEE Trans. Inf. Theory* **56** (2010), 2307-2359.
28. J. Korner and K. Marton, [General broadcast channels with degraded message sets](https://doi.org/10.1109/TIT.1977.1055655), *IEEE Trans. Inf. Theory* **23** (1977), 60-64.
