# Two uses can beat the optimized Han--Kobayashi sum

**Results.** Rates are in bits per physical use. There is a deterministic
two-user interference channel with alphabet sizes
$`(2^{15},2^7;2^{10},2^{10})`$ for which

```math
11+\log_2 3\le H_1\le 13-\frac13\log_2(4/3)
  <13=H_2=C_\Sigma^0=C_\Sigma^{\max}=C_\Sigma^{\rm av}.
```

The pair $`(8,5)`$ is transmitted with **zero error in two uses**. Here $`H_n`$
is the optimized Han--Kobayashi (HK) sum on the $n$-letter channel divided
by $n$, with time sharing. The exact maximum zero-error message products
at lengths one and two are $6144$ and $2^{26}$. The one-use product
gives only a **lower** bound on $`H_1`$. In particular the gain over HK is
at least $`\tfrac13\log_2(4/3)>1/8>7/20480`$, not claimed sharp.

For every positive integer $G$ we construct a deterministic channel
with two-use zero-error rates $`(10(G+2),6(G+2))`$ and

```math
H_2=C_\Sigma^0=C_\Sigma^{\max}=C_\Sigma^{\rm av}=B=16(G+2),
 \qquad B-H_1\ge G+1/2 .
```

The alphabet **bit widths**, not the alphabet sizes, are linear in $G$.
These exact-sum examples have $`C_\Sigma^0/H_1\to16/15`$. A modification
in Section 4 lets us prescribe the **exact** difference: for $k=G+1$
it gives $`H_1=15k+3`$ and $`H_2=C_\Sigma^0=C_\Sigma^{\rm av}=16k+2`$.
There are unbounded additive gains even on a one-sided variant. A
full-support variant retains unbounded gains at vanishing error, not
at zero error.

For a different, tagged channel, Section 5 evaluates $`H_1`$ and the
optimal two-use zero-error message product exactly. The ratio of the
two-use zero-error rate to $`H_1`$ tends to $11/10$. The operational sum
is bracketed to within half a bit, not evaluated exactly. We treat
only one read per tag and two slots; longer batch schedules are not
two-use witnesses.

## 1. Model and comparison

The messages are independent and uniform; the finite channel is memoryless.
Each encoder has only its own message, and each decoder wants only its own
message. There is no feedback, cooperation, shared randomness or state.
Codes are deterministic. Error means at least one wrong decision. Let
$`N_n^0`$ be the largest product $`M_1M_2`$ of message counts in a zero-error
code of length $n$; neither count has to be a power of two. The
three operational sums are suprema over the closed zero-error, vanishing
maximal-error and vanishing average-error regions, respectively. In
general $`C_\Sigma^0\le C_\Sigma^{\max}\le C_\Sigma^{\rm av}`$. On a
deterministic table any erroneous tuple gives maximal error one, so
vanishing maximal error eventually forces zero error. We do not expurgate
a joint codebook into a product; compare [D78], [LVLE] on error criteria
and [Cai] on the distinct model allowing randomized encoders.
All logs are base two; $`h_2`$ denotes binary entropy. Widths and counts
are integers. See [Sh], [S77], [C78], [CT], [EK] for background.

Write $`\Xi_i`$ for the whole input of user $i$. At one use let $Q$ denote
time sharing and $`K_i`$ the public layers. Allow **every** finite law

```math
P_Q P_{K_1,\Xi_1\mid Q} P_{K_2,\Xi_2\mid Q}.
```

At fixed $Q=q$, suppressing $q$ in the notation, define

```math
\begin{aligned}
 J &= I(\Xi_1,K_2;Y_1)+I(\Xi_2;Y_2\mid K_1,K_2),\\
 E &= I(\Xi_1,K_2;Y_1\mid K_1)+I(\Xi_2,K_1;Y_2\mid K_2).
\end{aligned}
```

The full single-letter region [HK], [CMGE] satisfies

```math
R_1+R_2\le\min\{\mathbb E_Q J,\mathbb E_Q E\}
 \le \mathbb E_Q[(1-\mu)J+\mu E]\quad(0\le\mu\le1).             \tag{1}
```

These are the sum rows (3) and (5) in [NXY, Theorem 1]. More explicitly,
in the compact superposition formulation [CMGE], [EK], put, for $`j\ne i`$,

```math
(a_i,d_i,e_i,g_i)=\big(
 I(\Xi_i;Y_i\mid K_i,K_j), I(\Xi_i;Y_i\mid K_j),
 I(\Xi_i,K_j;Y_i\mid K_i), I(\Xi_i,K_j;Y_i)\big).
```

The nonnegative private/public splits $`R_i=u_i+v_i`$ satisfying

```math
(u_i,u_i+v_i,u_i+v_j,u_i+v_i+v_j)\le
 \mathbb E_Q(a_i,d_i,e_i,g_i)
```

componentwise are achievable in HK (closure). These are the four
packing bounds for a wrong private or wrong own public word, each
with the other public word correct or wrong. Adding gives $`J=g_1+a_2`$
and $`E=e_1+e_2`$ before averaging. Indeed the splits imply all seven
inequalities of [NXY, Theorem 1]: besides the two individual and three
sum bounds, add $`g_i,a_i,e_j`$ to bound $`2R_i+R_j`$. In the
independent-private-layer description, replacing the own layers by the
actual input in these bounds follows by data processing given the
retained public layers. We never minimize separately at each
$q$. Even if other HK constraints are discarded, a **fixed** $`\mu`$ in
(1) suffices for our upper bounds.

Conversely, constant public layers include the private rates
$`I(\Xi_i;Y_i)`$ for independent inputs, also on superletters. Uniform
independent messages of any length $n$ zero-error product code give
$`I(\Xi_i;Y_i)=\log M_i`$ on that superletter: the output determines the
message and the input is its deterministic encoding. Thus $`H_n`$ is at
least the sum of that code per use and at most $`C_\Sigma^{\rm av}`$ by
HK achievability. No general maximal-error guarantee for HK is used.

Unbounded gains can only be **additive**. For any two-user channel in
this model let $`c_i`$ be the largest one-user information of user $i$
over all input laws for that user and all fixed symbols of the other.
Giving the other input word to receiver $i$ bounds its information by
$`I(\Xi_i^n;Y_i^n\mid\Xi_j^n)\le\sum_r I(\Xi_{ir};Y_{ir}\mid\Xi_{jr}) \le nc_i`$ by independence and memorylessness. Conversely, holding the
other sender fixed realizes $`c_i`$ in HK. Thus the elementary genie
bound is $`C_\Sigma^{\rm av}\le c_1+c_2\le2H_1`$.

We will use the following entropy bound for arbitrary nonnegative
prices $`z_s`$ and any selector law, including laws with missing atoms:

```math
H(S)-\mathbb E z_S\le \log\sum_s 2^{-z_s}.                       \tag{1a}
```

Subtract the divergence from $`P_S`$ to the law proportional to $`2^{-z_s}`$
from the right side to obtain the left side [CT].

## 2. Complementary reads and an exact converse

Use two read maps $`P_0,P_1`$ taking an $f$-bit table and a $2k$-bit
selector to an $h$-bit vector. Throughout the balanced constructions,
$k$ is the width of **each half** of the selector, not its total width.
For each fixed selector the map on the table is binary linear of rank
$h$. Let

```math
\begin{array}{ll}
 \Xi_1=(L,X,X',T), & L\text{ a bit},\quad X,X'\text{ tables},\\
 \Xi_2=(S,R,U), & S,R,T\text{ of length }2k,\quad U\text{ of length }h.
\end{array}
```

All bit strings of the specified widths are allowed. With
$`A_s=P_L(X,s)`$ and $`D_r=P_{1-L}(X',r)`$ the channel is

```math
Y_1=(X,S,T\oplus R),\qquad Y_2=(S,R,D_R,U\oplus A_S).          \tag{2}
```

In particular $L$ is not furnished to either decoder. The widths are
$`(1+2f+2k,4k+h; f+4k,4k+2h)`$.

**Code.** Fix $`L_1=0,L_2=1`$. In slot $`i\in\{1,2\}`$ send
$`X'_i=X_{3-i}`$ at the first encoder and $`R_i=S_{3-i}`$ at the second.
All $`X_i,T_i,S_i,U_i`$ are free. Receiver 1 knows each $`R_i`$ from the
other slot's $S$ and unmasks $`T_i`$. Receiver 2 uses the other slot's
$D$ to unmask $`U_i`$, since
$`P_{1-L_{3-i}}(X'_{3-i},R_{3-i})=P_{L_i}(X_i,S_i)`$.
This gives $`(f+2k,h+2k)`$ per use. The copies are made within each
encoder, not between encoders. The two slots have the same transition
law; only the chosen inputs differ. Repetition and padding give
operational achievability.

**All lengths.** Put $B=f+h+4k$. Now let all variables stand for words
of length $n$, with arbitrary dependence within each sender and
independence between senders. Write $`I_i=I(\Xi_i;Y_i)`$. Given input 1,
output 1 has exactly the uncertainty of $`(S,R)`$; given input 2, output
2 has just the uncertainty of the two reads at its selectors. Hence

```math
\begin{aligned}
 I_1 &\le H(X)+H(S)+2kn-H(S,R),\\
 I_2 &\le H(S,R)+H(D_R\mid S,R)+nh-H(D_R,A_S\mid S,R),\\
 nB-I_1-I_2 &\ge nf-H(X)+2kn-H(S)+H(A_S\mid D_R,S,R)\ge0.
\end{aligned}                                                     \tag{3}
```

In particular $U$ need not be independent of $`(S,R)`$. For joint average
error $`\epsilon`$, each individual error is at most $`\epsilon`$. Fano's
inequality and data processing give
$`(1-\epsilon)\log(M_1M_2)\le I_1+I_2+2`$. Divide by $n$ and let
$`n\to\infty`$, $`\epsilon\to0`$. Together with the code this proves
$`C_\Sigma^0=C_\Sigma^{\max}=C_\Sigma^{\rm av}=H_2=B`$. At zero error
the information sum is exactly the log message product, so (3) and
repetition give $`N_{2j}^0=2^{2jB}`$ for every positive integer $j$.

### The HK cost of using just one letter

Fix $q$ of positive mass again and put $`\delta=2k-H(S)`$. In both
first-receiver terms of (1) the subtracted entropy is $`H(S,R\mid K_2)`$.
It cancels the selector entropy in the second-receiver term. The latter
subtracts $`H(D_R,A_S\mid S,R,K_1)`$ in both cases: given $`S,R,K_1`$ the
other sender's $`K_2,U`$ cannot change the law of the reads. In $J$
retain $`H(D_R\mid S,R,K_1)`$ in the positive entropy, just as in (3);
in $E$ allow both $h$-bit output fields their full widths. Thus

```math
\begin{aligned}
 B-J &\ge \delta+f-H(X)+H(A_S\mid D_R,S,R,K_1),\\
 B-E &\ge \delta+f-H(X\mid K_1)+H(D_R,A_S\mid S,R,K_1)-h .
\end{aligned}                                                     \tag{4}
```

Let $H^{[l]}$ mean entropy conditional on $L=l,Q=q$
(only positive-mass labels). For **fixed** indices $s,r$, even off the
selector support, set

```math
\begin{aligned}
 b_l(s,r)&=H^{[l]}(A_s\mid D_r,K_1),\\
 p_l(s,r)&=f-H^{[l]}(X\mid K_1)+H^{[l]}(D_r,A_s\mid K_1)-h .
\end{aligned}
```

Both are nonnegative: $`p_l=f-h-H^{[l]}(X\mid A_s,K_1)+H^{[l]}(D_r\mid A_s,K_1)`$
and each fiber of $`A_s`$ has $2^{f-h}$ points. Conditioning the read
entropies in (4) further on $L$ can only decrease them on average.
Replacing $`H(X\mid K_1)`$ by $`H(X\mid K_1,L)`$ costs at most $`H(L)`$.
Since $`(S,R)`$ is independent of $`(L,K_1,X,X',T)`$ given $q$,

```math
B-(1-\mu)J-\mu E
 \ge\delta+\mathbb E[(1-\mu)b_L(S,R)+\mu p_L(S,R)]-\mu H(L).     \tag{5}
```

No independence of $S$ from $R$, or of $L$ from its tables, was used.

**Comparing reads.** For $t$ index pairs $`(s_j,r_j)`$, read the *same*
tables at all those indices. Let $`r_+`$ be the joint binary rank of the
$t$ positive reads on $X$ and $`r_-`$ that of the negative reads on $X'$,
at fixed $l$. For each pivot $i$,

```math
r_+-r_- \le p_l(s_i,r_i)+\sum_{j\ne i} b_l(s_j,r_j).            \tag{6}
```

Indeed the positive tuple has entropy given $`K_1`$ of at least
$`H^{[l]}(X\mid K_1)-(f-r_+)`$ by its fiber size. To bound that entropy from
above, expose $`(D_{r_i},A_{s_i})`$ first, the other negative reads next
(at most $`r_--h`$ more bits on each fiber of $`D_{r_i}`$), and then each
remaining positive read given its negative partner and $`K_1`$. Subtraction
gives (6), even if $X,X'$ are correlated.

## 3. The 13-bit channel

For general coordinate reads choose $0<c<h$ and
$`f=\max\{2^k h,c+2^{2k}(h-c)\}`$. Type 0 selects one of $2^k$ disjoint
$h$-bit chunks by the first $k$ selector bits. Type 1 reads a common
$c$-bit prefix and one of $2^{2k}$ disjoint $`(h-c)`$-bit chunks after it,
indexed by the entire selector. The two layouts can overlap each other.
For two reads of a given type their rank is $`h+d_l(s,t)`$, where

```math
d_0(s,t)=h\,{\bf1}_{\operatorname{pref}(s)\ne\operatorname{pref}(t)},
 \qquad d_1(s,t)=(h-c){\bf1}_{s\ne t}.
```

Take $`(k,h,c,f)=(1,3,2,6)`$. Explicitly, for
$`X=(x_0,\ldots,x_5)`$ and $`s=(a,b)`$,

```math
P_0(X,s)=(x_{3a},x_{3a+1},x_{3a+2}),\qquad
 P_1(X,s)=(x_0,x_1,x_{2+2a+b}).
```

This and (2) specify every row. The two message sizes are $2^{16}$ and
$2^{10}$, so the sum is $`(16+10)/2=13`$ bits per use, not 13 bits per
block. By (3) no longer code can improve it.

### Sharp one-use product

Fix $L=1$, use every $`(X,T)`$, and fill chunk $a$ of $X'$ with
$`(x_0,x_1,x_{2+2a})`$. Use $`S=R=(a,b)`$. For $b=0$ allow all eight
$U$'s, and for $b=1$ fix the last bit of $U$ to zero. Receiver 1
recovers $T$ from $S$. Receiver 2 gets the first two mask bits from
$`D_R`$ and, whenever needed, the third. Hence $`M_1=256`$, $`M_2=24`$.

Conversely, for an arbitrary one-use zero-error code write
$`\mathcal U_{sr}`$ for the set of payloads used at $`(s,r)`$ and let
$`d=\max_s|\{r:\mathcal U_{sr}\ne\varnothing\}|`$. For fixed $X=x$,
each first message gives $d$ possible masked outputs at a maximizing
$s$. These sets must be disjoint, so there are at most $4/d$ such
messages. Call $s$ large if some $`|\mathcal U_{sr}|>4`$. If at most
two selectors are large then $`M_2\le(2\cdot8+2\cdot4)d`$, which with
$`M_1\le64\cdot4/d`$ proves the bound.

Otherwise select three large $s$ and corresponding $`r_s`$. On the
first codebook, $`A_s`$ must be a function of $`D_{r_s}`$: two different
masks for the same negative read would give intersecting translates
of $`\mathcal U_{s r_s}`$ inside eight points, confusing **different**
second messages. For $L=0$ two of the three $s$ have different
prefixes. Their positive reads determine $X$, and the two negative
reads together have at most $2^4$ values. For $L=1$ two $`r_s`$ share
a prefix. Their negative reads coincide, giving at most eight values;
the corresponding two positive reads specify four bits of $X$.
Thus at most $`16+8\cdot4=48`$ different $X$ occur across the two labels.
Now $`M_1\le48\cdot4/d`$ and $`M_2\le32d`$. In either case

```math
N_1^0=6144,\qquad H_1\ge\log N_1^0=11+\log 3.
```

### Bounding all single-letter HK laws

Take the common weight $`\mu=1/3`$ in (5). At each fixed $`q,l`$ of
positive probability let

```math
z_s=\min_r \frac{p_l(s,r)+2b_l(s,r)}3
```

and choose a minimizing $`r_s`$ for **every** $s$. We claim

```math
\sum_s 2^{-z_s}\le
 \begin{cases}4\cdot2^{-2/3}&l=0,\\4\cdot2^{-1/3}&l=1.\end{cases} \tag{7}
```

For two indices $s,t$ with rank difference at least $`j\in\{1,2\}`$,
use (6) in both orders. Twice the first inequality plus the reverse,
and nonnegativity of $`b_l`$, give $`2z_s+z_t\ge j`$; likewise
$`z_s+2z_t\ge j`$. Consequently

```math
2^{-z_s}+2^{-z_t}\le 2\cdot 2^{-j/3}.
```

Indeed if the smaller price $u$ is below $j/3$, the sum is at most
$2^{-u}+2^{2u-j}$. This convex function on $[0,j/3]$ has maximum at
an endpoint, and $`1+2^{-j}\le 2\cdot2^{-j/3}`$ by cubing for $j=1,2$.

For $l=0$, pair selectors by flipping the prefix. Each pair gives
$j=2$. For $l=1$, group by the prefix of $`r_s`$; a pair within a group
gives $j=1$. Two pairs suffice unless the sizes are $3,1$. In that
case the triple has positive rank five and negative rank three.
Sum (6) over the three pivots to obtain $`\sum_{\rm triple}z_s\ge2`$.
If all three prices are at most one, the chord
$`2^{-z}\le1-z/2`$ bounds the triple's contribution by two. Otherwise
it is at most $`1/2+2\cdot2^{-1/3}`$ by the pair bound. Adding at most
one for the singleton gives (7) in either case.

By (1a) and (7), $`\delta+\mathbb E_{S,R}(p_l+2b_l)/3`$ is at least
$2/3$ for label zero and $1/3$ for label one. The selector law is
unchanged by conditioning on the label. Write $`x=\Pr(L=0\mid q)`$.
Equation (5) and divergence from $`(1/3,2/3)`$ now give

```math
B-\tfrac23 J-\tfrac13 E
 \ge \tfrac13[1+x-h_2(x)]\ge \tfrac13\log(4/3).
```

This survives time sharing by (1). Since $`(4/3)^8>2^3`$, it certifies
more than $1/8$ bit per use. The gap itself is not evaluated:

```math
\tfrac13\log(4/3)\le 13-H_1\le\log(4/3).
```

**Independent coarser certificate.** Fix $l$ and choose $`r_s`$ minimizing
$`p_l(s,r)+b_l(s,r)`$ over all $r$ separately for each $s$. For any
permutation $`\pi`$ of the four selectors, sum (6) for the pairs at
$`s,\pi(s)`$ with the first as pivot. The sum of the four minima is at least

```math
\sum_s [d_l(s,\pi(s))-d_{1-l}(r_s,r_{\pi(s)})].
```

For $l=0$, flip the first bit: each difference is at least $3-1=2$.
For $l=1$, group by the first bit of $`r_s`$ and cycle each nonsingleton
group. At least three selectors move, each contributing one; fixed
points contribute zero. Therefore for $`x=\Pr(L=0\mid q)`$,

```math
\mathbb E[p_L+b_L]\ge(3+5x)\min_s P_S(s)
                  \ge(3+5x)(1/4-\sqrt{\delta}).
```

For the last step, $`\delta`$ is divergence from uniform. Grouping on
one atom of mass $z$ lower bounds it by binary divergence from $1/4$,
whose second derivative in $z$ is $`1/[z(1-z)\ln 2]\ge4`$ and whose value
and slope vanish at $1/4$. The bound extends to endpoints by continuity.

Binary divergence from $`(1/3,2/3)`$ gives
$`H(L)=h_2(x)\le x+\log(3/2)<x+3/5`$, since $3^5<2^8$.
Take $`\mu=1/256`$. As $`1-\mu\ge\mu`$, (5) and this estimate imply

```math
B-(1-\mu)J-\mu E
 \ge \delta+\mu(3/20-8\sqrt{\delta})
 =(\sqrt{\delta}-4\mu)^2+3\mu/20-16\mu^2
 \ge 7/20480 .
```

Again the same weight works at every $q$.

## 4. Arbitrarily large improvements with the same two slots

Here $`t\ge2`$ counts hypothetical reads in (6), **not** channel uses.
Suppose the rank difference in (6) is at least $`(t-1)c_{\ast}`$ when

* $l=0$ and the $t$ positive prefixes are all distinct, or
* $l=1$ and the $t$ positive selectors are distinct while the $t$
  negative prefixes coincide.

Call a pair good for label $l$ if
$`p_l+(t-1)b_l<(t-1)c_{\ast}`$. Summing (6) over all pivots excludes either
configuration among good pairs. Thus the good pairs project to at most
$`(t-1)2^k`$ positive selectors: for label 0 there are at most $t-1$
prefixes, and for label 1 at most $t-1$ selectors per negative prefix.
If $`\gamma_l`$ is the good-pair probability under the actual $`(S,R)`$
law, describing the indicator first costs at most one bit, then $S$
costs at most $`k+\log(t-1)`$ bits on good pairs and $2k$ otherwise. Hence

```math
\delta\ge\gamma_l(k-\log(t-1))-1,\qquad
 \mathbb E_{S,R}[p_l+(t-1)b_l]\ge(1-\gamma_l)(t-1)c_* .
```

Use (5) with $`\mu=1/t`$, average over labels, pay $`H(L)/t\le1/t`$,
and only then average over $Q$. This proves

```math
B-H_1\ge \min\{k-\log(t-1),(1-1/t)c_*\}-1-1/t.                  \tag{8}
```

**Coordinate version.** The preceding chunk maps satisfy the hypotheses
with $t=2$ and $`c_{\ast}=\min(c,h-c)`$. For example $k=8G$, $h=256G$,
$c=h/2$ give a gap of at least $`8G-3/2\ge G`$, albeit with very wide
tables. This is not an argument by taking independent copies of a channel
with a one-letter deficit: grouping can itself improve HK.

**Linear-width version.** Let $`2t\mid h`$, $f=th$ and

```math
k=\frac{(t-1)h}{2t},\qquad |S|_{\rm bits}=|R|_{\rm bits}
 =|T|_{\rm bits}=2k=\frac{(t-1)h}{t}.
```

Use a fixed binary basis of $`\mathbb F_{2^h}`$, inject prefixes and whole
selectors into that field as $`\alpha_{\operatorname{pref}(s)}`$ and
$`\beta_s`$, and let $`\pi`$ retain the low $h/2$ coordinates, zeroing the
others. Zero extension suffices for the injections. To print such a
channel one can search monic binary polynomials of degree $h$ for the
first with no factor of degree $1$ through $`\lfloor h/2\rfloor`$ and
work modulo it. Indeed the roots of $z^{2^h}-z$ in its splitting field
form a field of $2^h$ elements (the derivative is $-1$). Elements of
smaller degree $d$ have $`d\mid h`$, hence $`d\le h/2`$, and solve
$z^{2^d}=z$. Since $`\sum_{d=1}^{\lfloor h/2\rfloor}2^d<2^h`$, some
element has degree $h$ and its minimal polynomial suffices.

For the table
$`X=(x_0,\ldots,x_{t-1})`$ set $`F_X(z)=\sum_{i=0}^{t-1}x_i z^i`$ and

```math
P_0(X,s)=F_X(\alpha_{\operatorname{pref}(s)}),\qquad
 P_1(X,s)=x_0+\pi(F_X(\beta_s)-x_0).
```

Each read is onto by constant polynomials. Evaluations at $t$ distinct
points determine the degree $<t$ polynomial: a nonzero difference cannot
have $t$ roots. This classical interpolation property [RS] gives rank
$th$ for $t$ distinct type-0 prefixes. Type 1 has rank at most
$`h+(t-1)h/2`$, with equality on $t$ distinct selectors: prescribe the
$t$ projected evaluations by interpolation, then adjust the complementary
coordinates of the constant coefficient without altering them.
Type 0 at a common prefix has rank $`h`$. Thus (8) applies with $`c_{\ast}=h/2`$.
For a one-use code take $L=0$, fix the prefix of $S$, set $R=S$ and
take $X'$ to be the constant polynomial equal to the prescribed positive
evaluation. This works for every suffix; only $k$ bits are lost.
Consequently

```math
k-\log(t-1)-1-1/t\le B-H_1\le k,\qquad B=(t+1)h+4k .
```

For fixed $t$ the ratio $`B/H_1`$ therefore tends to

```math
\frac{2t^2+6t-4}{2t^2+5t-3}
 =\frac{16}{15}-\frac{2(t-2)(t-3)}{15(2t^2+5t-3)} .
```

The largest limit in this family occurs at $t=2,3$. This is not a
universal ceiling.

In particular $t=2,h=4k$ gives widths $`(18k+1,8k;12k,12k)`$, the
two-use pair $`(10k,6k)`$ and $`15k\le H_1\le15k+3/2`$. Taking $k=G+2$
gives the stated gap since $`16k-(15k+3/2)=G+1/2`$. For instance
$`h=20`$ (modulus $`z^{20}+z^3+1`$) gives $`(50,30)`$, $`B=80`$ and a
certified gap of at least $7/2$, with product of alphabet sizes $2^{251}$.

**Unequal splits.** More generally take positive prefix and suffix widths
$`k_1,k_2`$ with $`w=k_1+k_2\le h`$, use $w$ in place of $2k$ in (2), and
project onto $d$ coordinates, $0<d<h$. The same code and (3) give the
exact sum $`B=(t+1)h+2w`$. The two forbidden configurations now cost
$`(t-1)(h-d)`$ and $`(t-1)d`$ in rank, respectively. Using these thresholds
in the definition of good pairs bounds the two projection sizes by
$`(t-1)2^{k_2}`$ and $`(t-1)2^{k_1}`$. With the **same** $`\mu=1/t`$ for
both labels, the indicator argument gives

```math
B-H_1\ge A-\log(t-1)-1-1/t,\quad
 A=\min\{k_1,k_2,(1-1/t)(h-d),(1-1/t)d\}.
```

Even ignoring the additive losses, this particular guarantee has
$`B/(B-A)\le16/15`$: indeed $`w\ge2A`$ and
$`12A\le 6(t-1)h/t\le(t+1)h`$ since $`(t-2)(t-3)\ge0`$. This bounds the
rank argument, not the actual ratio for all unbalanced channels.

### A modification with an exactly prescribed gap

The previous inequalities do not determine $`H_1`$ for the original
linear reads. The following modification makes both optima exact.
Use $t=2$, $`k=G+1\ge2`$, $h=4k$, $f=2h$, and $M=2^k$. Add one bit
$`T_{\ast}`$ to sender 1 and a flag $F$ and bit $V$ to sender 2. Put
$`g_s=k-1`$ on the all-ones prefix and $`g_s=k`$ on every other prefix.
Let $`Z_s`$ retain the first $`h+1-g_s`$ bits of $`(U,V)`$ and set the rest
to zero. Use the outputs

```math
\begin{aligned}
 Y_1&=(X,S,T\oplus R,T_*\oplus F),\\
 Y_2&=(S,R,F,D,Z),\\
 (D,Z)&=
 \begin{cases}
 (D_R,(U\oplus A_S,V\oplus L))&F=1,\\
 (0^h,Z_S)&F=0.
 \end{cases}
\end{aligned}
```

This is a single table of widths $`(18k+2,8k+2;12k+1,12k+2)`$.
Always using $F=1$ in the two-slot code sends the extra two bits
$`T_{\ast},V`$ per use since both labels are scheduled. Thus the rates are
$`(10k+1,6k+1)`$, with sum $B'=16k+2$.

At any length, $`H(S,R,F)`$ is subtracted at receiver 1 and added at
receiver 2. At receiver 2 retain $`H(D\mid S,R,F)`$ in the positive
entropy. The subtracted entropy given input 2 is at least this much
by independence; $Z$ costs at most $`n(h+1)`$ bits. Thus (3) still
gives the sum ceiling, now $nB'$.

For the single-letter comparison, at fixed $q$,

```math
\begin{aligned}
 B'-J&\ge\delta+\mathbb E[(1-F)g_S+F b_L(S,R)],\\
 B'-E&\ge\delta+\mathbb E[(1-F)g_S+F p_L(S,R)] .
\end{aligned}
```

Indeed the cancellation uses $`H(S,R,F\mid K_2)`$, and $F=0$ leaves
only $`h+1-g_S`$ output bits beyond the selectors and flag. At $F=1$
the subtraction at receiver 2 is $`H(D_r,A_s,L\mid K_1)`$ at fixed
indices. Retaining the negative read in $J$ leaves at least the
mean recovery cost $`b_L`$. For $E$ the extra $`H(L\mid K_1)`$ pays
for replacing $`H(X\mid K_1)`$ by $`H(X\mid K_1,L)`$, **without** the
one-bit loss in (5). Here $`f-H(X\mid K_1)`$ can be charged on the
active fraction alone, since it is nonnegative and the senders are
independent.

Let $`\mathcal G_l`$ comprise the selectors $s$ for which *some* $r$
has $`(p_l+b_l)/2<k`$. By the two-pivot comparison above,
$`|\mathcal G_l|\le M`$. Outside $`\mathcal G_l`$ the half-sum of the
charges is at least $`g_s`$ in either mode. For each label apply (1a)
with $`z_s=g_s{\bf1}_{s\notin\mathcal G_l}`$. We have

```math
\sum_s 2^{-z_s}\le \sum_s 2^{-g_s}+M(1-1/M)=(M+1)+(M-1)=2M .
```

The same $S$ law applies to both labels, even though $F$ may depend
on $S$. Thus $`B'-(J+E)/2\ge 2k-\log(2M)=k-1`$ at every $q$.

For equality, set $L=0$, let $X'$ be the constant polynomial equal
to the type-0 read at the zero prefix, and send all $`X,T,T_{\ast}`$.
Take $R=S$ and $F=1$ exactly on that prefix. There use all $`(U,V)`$;
elsewhere vary only the retained bits. The first decoder knows both
masks from $S$; the second gets the desired read whenever $F=1$.
This attains the count $`2^{h+1}\cdot 2M`$ for sender 2, since the
zero prefix supplies the full increment $`M(1-1/M)`$ above. Hence

```math
\log N_1^0=H_1=15k+3,\qquad
 \tfrac12\log N_2^0=H_2=C_\Sigma^0=C_\Sigma^{\max}=C_\Sigma^{\rm av}
 =16k+2,\qquad H_2-H_1=G.                                      \tag{8a}
```

### Removing the reverse link

Return to the unmodified polynomial reads with $t=2$, now $h=8k$,
$f=2h$ and projection width $h/2$. Delete $T$ from sender 1 and use

```math
Y_1=X,\qquad Y_2=(S,D_R,U\oplus A_S).
```

This is a deterministic Z channel. Its first output is a projection,
**not** a clean copy of input 1. The swap still sends $`(16k,10k)`$:
receiver 2 needs the other negative read but not its address.
Write $`B_Z=26k`$. At every length the information sum is at most

```math
H(X)+H(S)+2nh-H(A_S\mid S)\le n(B_Z+1).
```

Indeed the entropy subtracted at receiver 2 contains at least
$`H(A_S\mid S,R)=H(A_S\mid S)`$, and the rank $nh$ fibers given the
label word give $`H(A_S\mid S)\ge H(X)-n-n(f-h)`$. This is a bracket,
not an exact sum formula.

At fixed $q$, the negative address can itself convey information.
In $J$ use
$`H(D_R\mid S,K_1,K_2)\le 2k+H(D_R\mid S,R,K_1)`$; in $E$ allow
both read-width fields their full sizes. As in (4)--(5) this gives

```math
B_Z-J\ge\delta+\mathbb E b_L-2k,\qquad
 B_Z-E\ge\delta+\mathbb E p_L-H(L)
```

with the prices evaluated at $`(S,R)`$. Good pairs with $`p_l+b_l<h/2`$
project to at most $2^k$ selectors, so
$`\delta+\mathbb E(p_l+b_l)/4\ge k-1`$ for each label: the bad-pair
charge is at least $h/8=k$. Weight $J,E$ by $1/4,3/4$ and use
$`p_l\ge0`$. We obtain

```math
B_Z-H_1\ge k-1-(2k)/4-3/4=k/2-7/4.
```

In particular $k=2G+4$ suffices for a two-use code gain of at least
$G+1/4$. Hiding $R$ without charging for it would not prove this.

### Full support: coding over repeated pairs

In the balanced $t=2,h=4k$ family of (2), independently at each use
replace the joint output by an independent uniform pair with probability
$`\beta=1/64`$. This is output processing at each receiver, so every HK
packing information can only decrease. Hence $`H_1\le15k+3/2`$ on the
new table. Every output word is possible under every message pair, so
$`C_\Sigma^0=0`$. The following two **different** gains still hold:

```math
H_2-H_1\ge 21k/32-7/4,\qquad C_\Sigma^{\max}-H_1\ge 5k/16-11/4 .
```

For the first, use the uniform private law of the swap. In each slot
$X,S$ (total $10k$ bits) are directly readable at their respective
receivers unless that slot is replaced. Both $T,U$ (total $6k$ bits)
are recovered if neither slot is replaced. Describe the two flags at
each receiver, then the missing own fields. The sum of the two conditional
message entropies divided by two is at most

```math
2h_2(\beta)+10k\beta+6k[1-(1-\beta)^2]<1/4+11k/32 .
```

Subtract this loss from $16k$ to lower bound $`H_2`$. This is an
average-error inner bound, not a claim about maximal error for HK.

For the second, use $n$ successive pairs of slots. Give each of the
four free fields in each of the two slot positions its own outer code
across pairs. For a field of width $w$, greedy Hamming packing [G52]
with distance $`\lfloor nx\rfloor+1`$ gives log size at least
$`n[(1-x)w-h_2(x)]`$. Indeed each deletion ball has at most $2^{nxw}$
fillings per support and at most $`2^{nh_2(x)}`$ supports, by the
Bernoulli $x$ probabilities of words of weight at most $nx$ for $x<1/2$.
Use $x=1/32$ for $X,S$ and $x=1/16$ for $T,U$. Given any messages,
the tentative direct symbol is wrong with probability
$`\beta(1-2^{-w})<1/64`$; a tentative unmasked symbol is wrong with
probability at most $`1-(1-\beta)^2=127/4096<1/32`$. For each field the
errors are independent across pairs, with means strictly below $x/2$
uniformly in the messages at fixed $k$. By the variance bound and a
union bound, with probability tending uniformly to one every code has
at most $nx/2$ errors and nearest-word decoding succeeds. The sum loss
per physical use is at most

```math
10k/32+6k/16+2h_2(1/32)+2h_2(1/16)<11k/16+5/4 .
```

This proves the maximal-error assertion separately. The entropy bounds
$`h_2(1/d)<b`$ for $`(d,b)=(64,1/8),(32,1/4),(16,3/8)`$ follow by
$`(d-1)^{d-1}>d^d/2^{db}`$.

## 5. A larger two-use ratio with just one evaluation to copy

Let $`m\ge1`$ and write $`P((x,y),s)=x+\alpha_s y`$ over
$`\mathbb F_{2^{2m}}`$, with distinct points for the $m$-bit selectors.
Sender 1 chooses a tagged input: either $`(0,W,X',T)`$ with $W,T$ of
widths $3m,m$ and $X'$ a pair of field elements, or $`(1,X)`$ with $X$
such a pair. Sender 2 always supplies $`(S,U)`$ of widths $m,2m$.
The tag $L$ is part of **both** outputs:

```math
\begin{array}{c|cc}
 L&Y_1&Y_2\\ \hline
 0&(0,W,T\oplus S)&(0,S,P(X',S))\\
 1&(1,X,S)&(1,S,U\oplus P(X,S)).
\end{array}                                                       \tag{9}
```

Put $N=2^m$ and $`\kappa=1+N^{-1}-N^{-2}`$. For this table we claim

```math
\begin{aligned}
 H_1&=5m+1+\tfrac12\log\kappa,\\
 N_1^0&=N^5+N^4,\qquad N_2^0=2N^{11}+N^7,\\
 \tfrac12\log N_2^0&\le C_\Sigma^0=C_\Sigma^{\max}
                  \le C_\Sigma^{\rm av}\le 11m/2+1 .
 \end{aligned}                                                   \tag{10}
```

In particular, $`\log N_1^0`$ and $`H_1`$ are **different** quantities.

### Exact single-letter HK sum

At fixed $q$ write $`J_l,E_l`$ for the
rows conditioned also on $L=l$, omitting the fixed tag. The two users
remain independent in each branch. The tag contributes exactly $`H(L)`$
to each sum row: in $J$ only the first term contributes, and in $E$
the contributions are $`H(L\mid K_1)`$ and $`I(K_1;L)`$. Thus

```math
(1-\mu)J+\mu E=H(L)+\mathbb E_L[(1-\mu)J_L+\mu E_L].
```

In branch 0, both first terms are at most $`4m-H(S\mid K_2)`$.
In the second term of $`J_0`$, the read conveys nothing more about input
2 given $`S,K_1,K_2`$, so that term is $`H(S\mid K_2)`$; for $`E_0`$ allow
an extra $2m$. Hence $`J_0\le4m`$, $`E_0\le6m`$.

Use the common weight

```math
\mu=\tfrac12+\frac{\log\kappa}{4m}\in(1/2,1).
```

The branch-0 bound is $`4m+2m\mu=5m+\tfrac12\log\kappa`$.
In branch 1 let $`b_s=H(P(X,s)\mid K_1)`$ and
$`a=4m-H(X\mid K_1)`$, with all these entropies conditional on the branch.
The first terms are $`H(X)+H(S)-H(S\mid K_2)`$ and
$`H(X\mid K_1)+H(S)-H(S\mid K_2)`$. Both second terms are at most
$`H(S\mid K_2)+2m-\mathbb E b_S`$. Therefore

```math
(1-\mu)J_1+\mu E_1\le6m+H(S)-\mathbb E z_S,\qquad z_s=\mu a+b_s .
```

One evaluation has fibers of size $2^{2m}$, so $`a+b_s\ge2m`$ and
$`z_s\ge2m\mu`$. Two distinct evaluations determine $X$, so

```math
z_s+z_{s'}\ge4m+(2\mu-1)a\qquad(s\ne s').
```

If all prices are at least $2m$, then $`\sum_s2^{-z_s}\le 2^{-m}`$.
Otherwise write the minimum as $`2m-(1-\mu)v`$, where
$`0<v\le2m`$. The single-evaluation inequality gives $`a\ge v`$;
the pair inequality then forces every other price to be at least
$`2m+\mu v`$. By convexity in $v$ the following bound is largest at
one of $0,2m$:

```math
\sum_s 2^{-z_s}\le 2^{-2m}\big[2^{(1-\mu)v}+(N-1)2^{-\mu v}\big]
 \le\max\{2^{-m},\kappa 2^{-2m\mu}\}=2^{-m}\sqrt\kappa .
```

By (1a) branch 1 has the same ceiling as branch 0. Paying at most one
tag bit and using (1) proves the stated upper bound.

**Attaining the bound inside HK.** Fix a selector $`s_{\ast}`$. Take a fair
tag. At tag 0 choose independent uniform $W,T,V$ with $V$ a field
element and put $`X'=(V,0)`$. At tag 1 choose uniform $X$ and put
$`V=P(X,s_{\ast})`$. Set $`K_1=(L,V)`$. Independently choose $S$ with weights
$N^2$ at $`s_{\ast}`$ and one at each other selector, $`K_2=S`$ and $U$
independent uniform. Write $`p=\Pr(S=s_{\ast})=1/\kappa`$ and $`\eta=H(S)`$.
For the packing bounds in Section 1 the values are

```math
\begin{array}{c|cccc}
 i & a_i & d_i & e_i & g_i\\ \hline
 1 & 3m & 1+4m & 3m+\eta/2 & 1+4m+\eta/2\\
 2 & mp & \eta+mp & 1+m+mp & 1+m+\eta+mp .
 \end{array}
```

Indeed at tag 1 the conditional read given $V$ is known at $`s_{\ast}`$
and uniform elsewhere by two-point interpolation. At tag 0 the
negative read is exactly $V$. At receiver 1, given $S$ the clean
data have $4m$ bits in either branch, reduced to $2m$ at tag 1
given $V$; without $S$ in the conditioning, only tag 1 adds $`\eta`$
to the output entropy. The split
$`(u_1,v_1,u_2,v_2)=(3m,1+m,mp,\eta/2)`$ meets all eight bounds.
Since $`\eta+2mp=\log(N^2+N-1)`$, its sum attains (10).

The selector entropy matters even in one branch. Restrict this law
to tag 1: then $`J_1=4m+\eta+2mp`$ and $`E_1=2m+\eta+2mp`$, so
$`(J_1+E_1)/2=5m+\log\kappa>5m`$. A half-weight branch ceiling of
$5m$ would therefore be false.

### All-length upper bound

Condition on a tag word with $`a_0`$ zeros and
$`a_1`$ ones. This preserves user independence; the tag word costs at
most $n$ bits at receiver 1 and zero at receiver 2 in the sum of own
informations. Use subscripts 0 and 1 for the corresponding subwords,
$`D=P(X'_0,S_0)`$, $`A=P(X_1,S_1)`$, and $`S=(S_0,S_1)`$. Conditional on
this pattern, the two informations sum to at most

```math
4ma_0+H(X_1)+ma_1+2ma_1-H(A\mid D,S).
```

Indeed the first output costs at most $`4ma_0+H(X_1)+ma_1`$ minus
$`H(S)`$, since the first input turns its masks into the missing selectors.
For the second receiver the output entropy is at most
$`H(S)+H(D\mid S)+2ma_1`$ and the conditional entropy given its own
input is $`H(D,A\mid S)`$, by independence of the two senders.
Dropping the last subtraction gives $`4ma_0+7ma_1`$. Alternatively,
$`H(A\mid D,S)\ge H(X_1)-2ma_1-2ma_0`$ by the positive fibers, independence
of $S$ and the width of $D$. This gives $`6ma_0+5ma_1`$. Weight the two
bounds by $1/4,3/4$ to get $11mn/2$ for every pattern. Averaging and
applying Fano gives the upper endpoint in (10).

### Exact zero-error products

Restrict a code to the first messages having one specified tag word,
keeping the same second book. The conditional bounds above apply with
**no** tag overhead. For length one this gives at most $N^4$ message
pairs at tag 0 and $N^5$ at tag 1. Both are attained together: send
all $S$ with $U$ fixed; vary $W$ alone at tag 0 and all $X$ at tag 1.

For length two repeat $`(S,U)`$ in both slots. Use all three first-book
patterns below, which the receivers can distinguish:

* For $01$ or $10$ choose $W,T,X$ freely and set $X'=X$ in the
  zero-tag slot. Receiver 1 learns $S$ in the one-tag slot to unmask
  $T$; receiver 2 learns $`P(X,S)`$ in the zero-tag slot to unmask $U$.
* For $11$ fix the first table to zero and vary the second. The
  first slot reveals $U$.

This yields $`(2N^8+N^4)N^3`$ pairs. In particular the fixed pattern
$01$ alone sends $11m$ bits in two uses.

For the converse write $`B_{ij}`$ for the first-book size on pattern
$ij$ and $`M_2`$ for the second-book size. Each $`B_{ij}\le N^8`$ by
fixing the second input and counting first outputs. Also
$`B_{11}M_2\le N^{10}`$ by the all-ones conditional bound. If $00$
is used then the selectors alone must identify the second message,
so $`M_2\le N^2`$ and the total is at most $`4N^{10}\le 2N^{11}`$.
If either mixed pattern is absent and $00$ is absent, the other
mixed pattern contributes at most $N^{11}$ by the conditional bound,
so again we are done.

Suppose now both mixed patterns occur and $00$ does not. Make a
bipartite graph of selector pairs $`(s_1,s_2)`$ appearing in the second
book, with edge multiplicities $`r_{s_1s_2}`$ equal to the number of
messages there. At each edge **each** payload coordinate must separately
distinguish its messages, by the two mixed patterns. Thus $`r_{s_1s_2}\le N^2`$. Write$`d_j`$ for the maximum number of distinct neighbors of a
selector at slot $j$. For the mixed pattern with tag 1 at $j$, write
$`B^{(j)}`$ for its size. Then

```math
M_2\le d_j N^3,\qquad B^{(j)}\le N^8/d_j .
```

For the second bound, hold a maximizing slot $j$ selector fixed. Each
first message produces $`d_j`$ distinct masked outputs in the other
slot, and these sets of first outputs must be disjoint.

If $`d_j\ge2`$ then $`B^{(j)}M_2\le 3N^{11}/4`$. Indeed, call an edge
heavy if its multiplicity exceeds $N^2/2$. If two heavy edges share
the selector at the zero-tag slot, then on this first book their two
positive reads are functions of the **same** negative read. Otherwise
two different masks for a fixed negative read would give intersecting
translates of a set of more than half the payload alphabet. The two
positive reads determine $X$; hence $X$ has at most $N^2$ values, not
$N^4$. This improves $`B^{(j)}\le N^6/d_j`$. If there are no such edges
then at most $N$ edges are heavy, so $`M_2\le (d_j+1)N^3/2`$, also
sufficient. Thus when both degrees exceed one the mixed contributions
total at most $3N^{11}/2$. When just one exceeds one the same total
bound follows from $`M_2\le N^3`$. Adding the $11$ contribution gives
at most $2N^{11}$.

It remains that the graph is a matching. If $`M_2\le N^3-N^2/2`$,
then $`2N^8 M_2+N^{10}\le2N^{11}`$. Otherwise all $N$ edges occur and
are heavy. At an edge of multiplicity $r$, the two reads of the
first book on $11$ take at most $N^4/r$ joint values: their translates
by the $r$ payload pairs are disjoint. Two different edges give two
different evaluation points in **each** slot, hence determine both
tables. Thus $`B_{11}<4N^4`$. If $`M_2<N^3`$, losing at least one second
message costs at least $2N^8$ from the mixed upper bound, enough
to pay for $4N^7$ pairs. If $`M_2=N^3`$, each $r=N^2$ and the same
argument gives $`B_{11}\le N^4`$. This proves optimality in (10).

In consequence $`H_2`$ and the three operational sums lie between
$`11m/2+\tfrac12\log(2+N^{-4})`$ and $11m/2+1$. The two-use
zero-error rate itself beats $`H_1`$ by exactly

```math
\tfrac12\log\frac{N(2+N^{-4})}{4\kappa},
```

positive exactly for $`m\ge2`$ since $`1<\kappa\le5/4`$. The ratios of
that rate, $`H_2`$ and each operational sum to $`H_1`$ all tend to $11/10$.
Already at $m=4$ the code ratio exceeds $16/15$: its numerator is
greater than $22+1/2$ while its denominator is less than $21+1/16$
by $`\kappa<17/16`$ and $`17^8<2\cdot16^8`$.

## 6. What is new, and what is not

Two-letter improvement over the **region** is prior work. In [NXY] link
2 is clean ($`Y_2=X_2`$); Proposition 2 proves HK optimal for the ordinary
sum on that class, while the Appendix reports a gain for $`2R_1+R_2`$
((18) and the ensuing construction). We do not use its numerical
comparison as a bound here. See also [AC, p. 255, Remark 1] for an
earlier discussion of a noiseless component. The earlier search for an
ordinary sum gain is discussed in [NXY, note 1]; see [LNX] on very weak
interference. For one-sided and mixed regimes see [LG], [ZC12], [F13],
[ZC14]. The one-sided table in Section 4 is not clean even after
interchanging users. Nor does it obey the input invariance of [LG]:
fix $L=0,X'=0$, take $`X=(0,y)`$ and vary $y$ uniformly. With the second input fixed,
the second output entropy is zero for a zero prefix and $h$ otherwise
under zero extension. [GNZ] proves HK optimality on two classes;
see [GNZ26] for a general outer bound via two auxiliary receivers.
The perturbation theorem [QFCWD] concerns neighborhoods of regular
interference-free product laws, not all strictly positive tables.
On the binary deterministic AND--OR channel studied in
[EO], [NY] beats time division **using** HK. Here the comparator is the
optimized classical [HK], [CMGE] region itself, not just time division,
private signaling, or a particular input family. We make no comparison
with every proposed modification of HK; see also [KOP], [MHR].

The contributions here are the explicit deterministic maps, zero-error
codes, matching converses where stated, and distribution-independent
**sum** separations. They do not require a hardness assumption. The maps
are linear in their tables at fixed selectors, not jointly linear channels.
For example in the 13-bit channel fix $L=0,X',T$ and vary only $`x_3`$.
The two first inputs collide at receiver 2 for prefix 0 but separate for
prefix 1. Thus no statistic of input 1 recoverable from input 2 and
output 2 can also determine that output with input 2, as required in
[EGC]. Varying $T$ alone gives
$`I(\Xi_1;Y_1\mid\Xi_2)>0=I(\Xi_1;Y_2\mid\Xi_2)`$, violating the discrete
strong-interference condition of [CEG]; varying $U$ alone gives the
reverse-user obstruction. See also [S78]. The Gaussian results [C75],
[S81], [ETW] and the deterministic approximation in [BT] have different
models. In [NN] temporal correlation does not enlarge the Gaussian-input
HK region of the Gaussian IC. Separability across
parallel Gaussian subchannels [CJ], [CC] is distinct from comparing two
uses of **one** finite law with its single-letter HK sum. Our results
are achievable rates and sum converses, not capacity estimators, a
universal approximation ratio or an exact capacity **region**.

The proofs are analytic. A finite integer/rational replay can check the
code, ranks, counting and constants; it is not an optimization over
probability laws or a Lean 4 formalization.

### References

* [G52] E. N. Gilbert, [A comparison of signalling alphabets](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x), Bell Syst. Tech. J. 31(3), 504--522, 1952.
* [Sh] C. E. Shannon, [The zero error capacity of a noisy channel](https://doi.org/10.1109/TIT.1956.1056798), IRE Trans. Inf. Theory 2(3), 8--19, 1956.
* [RS] I. S. Reed and G. Solomon, [Polynomial codes over certain finite fields](https://doi.org/10.1137/0108018), J. Soc. Indust. Appl. Math. 8(2), 300--304, 1960.
* [C75] A. B. Carleial, [A case where interference does not reduce capacity](https://doi.org/10.1109/TIT.1975.1055432), IEEE Trans. Inf. Theory 21(5), 569--570, 1975.
* [S77] H. Sato, [Two-user communication channels](https://doi.org/10.1109/TIT.1977.1055710), IEEE Trans. Inf. Theory 23(3), 295--304, 1977.
* [C78] A. B. Carleial, [Interference channels](https://doi.org/10.1109/TIT.1978.1055812), IEEE Trans. Inf. Theory 24(1), 60--70, 1978.
* [S78] H. Sato, [On the capacity region of a discrete two-user channel for strong interference](https://doi.org/10.1109/TIT.1978.1055884), IEEE Trans. Inf. Theory 24(3), 377--379, 1978.
* [D78] G. Dueck, [Maximal error capacity regions are smaller than average error capacity regions for multi-user channels](https://jglobal.jst.go.jp/en/detail?JGLOBAL_ID=201002086020284379), Problems of Control and Information Theory 7(1), 11--19, 1978.
* [HK] T. S. Han and K. Kobayashi, [A new achievable rate region for the interference channel](https://doi.org/10.1109/TIT.1981.1056307), IEEE Trans. Inf. Theory 27(1), 49--60, 1981.
* [S81] H. Sato, [The capacity of the Gaussian interference channel under strong interference](https://doi.org/10.1109/TIT.1981.1056416), IEEE Trans. Inf. Theory 27(6), 786--788, 1981.
* [EGC] A. El Gamal and M. Costa, [The capacity region of a class of deterministic interference channels](https://doi.org/10.1109/TIT.1982.1056466), IEEE Trans. Inf. Theory 28(2), 343--346, 1982.
* [CEG] M. Costa and A. El Gamal, [The capacity region of the discrete memoryless interference channel with strong interference](https://doi.org/10.1109/TIT.1987.1057340), IEEE Trans. Inf. Theory 33(5), 710--711, 1987.
* [AC] R. Ahlswede and N. Cai, [Codes with the identifiable parent property and the multiple-access channel](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/189.pdf), in *General Theory of Information Transfer and Combinatorics*, LNCS 4123, Springer, 249--257, 2006.
* [CT] T. M. Cover and J. A. Thomas, [Elements of Information Theory](https://doi.org/10.1002/047174882X), 2nd ed., Wiley, 2006 (print), ch. 2.
* [BT] G. Bresler and D. Tse, [The two-user Gaussian interference channel: a deterministic view](https://doi.org/10.1002/ett.1287), Eur. Trans. Telecommun. 19(4), 333--354, 2008.
* [CMGE] H.-F. Chong, M. Motani, H. K. Garg and H. El Gamal, [On the Han--Kobayashi region for the interference channel](https://doi.org/10.1109/TIT.2008.924720), IEEE Trans. Inf. Theory 54(7), 3188--3195, 2008.
* [ETW] R. H. Etkin, D. N. C. Tse and H. Wang, [Gaussian interference channel capacity to within one bit](https://doi.org/10.1109/TIT.2008.2006447), IEEE Trans. Inf. Theory 54(12), 5534--5562, 2008.
* [CJ] V. R. Cadambe and S. A. Jafar, [Parallel Gaussian interference channels are not always separable](https://doi.org/10.1109/TIT.2009.2025530), IEEE Trans. Inf. Theory 55(9), 3983--3990, 2009.
* [CC] S. W. Choi and S.-Y. Chung, [On the separability of parallel Gaussian interference channels](https://doi.org/10.1109/ISIT.2009.5205979), IEEE ISIT, 2592--2596, 2009.
* [LG] N. Liu and A. J. Goldsmith, [Capacity regions and bounds for a class of Z-interference channels](https://doi.org/10.1109/TIT.2009.2030490), IEEE Trans. Inf. Theory 55(11), 4986--4994, 2009.
* [EO] R. H. Etkin and E. Ordentlich, [Analysis of deterministic binary interference channels via a general outer bound](https://doi.org/10.1109/TIT.2011.2119210), IEEE Trans. Inf. Theory 57(5), 2597--2604, 2011.
* [EK] A. El Gamal and Y.-H. Kim, [Network Information Theory](https://doi.org/10.1017/CBO9781139030687), Cambridge University Press, 2011, ch. 6.
* [ZC12] F. Zhu and B. Chen, [On the sum capacity of the discrete memoryless interference channel with one-sided weak interference and mixed interference](https://doi.org/10.1109/ISIT.2012.6283916), IEEE ISIT, 2271--2275, 2012.
* [F13] R. K. Farsani, [Fundamental limits of communications in interference networks--Part I: Basic structures](https://arxiv.org/abs/1207.3018v2), arXiv:1207.3018v2, 2013.
* [LVLE] I. Levi, D. Vilenchik, M. Langberg and M. Effros, [Zero vs. $`\varepsilon`$ error in interference channels](https://doi.org/10.1109/ITW.2013.6691281), IEEE ITW, 1--5, 2013.
* [Cai] N. Cai, [The maximum error probability criterion, random encoder, and feedback, in multiple input channels](https://doi.org/10.3390/e16031211), Entropy 16(3), 1211--1242, 2014.
* [ZC14] F. Zhu and B. Chen, [Capacity bounds and sum rate capacities of a class of discrete memoryless interference channels](https://doi.org/10.1109/TIT.2014.2322872), IEEE Trans. Inf. Theory 60(7), 3763--3772, 2014.
* [LNX] S. Liu, C. Nair and L. Xia, [Interference channels with very weak interference](https://doi.org/10.1109/ISIT.2014.6874989), IEEE ISIT, 1031--1035, 2014.
* [NXY] C. Nair, L. Xia and M. Yazdanpanah, [Sub-optimality of Han--Kobayashi achievable region for interference channels](https://doi.org/10.1109/ISIT.2015.7282889), IEEE ISIT, 2416--2420, 2015. Numbering: [arXiv:1502.02589v1](https://arxiv.org/abs/1502.02589v1).
* [KOP] R. Kolte, A. Ozgur and H. Permuter, [Multicoding schemes for interference channels](https://doi.org/10.1109/TIT.2016.2593641), IEEE Trans. Inf. Theory 62(9), 4936--4952, 2016.
* [NN] C. Nair and D. Ng, [Invariance of the Han--Kobayashi region with respect to temporally-correlated Gaussian inputs](https://doi.org/10.1109/TIT.2018.2837914), IEEE Trans. Inf. Theory 65(3), 1372--1374, 2019.
* [NY] C. Nair and M. Yazdanpanah, [On the AND-OR interference channel and the sandglass conjecture](https://doi.org/10.1109/ISIT44484.2020.9174073), IEEE ISIT, 1540--1545, 2020.
* [GNZ] A. Gohari, C. Nair and J. Zhao, [On the capacity region of some classes of interference channels](https://doi.org/10.1109/ISIT57864.2024.10619605), IEEE ISIT, 3136--3141, 2024.
* [MHR] M. Monemizadeh, G. Abed Hodtani and S. Rini, [On the multicoding schemes for the interference channel: An interference-dependent HK region](https://doi.org/10.1109/LWC.2025.3572011), IEEE Wireless Commun. Lett. 14(8), 2436--2440, 2025.
* [GNZ26] A. Gohari, C. Nair and J. Zhao, [A new outer bound for the discrete memoryless two-user interference channel](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/INT-OB-ITA-26.pdf), Information Theory and Applications Workshop, 2026.
* [QFCWD] X. Qu, L. Fan, J. Chen, J. Wang and Z. Dong, [Local stability of treating interference as noise: An explicit sum-capacity guarantee](https://arxiv.org/abs/2611.35489v2), arXiv:2611.35489v2, 2026.
