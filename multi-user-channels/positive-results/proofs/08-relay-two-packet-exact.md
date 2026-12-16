# A strictly causal relay: three bits without decoding the relay word

The relay learns **nothing about the message**. It sees two fresh random
packets. By sending both one use later it lets the source select, through the
channel itself, the packet that the destination needs. For two-bit packets the
result is

```math
C_0=C=C_{\rm cut}=3,\qquad
C_{\rm DF}=0,\qquad C_{\rm dir}=C_{\rm PDF}=2,\qquad
C_{\rm CF}=\log 6 < \sup_{k\ge1} F_k/k=\tfrac12\log 40<3.
```

The optimal zero-error code carries **$3n-1$ bits in $n$ uses**, and the
same count determines the best average success for every message set.
Here DF means **full** decode-forward, PDF means partial decode-forward,
and $`C_{\rm CF}=F_1`$. The number $`F_k`$ evaluates the compress-forward (CF)
inner bound on **one parallel $k$-copy letter**, not a general $k$-step
relay strategy. All logarithms are base two except $`\ln`$. The capacities, exact
finite optima and evaluated inner bounds below are channel-specific results.
The relay model, cut, coding bounds, and the idea of forwarding past state
are classical [M, CE, EK, LS, LSY, MAC]. No hardness hypothesis, numerical
optimization or assumption that all codes are compression codes is used.

## 1. Channel, code and sharp finite law

In the discrete memoryless relay model [M, CE, GN], a uniform message $M$ in a
set of size $K$ determines $W^n$ without feedback. At time $i$ the relay
sends $`T_i=f_i(X^{i-1})`$. The destination estimates $M$ from $Y^n$ alone.
Use $`\mathcal P=\{0,1\}^2`$, and write a packet pair with slots $0,1$:

```math
\begin{gathered}
 W=(S,R,U)\in\{0,1\}^2\times\mathcal P,\qquad T=(T_0,T_1)\in\mathcal P^2,\\
 X=(X_0,X_1)\sim{\rm Unif}(\mathcal P^2),\qquad
 Y=(S,D,Z)=(S,T_R,U\oplus X_S).
\end{gathered}\tag{1}
```

In (1) subscripts denote slots; for a sequence $`X_i,T_i`$ denote the
whole pairs at time $i$, with slots $`X_{ia},T_{ia}`$. Each use draws $X$
independently of the inputs and past and gives it to the relay.
Thus the joint row has mass $1/16$ at each $`(x,y)`$ obeying
(1), zero elsewhere. The four alphabet sizes in order $W,T,X,Y$ are
$16,16,16,32$. Equivalently, $X$ is an i.i.d. state available strictly
causally only to the relay, without conferencing [LSY]. The two outputs
are **not** conditionally independent: $`H(Y\mid W,T)=2`$ but
$`H(Y\mid W,T,X)=0`$. Nor does the relay have a dedicated pipe: the
source chooses which slot is read.

**Theorem 1.** For every $`n,K\ge1`$, the largest zero-error message count and
the optimal uniform-message **average** success are

```math
N_n=2^{3n-1},\qquad
 P_{\rm c}^*(n,K)=\min\{1,N_n/K\}.
 \tag{2}
```

**Construction.** Identify packets with $0,1,2,3$ in binary. Put
$`T_1=(0,1)`$ at time one. Use $S^n$, $`R_1`$ and $`U_1,\ldots,U_{n-1}`$ freely;
set $`U_n=0`$. For $`1\le i<n`$ set

```math
T_{i+1}=X_i,\qquad R_{i+1}=S_i.
```

The source repeats its own selector, not the relay observation. The
destination sees $S^n$, reads $`R_1=D_1`$, and computes
$`U_i=Z_i\oplus D_{i+1}`$. This works on **every** tape, including at $n=1$
when there is no payload. There are $`n+1+2(n-1)=3n-1`$ free bits. Fixing the
first read would unnecessarily lose one bit. The encoder and decoder take
linear time and the relay stores just one pair.

**Converse.** Fix all independent code coins, not the channel randomness.
Strict causality fixes the initial pair, so $`D_1`$ takes at most two values.
There are at most $`2^n\cdot2\cdot4^{n-1}\cdot4^n=2^{5n-1}`$ candidate
outputs. At a fixed message the selected packets are independent uniform;
thus $Z^n$ alone is uniform and every complete output has conditional mass
at most $4^{-n}$. This does *not* require $Z^n$ to be independent of $D^n$
or $T^n$. For each output a decoder can collect at most its largest
likelihood, attained by a maximum-likelihood decision for uniform messages.
Thus, writing $`\hat m`$ for the fixed decoder,

```math
K P_{\rm c}=\sum_{y^n} P(y^n\mid M=\hat m(y^n))
             \le \sum_{y^n}\max_m P(y^n\mid M=m)
             \le 2^{5n-1}4^{-n}=N_n.
```

The peak sum is classical (compare the normalizing sum in [Stk] and
its logarithm as order-infinity information in [Sib, IWK]).
Average over any code coins. Below $`N_n`$ restrict the code; above it assign
the extra messages arbitrary source words and keep the old decoder. Encoders
need not be injective. This proves (2); it does **not** claim this last
construction equalizes success across messages or optimizes worst-message
success.

Consequently $`K^{\ast}(n,\epsilon)=\lfloor N_n/(1-\epsilon)\rfloor`$ for average
error at most $`0\le\epsilon<1`$. At $K=2^{3n}$ success is exactly $1/2$;
more generally $`-\log P_{\rm c}^{\ast}=(\log K-3n+1)_+`$, where
$`x_+=\max(x,0)`$. The zero-error supremum [S] and
the vanishing-average- and vanishing-maximal-error capacities all equal
three, approached by the same explicit codes. No finite zero-error block
attains rate three.

**Delay, alphabet and parallelism.** More generally let $`\mathcal P`$ be
a group of size $`Q\ge2`$, $`h=\log Q`$, and replace the mask by $`U X_S`$
in group notation. For background on relay encoding delays see [EHM].
Here impose $`1\le d\le n`$: only the tape through $`(i-d)_+`$ is available
at time $i$. The sharp count in (2) becomes

```math
N_{n,d}=2^{n+d}Q^{n-d}=2^{n(1+h)-d(h-1)}.
 \tag{3}
```

The first $d$ reads have at most two values each, the rest at most $Q$;
each likelihood is at most $Q^{-n}$. Send distinct tags in each initial
pair, use the first $d$ read choices freely, forward $`T_{i+d}=X_i`$, set
$`R_{i+d}=S_i`$ and fix the last $d$ payloads. Right cancellation decodes all
other payloads. Thus $`C_0=C=\log(2Q)`$ for fixed delay. On $k$ parallel
copies with a common clock, the same support bound multiplies across lanes
even for joint policies, and independent lane codes attain $`N_{n,d}^k`$.
At $Q=4,d=1$ this gives $`k(3n-1)`$ bits in $n$ vector uses, not the
$3kn-1$ bits of $kn$ sequential uses.

## 2. Exactly which single-letter bounds?

Write $`H_2`$ for binary entropy. The cut-set bound [CE, EGN] maximizes
$`\min\{I(W;X,Y\mid T),I(W,T;Y)\}`$ over **joint** input laws. With $Q=4$,
the destination cut is
$`I(W,T;Y)=H(S,D)\le3`$ since the fresh mask is uniform given the inputs.
Use uniform $W$ and independent $T$ uniform on the twelve ordered distinct
pairs. Then $`(S,D)`$ is uniform, and $`I(W;X,Y\mid T)=4`$ since $T,X,Y$
determine $W$. Hence the maximum of the minimum of the two cuts is three.
For general $`Q\ge2`$ the same input prescription gives source and
destination cuts $`\log(4Q)`$ and $`\log(2Q)`$, the latter again the ceiling.
Return to $Q=4$.
Replacing the source cut by $`I(W;X\mid T)`$ gives **full** decode-forward
(DF), zero for every joint input law. In partial DF [CE, EGN] the first
term becomes $`I(L;X\mid T)+I(W;Y\mid L,T)`$ for an auxiliary $L$ chosen
with the inputs. The first summand vanishes and the second is bounded by
the two selector bits. Fixed distinct relay slots and fair independent
selectors attain two directly. These values scale by $k$ on parallel
letters by the same bounds and product witnesses.

**CF convention.** For $k$ independent copies treated as one letter,
suppress vector superscripts. Define

```math
\begin{aligned}
 A&=I(W;Y,V\mid T),\\
 B&=I(W,T;Y)-I(X;V\mid W,T,Y),\\
 F_k&=\max_{P_W P_T P_{V\mid X,T}}\min(A,B).
\end{aligned}\tag{4}
```

The two input **vectors** are independent; each may have any internal
dependence. $V$ is any finite randomized description of the entire fresh
vector given the relay input. There is no outside time-sharing variable in
(4). This is the classical achievable lower bound [CE, EMZ, NNC, EK];
see [NNC, (1)-(2)] and [EGN, (9)-(11)]. Its evaluation, not its
achievability theorem, is at issue. Put

```math
c=I(X;V\mid T),\qquad g=I(V;Y\mid T),\qquad
 \ell=I(T;Y),\qquad d_0=H(D\mid S,T).
```

By $`V-(X,T)-(W,Y)`$, $`B-A=\ell+g-c`$ and
$`c-g=I(X;V\mid T,Y)`$. Equivalently maximize $A$ under $`c\le\ell+g`$:
if violated, keep $V$ independently with probability $`\ell/(c-g)`$ and
otherwise declare a marked erasure. The entries then coincide, and $B$
has not decreased since its penalty scales by the retention probability.
The subtraction of $g$ accounts for decoder side information [WZ, CE].
The stronger condition $`c\le\ell`$ is **not** this equivalence.

For each selector vector $s$ let $`X_s=(X_{i,s_i})_i`$. The mask is uniform
independent of $`(W,T)`$, not necessarily of $V$. As $`(X,V)`$ is independent
of $W$ given $T$ and $W$ is independent of $T$, we have

```math
\begin{aligned}
 d_0&\le k,\qquad \ell=H(D\mid S)-d_0\le kh-d_0,\\
 A&=H(S)+d_0-g+\mathbb E_s I(X_s;V\mid T).
\end{aligned}\tag{5}
```

Indeed $`H(Y\mid T)=H(S)+d_0+kh`$, $`I(W;V\mid T)=0`$, and
$`H(Y\mid W,T,V)=\mathbb E_s H(X_s\mid T,V)`$.

**One letter, including nonbinary packets.** Let $`p=\max_a P(S=a)`$
and $`b_a=I(X_a;V\mid T)`$. Independence gives
$`b_0+b_1=c-I(X_0;X_1\mid V,T)\le c`$. Thus under $`c\le\ell+g`$,

```math
\begin{aligned}
 A&\le H_2(p)+d_0-g+p(h-d_0+g)\\
  &\le H_2(p)+1+p(h-1)\le\log(Q+2).
\end{aligned}
```

The last slack is binary relative entropy to $`(Q/(Q+2),2/(Q+2))`$.
Use this selector law, independent fair $R$, uniform $U$, and independent
uniform ordered distinct slots for $T$. Describe the index of $`X_0`$ plus
an independent fair bit modulo $Q$ (only the indexing is cyclic). The
posterior of $`X_0`$ is uniform on two choices; $`d_0=1`$, $`c=\ell=h-1`$,
$g=0$, $`b_0=c`$, $`b_1=0`$. This proves $`F_1=\log(Q+2)`$. At $Q=4$ simply
send one bit of $`X_0`$, with $`P(S=0)=2/3`$, to attain $`\log 6`$.
For either strict budget the first inequality using $pc$ is strict.
Putting mass $`\delta>0`$ uniformly on diagonal relay pairs and the rest
uniformly on distinct pairs increases $`\ell`$ by $`\delta`$, decreases
$`d_0`$ and $A$ by $`\delta`$, and leaves $c,g$ unchanged. Thus the strict
supremum is the same for every $Q$, including $Q=2$.

For an example where the side information matters, take $Q=4$, $U=0$,
$`(S,R)`$ uniform on $00,01,10$, and $`T=(j,j\oplus1)`$ for uniform independent
$j$. Report the low bit of $`X_0`$ and the XOR of the high bits of both
packets. Then $c=2$, $`d_0=2/3`$, $`\ell=4/3`$. Given $S$, $Z$ discloses
the selected packet, worth one description bit for $S=0$ and none for
$S=1$. Moreover $T,Y$ determine $`(S,R)`$. Thus $g=2/3$, $`c=\ell+g>\ell`$,
and $`A=B=\log3`$. Omitting $g$ would incorrectly discard such trials.

## 3. Joint compression on every parallel power

**Theorem 2.** For $Q=4$ and all $`k\ge1`$,

```math
G_k=40^{\lfloor k/2\rfloor}6^{k\bmod2},\qquad F_k=\log G_k .
 \tag{6}
```

**Packet accounting.** Totally order the $2k$ independent state packets.
Put $`\pi_{ia}=P(S_i=a)`$ and

```math
b_{ia}=I(X_{ia};V\mid T,X_{<ia}),\qquad
 0\le b_{ia}\le 2,\qquad \sum_{ia} b_{ia}=c.
```

For any fixed $s$, $`I(X_s;V\mid T)\le\sum_i b_{i,s_i}`$. In the chain rule
for the selected packets, add all earlier packets to the conditioning:
the first entropy stays two by independence and the subtracted entropy
cannot increase. In particular this is not a restriction to separate
descriptions. By (5) and $`\min(d_0-g,d_0+\ell-c)\le\min(k,2k-c)`$,

```math
\min(A,B)\le k+\sum_i H(S_i)+\sum_{ia}\pi_{ia}b_{ia}-(c-k)_+ .
 \tag{7}
```

When $c>k$, reduce the entries by a total $c-k$; the weighted sum falls by
at most $c-k$. When $c<k$, fill them up to total $k$. These are changes of
an upper bound, not assertions that a new description exists. By the
log-sum inequality $`H(\pi)+\sum_a\pi_a b_a\le\log\sum_a2^{b_a}`$.
Consequently (7) is bounded by

```math
\max_{\substack{0\le b_{ia}\le2\\ \sum b_{ia}=k}}
       \sum_i\log f(b_{i0},b_{i1}),\qquad f(a,b)=2(2^a+2^b).
 \tag{8}
```

The log-sum-exp function is convex (its directional second derivative is
a nonnegative multiple of a variance). A maximum exists at a vertex:
if two entries are interior, move in opposite directions to one of the
two endpoints without decreasing the objective. Thus every entry is $0$
or $2$, except for a single $1$ when $k$ is odd.

Here is a local integer certificate for the parity correction. For
$`a,b\in\{0,1,2\}`$, $j=a+b$,

```math
f(a,b)^2\le16(5/2)^j(9/10)^{j\bmod2}.
 \tag{9}
```

For $`(a,b)=00,01,02,11,12,22`$ the two sides are respectively
$`(16,36,100,64,144,256)`$ and $`(16,36,100,100,225,625)`$; the rest follow
by symmetry. Multiplying at a vertex gives
$`\prod_i f_i^2\le40^k(9/10)^{k\bmod2}=G_k^2`$.

**Attainment.** Independently at each site take fair $R$, uniform $U$ and
uniform ordered distinct $T$, all independent of the selector. Report the
low $w$ bits of $`X_0`$ for $w=0,1,2$ and use
$`P(S=0)=2^w/(1+2^w)`$. Then $`d_0=\ell=1`$, $g=0$ and:

| Width $w$ | $c$ | $A$ | $B$ |
|---:|---:|---:|---:|
| 0 | 0 | $2$ | $3$ |
| 1 | 1 | $`\log 6`$ | $`\log 6`$ |
| 2 | 2 | $`\log 10`$ | $`\log 5`$ |

Pair one width-two site with one width-zero site, repeating
$`\lfloor k/2\rfloor`$ times, and use width one on the leftover site. The
two entries add separately, $`c=\ell=k`$, and $`A=B=\log G_k`$. This proves
(6), including under the closed stronger budget $`c\le\ell`$. With either
strict budget $`c<\ell+g`$ or $`c<\ell`$ the value is only a **supremum**:
if $`c\ge k`$, $`A<B`$ makes the bound by $`2k-c`$ in (7) strict; if $`c<k`$,
one can strictly increase the weighted sum when filling, since the slots
of positive weight have total capacity at least $2k$. To approach equality put
total mass $`\delta>0`$ uniformly on diagonal relay pairs at each site and
distribute the remainder uniformly on distinct pairs. Each $`\ell`$ rises
to $`1+\delta`$ and $A$ loses only $`\delta`$ per site.

**Pooling is a separate operation.** With a public time-sharing mode take
the minimum of the **averaged entries** rather than the average of the
minima. Its optimal value per physical use, even mixing vector trials,
is $`\tfrac12\log40`$. For $`\lambda=\tfrac12\log(5/2)`$ the four corners
of $[0,2]^2$ in (9) and convexity give
$`\log f(a,b)-\lambda(a+b)\le2`$ throughout the box. Apply (5) to get

```math
(1-\lambda)A+\lambda B
 \le k\lambda+\sum_i[\log f(b_{i0},b_{i1})-\lambda(b_{i0}+b_{i1})]
 \le k(2+\lambda).
```

Average and divide by the mean number of uses. This bounds both the
minimum of the averages and, under the pooled constraint
$`\mathbb E c\le\mathbb E(\ell+g)`$, the average of $A$ alone. Equal proportions of widths zero and
two attain equality, even with single-site modes. The width-two
mode alone violates the single-site compression budget. A strict pooled
budget gives only a supremum: the supporting line then strictly exceeds
the average of $A$, and the diagonal perturbation approaches equality.
The two averaged entries are also
the two source-containing cuts in [NNC, Theorem 1, (3)]; the relay-only
cut for these witnesses is positive since $`I(T;Y\mid W)=2`$ and the
penalties are $0$ and $2/5$. Alternatively, realize rational proportions
as product coordinates of one grouped letter and serialize the groups,
ignoring within-group observations until the next group.

Thus the normalized optimum in (6) reaches the pooled value at every even
$k$ and is smaller at every odd $k$. The strict comparisons require only
$6^2<40<8^2$. Already the **three-use** zero-error code beats the entire
grouped benchmark: $256^2>40^3$. This is the shortest such block, since
$`N_1=4<6`$ and $`N_2=32<6^2`$. This is a separation from (4), **not** from
every scheme informally called forwarding or compression.

## 4. What an optimal finite relay must send

**Rigidity.** At unit delay, any deterministic zero-error code of size
$2^{3n-1}$ has distinct initial slots. For each $`i\ge2`$ there are a fixed
slot permutation $`\sigma_i`$ and fixed packet permutations $`\phi_{ia}`$ such
that for $a=0,1$

```math
T_{i,\sigma_i(a)}=\phi_{ia}(X_{i-1,a}),\qquad
 R_i=\sigma_i(S_{i-1}).
 \tag{10}
```

They may depend on time but not on the tape.

**Proof.** Equality in the two counting bounds forces every candidate
$`(s^n,d^n,z^n)`$ to occur, for exactly one message by zero error, with
conditional mass $4^{-n}$. For a fixed message, each $z^n$ already has
that mass, so the read word cannot split across different values. It is a
function of the selected tape packets alone. Each read uses only earlier
selected packets, by strict causality and full product support.

Induct at time $i$ starting with $i=2$. Fix a tape through $i-2$, a whole
selector word and an initial read. By induction the corresponding earlier
reads after the first specify the earlier selected packets bijectively.
All four next read values occur with that prefix by output saturation. The
unselected past of any witness may be replaced by the fixed one without
changing these reads. At this past, each slot used by messages with the
specified selector is a function of the packet selected at $i-1$ alone.
Their ranges must cover all four values. Two constants cannot do that.

Apply this reasoning to both possible preceding selectors. A nonconstant
function of one packet cannot also be a function of the other. Hence each
selector needs its own slot, the other slot cannot be used for it, and its
slot is surjective, hence a permutation. This assignment is independent
of the fixed past: a message chooses $`R_i`$ without feedback and every past
is possible for it. Now vary the earlier selectors. Each earlier individual
packet can be made unselected, so the common assigned slot cannot depend
on it. This proves (10). Conversely, any such permutations can be undone
in the delayed decoder, so exactly $`2(4!)^2=1152`$ second-pair maps occur
among two-use optimizers.

The unselected packets through $n-1$ therefore remain independent uniform
even given the message and output. For **every** such optimal code,

```math
H(T^n\mid Y^n,M)=2(n-1),\qquad
 P_{\rm guess}(T^n\mid Y^n,M)=4^{1-n}.
```

The message criterion does not require reconstructing the relay word.

## 5. The extra task of recovering the relay word

**Theorem 3.** Require recovery of both $M$ and $T^n$. With $`G_0=1`$ the
exact zero-error count and both asymptotic capacities for this task are

```math
N_n^{\rm both}=4G_{n-1},\qquad
 C^{\rm both}_0=C^{\rm both}=\tfrac12\log40.
 \tag{11}
```

**Construction.** Use the width schedule $`(2,0)`$ repeated
$`\lfloor(n-1)/2\rfloor`$ times, then a $1$ if $n-1$ is odd, then a final
$0$. At site $i$ of width $w$, send $`R_i`$ freely. For $`S_i=0`$ use any
low $w$ bits of $`U_i`$, all other bits zero; for $`S_i=1`$ set $`U_i=0`$.
The next $w$ slots carry the low $w$ bits of $`X_{i0}`$, irrespective of
$`S_i`$. These forwarding intervals partition times $`2,\ldots,n`$. Start
with $`b_1=0`$; to forward bit $`b_i`$ send $`T_i=(2b_i,2b_i+1)`$. Then
$`D_i=2b_i+R_i`$ reveals $`R_i`$ and all of $`T_i`$. At $`S_i=0`$ the later
bits cancel precisely the required pad bits. The numbers of choices at
widths $0,1,2$ are $4,6,10$, proving the lower bound. Using width one
at every nonfinal site likewise realizes the limiting rate $`\log6`$ with
zero error. These are explicit codes, not just information estimates.

The same construction realizes the number $`F_k`$ in (6) with zero error
in closure, without invoking random coding. Assign the $k$ lanes the
attaining widths of Section 3, totaling $k$. At each nonfinal vector use
collect the specified low bits of the $k$ slot-zero packets in lane order.
Send these $k$ bits one per lane at the **next** vector use by the pair
map above. Start with known zeros and use width zero in every lane for
the final source vector. The reads recover the relay vector and all the
selected payload bits. This sends $`4^kG_k^{n-1}`$ messages in $n$ vector
uses. It realizes the rate, not an equivalence of code classes.

**Converse.** Suppress word superscripts. For a deterministic tape statistic
$J$ use chronological charges $`b_{ia}(J)=I(X_{ia};J\mid X_{<ia})`$.
As in Section 3, their sum is $`H(J)`$ and
$`I(X_s;J)\le\sum_i b_{i,s_i}(J)`$. For $J=T$, final-site charges vanish
by strict causality. Put $`c=H(T)`$ and $`\tau=H(T\mid M,Y)`$. The tape and
relay word are independent of $M$, so

```math
\begin{aligned}
 H(Y\mid M,T)&=2n-\mathbb E_s I(X_s;T),\\
 H(Y\mid M)&=c+H(Y\mid M,T)-\tau,\\
 H(Y\mid T)&\le H(S)+3n,\qquad H(Y)\le H(S)+4n-1 .
\end{aligned}
```

The first upper bound uses the binary read choice at each fixed pair;
the second uses the initial restriction. Write
$`J_{\ast}=n+H(S)+\mathbb E_s I(X_s;T)`$. Independence gives
$`I(M;Y)\le I(M;Y\mid T)\le J_{\ast}`$. The unconditional calculation gives
$`I(M;Y)\le J_{\ast}+(n-1)-c+\tau`$. Taking their minimum and charging the
selected packets gives

```math
I(M;Y)\le n+H(S)+\sum_{ia}\pi_{ia}b_{ia}(T)
               -(c-(n-1))_++\tau\le \log(4G_{n-1})+\tau .
 \tag{12}
```

For the last inequality adjust the charges on the first $n-1$ sites to
total $n-1$ as in (7)-(9); the last site contributes at most two bits.
For zero error $`\tau=0`$ and $`I(M;Y)=\log K`$. For vanishing joint error
$e$, $`\tau\le1+4ne`$ and $`(1-e)\log K\le1+I(M;Y)`$ by the error-indicator
bound. This proves (11). Even allowing lists of $L$ relay words adds at
most $`\log L`$ to the entropy bound for $`\tau`$. The equality of the
limiting number in (11) and grouped CF is **derived**, not an
identification of their permissible codes. In particular, questions about
decodability of the compression indices *within CF* [WX, NNC] are
different from a requirement to recover $T^n$ for every operational code.

**Parallel corollary.** For this extra decoding task the exact zero-error
count in $n$ uses of $k$ lanes is $`4^kG_{k(n-1)}`$. Indeed, in the preceding
converse there are $kn$ sites, the first $k$ reads each lose one bit of
range, and all $k$ final sites have zero charges. Thus the threshold
$`n-1`$ in (12) becomes $`kn-k`$; (8)-(9) give $`\log G_{kn-k}`$ on those
nonfinal sites and the final sites contribute at most $2k$. For equality,
run the two-lane vector construction on each of $`\lfloor k/2\rfloor`$
lane pairs and the scalar schedule on the leftover lane, if any. The
product is $`4^k40^{\lfloor k/2\rfloor(n-1)}G_{n-1}^{k\bmod 2}`$, as
claimed. For odd $k$ and $`n\ge3`$ this improves on simply repeating the
one-vector width allocation: that allocation realizes $`F_k`$, not the
optimal operational joint-decoding rate.

## 6. A strictly positive perturbation: bounds, not a capacity formula

Reset the destination letter independently to a fresh uniform five-bit
letter with probability $p=1/64$, without disclosing the flag. The relay
observation is unchanged. The joint row is

```math
P_p(x,y\mid w,t)=2^{-15}\bigl(1+2016\,\mathbf1_{\{y=(s,t_r,u\oplus x_s)\}}\bigr).
```

Full support forces $`C_0(p)=0`$. Nevertheless, writing $`K_p`$ for the cut
and $`F_{\rm pool}(p)`$ for the best normalized pooled value, including
grouped trials, one has

```math
C(p)\ge3-H_2(p)-5p\ge179/64,\qquad
 C(p)-F_{\rm pool}(p)>1/8,\qquad K_p-C(p)>1/128 .
 \tag{13}
```

Indeed in the clean zero-error code with a uniform message, the reset
bitmap and lost clean letters suffice to restore the clean word at
entropy cost at most $`n[H_2(p)+5p]`$. Repeating the trial with relay reset
at block boundaries gives a finite memoryless superchannel. Apply the
ordinary channel coding theorem [EK] and let $n$ grow. The entropy
estimate follows from $64^{64}<2^8 63^{63}$. Destination processing cannot
increase either entry of (4); for the second use
$`B=I(W,T,V;Y)-I(X;V\mid W,T)`$. Thus (13)'s inner gap follows from
$40^3<2^{16}$ and $179/64-8/3>1/8$. Direct and partial DF remain at most
two; full DF is zero.

Let $`a=H((505,1,1,1,1,1,1,1)/512)`$. At fixed inputs the first three
destination bits have entropy $a$ and the last two are independent
uniform. The destination cut alone is at most $3-a$. Independent uniform
inputs attain it; given $X,T$ the projection onto the selector and masked
payload is uniform and has entropy $a$ given also $W$. Hence $`K_p=3-a`$.
Revealing the flag gives $`a\le H_2(p)+3p\le11/64`$, so $`K_p\ge181/64`$.

For completeness, a reset converse (compare [EGN, Theorem 1]) gives
$`C(p)\le 2p+(1-p)K_p`$. In any deterministic trial set
$`V_i=(X^{i-1},Y_{i+1}^n)`$, which determines $`T_i`$, and write
$`d'=\sum_i I(V_i;X_i\mid W_i,T_i)`$, $`b'=\sum_i I(V_i;Y_i\mid W_i,T_i)`$.
Given $`W_i,T_i,X_i`$ the current destination noise is independent of
$`(M,V_i)`$: the relay never sees it. Revealing the fresh flag and
conditioning on its two values therefore gives $`b'\le(1-p)d'`$.
Telescoping $`I(M;X^{i-1},Y_i^n)`$ as in the sum identity of [CK] and
using $`M\perp X^n`$ gives

```math
\begin{aligned}
 I(M;Y^n)
 &=\sum_i[I(M;Y_i\mid V_i)-I(M;X_i\mid V_i)]\\
 &\le\sum_i[I(W_i;Y_i\mid V_i)-I(W_i;X_i\mid V_i)]\le2n+b'.
\end{aligned}
```

The first inequality uses conditional data processing after splitting
off $`W_i=W_i(M)`$. For the second, drop the negative term and use
$`I(W_i;Y_i\mid V_i)\le I(W_i;Y_i\mid T_i)+I(V_i;Y_i\mid W_i,T_i)`$
since $`T_i=T_i(V_i)`$. The first term is at most two. Also, expanding
the joint entropy forward and then the tape entropy forward,

```math
\begin{aligned}
 H(Y^n\mid M)
 &=H(X^n,Y^n\mid M)-H(X^n\mid M,Y^n)\\
 &\ge\sum_i[H(X_i,Y_i\mid W_i,T_i)-H(X_i\mid V_i,W_i,T_i,Y_i)]\\
 &=\sum_i H(Y_i\mid W_i,T_i)+d'-b'.
\end{aligned}
```

The last equality uses the same conditional independence. Hence
$`I(M;Y^n)\le nK_p-d'+b'`$. Weight the two information bounds by $p,1-p$
and apply the error-indicator inequality. Thus
$`K_p-C(p)\ge p(K_p-2)\ge53/4096>1/128`$. Both gaps scale at least
linearly on parallel powers. Indeed the cut scales by entropy subadditivity
and the product witness. Running independent codes in parallel gives
$`C(P_p^{\otimes k})\ge k C(p)`$, while serializing each vector use, ignoring
within-vector observations until the vector is complete, gives the reverse
inequality. The pooled upper bound already covers joint vector trials.
None of these bounds assigns the clean capacity to the positive channel.

## 7. Prior work and scope of the separation

In the zero-conferencing case of [LSY, longer paper, Sec. IV-A], identify
their state, source input and relay input with $X,W,T$ respectively.
Corollary 1 ([PDF (44)-(45)](https://arxiv.org/pdf/1102.0768v2#page=14),
[HTML (48)-(49)](https://arxiv.org/html/1102.0768v2#S4.E48)) gives (4):
$`I(W;V\mid T)=0`$ and $`B=I(W,T,V;Y)-I(X;V\mid T)`$. Proposition 5 does
not settle (1). Its state-recovery condition (PDF (48), HTML (52))
requires $`H(X\mid W,T,Y)=0`$, whereas the unselected packet leaves two
bits. Nor is this the semideterministic relay of [EA]: it is the
destination output that is determined given the inputs **and state**,
while $`H(X\mid W,T)=4`$. In the related
multiple-access setting, [MAC] compresses past state and codewords; [LS,
Example 1, (13a)-(13b)] uses an output $`(X_1\oplus W_{X_2},X_2)`$.
There the sender describing the selected component knows the selecting
input it sent. Here the helper does **not** know the source selector.

Contrast the separate relay-destination link of the primitive problem
[Cov, CKim, K] and its independent-state variants [AH, ARY, TU].
In particular [ARY] achieves capacity by quantize-forward even when the
cut is loose; it is not a CF-suboptimality example. Nor is a gain from
time sharing alone new: [EGNO, ITW version, model (20)] already gives
such a gain over pure CF with the relay observation independent of the
input, refuting the corresponding conjecture of [AH]. Here there is no
separate link; we evaluate every parallel power and prove a strict
shortfall **even after** pooling and grouping. The other contributions
are matching operational and finite-block laws and the cost of an extra
decoding requirement.

**Convention warning.** The comparison is with the well-defined classical
(4). The source-message-only criterion in [P, (79)] is met even with
zero maximal error. Recovery of the relay word, invoked in [P, Sec. V-C,
WU-3], is not part of that criterion. The proposed Theorem 4 there is
not an unambiguous definition of (4). In [P, (80)-(98)] identify
$`(X_s,X_r,Y_r,\widehat Y_r,Y_d)=(W,T,X,V,Y)`$ and use the components
by name in (81), since the tuples in (89)-(90) repeat an entry. For
supported $t$, the numerator and denominator of (82) are
$`P_T(t)\pi(v\mid t)/16`$ and $`P_T(t)/16`$. The result $`\pi(v\mid t)`$ is
not generally normalized over $x$. In (83) the numerator is
$`\sum_t P_T(t)\pi(v\mid t)^2`$ and the denominator is sixteen times
that sum. Thus (85) is blind to $X$, as is (86) under alignment (88).
For genuine reverse rows $r$, (84) reads

```math
\frac{\sum_{t'}P_T(t')\pi(v\mid t')r(x\mid v,t')}
      {\sum_{t'}P_T(t')\pi(v\mid t')}.
```

It drops the current $t$ and need not sum to one over $v$. Use only
defined normalized laws. Uniform priors and doubly stochastic reverse
matrices independent of $t$ suffice for the following witnesses (pad a
$w$-bit description by $4-w$ independent fair bits as allowed by (80));
both state entropies in (91) then equal four.

Pairing independence (87), (92), (96) under (86) and alignment (88),
(93), (97) under (85) gives the supremum $`\log6$`: (92) is `$c<\ell`$,
so the width-one trial with vanishing diagonal mass applies.
Keeping memberships (94)-(95) and objective subscripts instead makes
both compression objectives blind, bounded by $`H(S,D\mid T)\le2`$,
attained by uniform $W$, distinct-pair $T$ and blind uniform rows.
Following the sentence after (97) with those memberships can instead
give four: use uniform $W$, independent distinct-pair $T$ and reverse
identity. The (85) test is $`0<1`$, but (86) gives $`V=X`$ and reveals
all four source bits given $T,Y$. This **switches laws**; it is not an
achievable four-bit rate. Use vanishing diagonal mass if off-support
denominators are required. No conclusion about an unspecified correction
is needed. [Sh] gives a different binary partial-DF counterexample
predating [P] v2.

Nor is $`\ell`$ concave in the input laws as needed by the time-sharing
argument in [P, WU-3]. Keep $T$ uniform on distinct pairs, $S$ fair and
$U$ uniform, independently. Describe one bit of $`X_0`$ perfectly and the
other through crossover $1/4$, with two fair fillers. Then
$`c=2-H_2(1/4)\in(1,2)`$. At either constant choice of $R$ we have
$`\ell=2`$; their equal mixture gives $`\ell=1`$. Thus even on this normalized
slice two strictly feasible (92) trials can have an infeasible midpoint.

## Appendix A. What persists near three bits

Take deterministic codes with $`I(M;Y)=3n-o(n)`$, suppressing word
superscripts. Then

```math
H(R\mid S)+H(S\mid R)=o(n),\quad H(T)=4n-o(n),\quad
 H(T\mid M,Y)=2n-o(n),\quad H(T\mid Y)=2n+o(n).
```

In fact every reliably decoded deterministic statistic of the tape alone
has entropy $`o(n)`$. To prove this write the nonnegative deficit as

```math
\Delta=(n-H(S))+(2n-H(D\mid S))+(2n-H(Z\mid S,D))+H(D\mid M,X_S).
```

This equals $`3n-I(M;Y)`$ since $`H(Z\mid M)=2n`$ and $M,Z$ determine
$`X_S`$. Fix $R=r$, let $`D_r=(T_{i,r_i})_i`$ and put
$`p_{ia}=P(S_i=a\mid R=r)`$. As the tape law is unchanged, the expectation
over $r$ of $`\sum_{ia}(1-p_{ia})b_{ia}(D_r)`$ is at most
$`H(D\mid M,X_S)`$ by subtracting the selected-packet bound from
$`H(D_r)=\sum b_{ia}(D_r)`$.

For $`\mu\ge2`$, binary probabilities $`p_a`$, $`v=\min_a p_a`$ and $`0\le b_a\le2`$,

```math
\sum_a[1-\mu(1-p_a)]b_a+2H_2(v)
 \le2(1-\mu v)_++2H_2(v)\le2+2\log(1+2^{-\mu}).
```

At most one coefficient is positive; use $`H_2(v)\le1`$ or log-sum on
$`H_2(v)-\mu v`$. Sum, average and use entropy subadditivity:

```math
H(D\mid M)+2H(S\mid R)
 \le2n+2n\log(1+2^{-\mu})+\mu H(D\mid M,X_S).
```

Here $`H(D\mid M)=H(D\mid R)\ge H(D\mid S)-H(R\mid S)`$ and
$`H(S\mid R)\ge H(R\mid S)-(n-H(S))`$. Thus
$`H(R\mid S)\le\mu\Delta+2n\log(1+2^{-\mu})`$. Divide by $n$, take the
limit first in $n$ then in $`\mu`$, and substitute back to get both
selector assertions and $`H(D\mid M)=2n-o(n)`$.

Now $`I(T;X_S\mid M)\ge I(D;X_S\mid M)=2n-o(n)`$, so
$`\sum_{ia}\pi_{ia}(2-b_{ia}(T))=o(n)`$. All but $`o(n)`$ selector
marginals have both masses at least $1/4$ (each exception costs at
least $`1-H_2(1/4)`$ in $`n-H(S)`$). Removing the weights still gives $`o(n)`$,
which proves the assertion for $`H(T)`$. Use
$`H(T\mid Y,M)\ge H(T)-H(Y\mid M)`$, $`H(T\mid Y,M)\le2n`$ and
$`H(T\mid Y)\le H(R\mid S)+2n`$, since $R,D$ leave at most one unknown
packet per relay pair.

Finally for a tape statistic $J$,

```math
I(J;Y\mid M)\le\sum_{ia}\pi_{ia}b_{ia}(J)+H(D\mid M,X_S)
 \le H(J)/2+o(n).
```

Indeed $`\sum_i|\pi_{i0}-1/2|=o(n)`$ by the binary
entropy deficits and Cauchy-Schwarz (use $`1-H_2(p)\ge2(p-1/2)^2`$ by
the second derivative). Since $J$ is independent of $M$ and takes at
most $16^n$ values, reliable recovery forces $`H(J)=o(n)`$. The selected
packets of the delayed code are not a function of the tape alone.

## Appendix B. Exponential converse for lists of relay words

For one estimated message and a list of at most $`L\ge1`$ transmitted
relay words, let $`P_{\rm both}`$ denote success on **both** tasks. For
$`\tfrac12\log(5/2)\le\lambda\le1`$ and $`0<\gamma\le1/2`$,

```math
P_{\rm both}\le
 2^{-\gamma[\log K-n(2+\lambda+4\gamma)+\lambda(1-\log L)]}.
 \tag{14}
```

This is a bound, not the exact finite success in (2). It gives exponential
decay above (11) for $`\log L=o(n)`$ by choosing $`\lambda`$ minimal and
$`\gamma`$ small. For $L=1$, $`\log K\ge3n`$, take $`\lambda=2/3,\gamma=1/24`$
to get $`P_{\rm both}\le2^{-n/144}`$.

**Proof.** Use uniform probability norms $L^p$ on packets and counting
norms $`\ell^p`$ on selectors and relay words. Set $`a=1/(1-\gamma)`$,
$`a'=1/\gamma`$, $`b=1/(1-\lambda\gamma)`$, so $`1<b\le a\le a'`$. For $`F\ge0`$
on a pair of packets let $`G_sF(v)=\mathbb E[F(X)\mid X_s=v]`$. Then

```math
\left(\sum_s\|G_sF\|_a^{a'}\right)^{1/a'}
 \le 2^{\gamma(1+4\gamma)}\|F\|_b .
 \tag{15}
```

Normalize nonzero $F$ to have mean one and denote its law relative to
uniform by $P$, with marginals $`P_0,P_1`$. For a law $p$ on $m$ points
write $`D_z(p)=\log m+(\log\sum_j p_j^z)/(z-1)`$ for $z>1$, and
$`D_1(p)=\log m-H(p)`$. The log ratio of the left side to $`\|F\|_b`$,
divided by $`\gamma`$, is
$`\log(2^{D_a(P_0)}+2^{D_a(P_1)})-\lambda D_b(P)`$.

On four points $`D_a(p)-D_1(p)\le4\gamma`$. Indeed the second derivative
of $`\ln\sum p_j^{1+t}`$ is the variance of $`\ln p_j`$ under the tilted
weights, omitting zeros. For $`t\ge0`$ it is bounded by
$`\sum p_j\ln^2p_j\le16/e^2<9/4`$: tilting by increasing $`p_j^t`$ can only
decrease the mean of decreasing $`\ln^2 p_j`$, and
$`\max_{0<x\le1}x\ln^2x=4/e^2`$. Taylor's bound is
$`(9/8)(a-1)/\ln2<4\gamma`$. Convexity of the log moment and entropy
subadditivity give $`D_b(P)\ge D_1(P)\ge D_1(P_0)+D_1(P_1)`$.
The maximum of $`\log(2^x+2^y)-\lambda(x+y)`$ on $[0,2]^2$ is at a
corner and is $`\max(1,\log5-2\lambda,3-4\lambda)=1`$, proving (15).

The constant in (15) raises to the $n$-th power for the operator
conditioning on the selected vector. For two sites start in the
outer-to-inner order $`\ell^{a'}_{s_1}\ell^{a'}_{s_2}L^a_{v_1}L^a_{v_2}`$.
Move $`L^a_{v_1}`$ outside $`\ell^{a'}_{s_2}`$ and apply (15) to site two.
Move the resulting $`L^b_{X_2}`$ outside $`L^a_{v_1}`$ and $`\ell^{a'}_{s_1}`$
and apply (15) to site one. Each interchange is an upper bound by
Minkowski's inequality, moving the smaller exponent out. Induct with
the remaining block in place of site two.

For a possible relay word $t$, let $`F_t`$ indicate its tape cell. Let
$`K_s`$ count messages with selector $s$. At fixed $s,t$ count the pairs
$`(d,z)`$ where the decoder names a message with selector $s$, the list
contains $t$, and that message at $t$ gives $d$. Divide this count by
$8^n$ to obtain $`l_{st}\le1`$ (at most $2^n$ reads at fixed $t$).
Also $`\sum_t l_{st}\le L2^{n-1}`$ by the first-read bound. For a named
payload $u$, the contribution to $`KP_{\rm both}`$ is
$`4^{-n}G_sF_t(z\oplus u)`$. At fixed message and $t$ each shifted word
occurs at most once. By Holder's inequality with $a,a'$,

```math
KP_{\rm both}\le 2^{n\gamma}\sum_s K_s^{1/a}
                      \sum_t l_{st}^{\gamma}\|G_sF_t\|_a .
```

Replace $`l_{st}^\gamma`$ by the larger $`l_{st}^{\lambda\gamma}`$. Apply
Holder first over $t$ with $`b,1/(\lambda\gamma)`$ and then over $s$ with
$a,a'$. The result is bounded by

```math
2^{n\gamma}(L2^{n-1})^{\lambda\gamma}K^{1/a}
 \left\|(\|G_sF_t\|_a)_{s,t}\right\|_{\ell^{a'}_s\ell^b_t}.
```

Move $`\ell^b_t`$ out and apply the tensor power of (15). The remaining
factor $`(\sum_t\|F_t\|_b^b)^{1/b}=1`$ since the cells partition the tape.
Division by $K$ gives (14).

## Appendix C. Which restrictions make the one-letter comparison work?

**Slack at $`\log6`$.** Work at $Q=4$ and $k=1$. Temporarily allow a joint
input law, keeping the same description kernel and the same law for the
budget $`c\le\ell+g`$ and the objective $A$. Write $`d_2=H(D\mid S)`$,
$`J=I(S;T)`$, $`\kappa=I(X_0;X_1\mid V,T)`$,
$`\pi_a(t)=P(S=a\mid T=t)`$, $`b_a(t)=I(X_a;V\mid T=t)`$ and
$`b_a=\mathbb E b_a(T)`$. With $`P_{\ast}=\mathbb E\sum_a\pi_a(T)b_a(T)`$,
the calculation of (5) gives

```math
A=H(S\mid T)+d_0-g+P_*,\quad
 \ell=J+d_2-d_0,\quad c=b_0+b_1+\kappa.
```

If the inputs are independent, the selector weights are constant; if the
kernel uses $X$ alone, the packet informations are constant. In either
case label the more and less probable selectors $+,-$ and set
$`p=P(S=+)`$. Then $`P_{\ast}=p(c-\kappa)-(2p-1)b_-`$. Substitution gives

```math
\begin{aligned}
 \log6-A={}&D_{\rm KL}((p,1-p)\Vert(2/3,1/3))+(1-p)(1-d_0+J)\\
 &+p(2-d_2)+(1-p)g+p(\ell+g-c)+p\kappa+(2p-1)b_- .
\end{aligned}\tag{16}
```

Every term is nonnegative. Thus even a correlated input does not repair
the deficit if the forward kernel is independent of the current $t$ as
in [P, (84)]. For independent inputs and $`A\ge\log6-\epsilon`$,
$`0\le\epsilon\le1/144`$, binary divergence dominates $`(p-2/3)^2`$ by
its second derivative. Hence $`7/12\le p\le3/4`$. Equation (16) implies
$`1-d_0,g\le4\epsilon`$, $`2-d_2,\ell+g-c\le2\epsilon`$, and so
$`1-4\epsilon\le c\le1+8\epsilon`$. Since $`p\ge2p-1\ge1/6`$,

```math
I(X_-;V\mid T,X_+)=b_-+\kappa\le6\epsilon,\qquad
 1-10\epsilon\le I(X_+;V\mid T)\le1+8\epsilon.
```

This describes the information in an almost optimal **feasible** description,
not its entropy or number of symbols.

**Removing both restrictions.** Allow both $`P_{W,T}`$ and $`P_{V\mid X,T}`$
arbitrary, still evaluating $A$ and $`c\le\ell+g`$ under the same law.
For $`0\le\epsilon\le1/2`$ the exact boundary is

```math
\max_{A\ge3-\epsilon} H(S\mid T)=\frac{2H_2(r)}{1+H_2(r)},\qquad
 \epsilon=\frac{2r}{1+H_2(r)},\qquad 0\le r\le1/2 .
 \tag{17}
```

This is a **relaxation, not a coding theorem**. The actual deterministic
relay word, being a function of the tape alone, is independent of the
whole source word.

To prove (17) put $`h'=H(S\mid T)`$ and
$`L_{\ast}=\mathbb E\sum_a(1-\pi_a(T))b_a(T)`$. Using $`P_{\ast}+L_{\ast}=c-\kappa`$ gives

```math
3-A=(1-H(S))+(2-d_2)+(\ell+g-c)+\kappa+L_*.
```

Thus $`L_{\ast}\le\epsilon`$ and $`P_{\ast}\ge2-\epsilon-h'`$. For $`x\ge0`$ set
$`y=\log(1+2^{-x})`$, $`u=1-y\le x/2`$ by the arithmetic-geometric mean
inequality. At any $t$, let $`z=\min_a\pi_a(t)`$. At most one coefficient
below is positive; use $`b_a(t)\le2`$ and $`H_2(z)-xz\le y`$ to get

```math
H_2(z)+\tfrac12\sum_a[u-x(1-\pi_a(t))]b_a(t)
 \le H_2(z)+(u-xz)_+\le1.
```

Average to obtain $`h'+uP_{\ast}/2-(x-u)L_{\ast}/2\le1`$, whence
$`h'\le(2y+x\epsilon)/(1+y)`$. Take $`x=\log((1-r)/r)`$, so $`H_2(r)=y+xr`$,
and use the limit at zero. Substitution proves the upper bound. The
parameter is unique because $`1+H_2(r)-rH_2'(r)=1-\log(1-r)>0`$.

Set $`f=1/(1+H_2(r))`$. Give the three classes $`T_0\oplus T_1=1,2,3`$
masses $f/2,f/2,1-f$, uniformly within each. In class one or two favor
selector zero or one respectively with probability $1-r$, and describe
that favored packet. In class three use a fair selector and a constant
description. Always take $R,U$ independent uniform. Then $S$ is fair,
$D$ is uniform even given class and selector, $`d_0=1`$, $`d_2=2`$, $g=0$,
$`h'=1-f+fH_2(r)`$, $`\ell=2-h'=2f=c`$, and $`A=h'+1+2f(1-r)=3-2fr`$.
So (17) also holds under $`c\le\ell`$. At $A=3$, the deficit identity,
(17) and $`P_{\ast}\ge2`$ force a fair selector determined by $T$ and full
revelation of the selected packet given $V,T$.

## Appendix D. Finite checks and proof status

**A restricted second place.** Fix the width-one attaining inputs and
restrict the reported bit to a balanced Boolean function of $`X_0,X_1`$.
For its $4$ by $4$ truth table let $`P_r`$ be the product over rows of
$`j^j(4-j)^{4-j}`$ with $j$ the row sum, $0^0=1$; define $`P_c`$ by columns.
Then $`c=\ell=1`$, $g=0$, $`2^{16b_0}=P_r/2^{16}`$ by conditional bit entropy,
and analogously for $`b_1`$. Thus $`A=H_2(2/3)+\log(P_r^2P_c)/48`$.
Enumerating the $`\binom{16}8=12870`$ choices of eight one-cells gives
largest product $`2^{80}`$ (six maps), second largest $`2^{40}3^{18}`$
($288$ maps, rate $`1/6+(11/8)\log3`$). There is no such second-place
gap for arbitrary stochastic kernels: passing the optimal bit through an
independent crossover of probability $e$ gives $`A=\log6-(2/3)H_2(e)`$.

Here is an analytic check. Each line of weight $0,1,2,3,4$ contributes
$256,27,16,27,256$, respectively. Four constant rows give the six
maximizers, and three force four. Four constant columns give only $2^{64}$.
Otherwise $`P_c\le2^{16}3^6`$ since at most two columns are constant.
With at most one constant row, $`P_r\le2^{12}3^6`$: use $27^4$ if none,
or the other weights $2,3,3$ or their complements if one. Equality in
both bounds would require a constant row and opposite constant columns.
With two constant rows they have opposite signs and no column is constant.
Remaining weights $2,2$ yield at most $2^{48}3^{12}<2^{40}3^{18}$.
For $1,3$ the singleton must overlap the triple to maximize $`P_c`$:
column weights $1,2,2,3$ beat four twos. This gives the stated product
in $`4!\cdot4\cdot3=288`$ ways.

**Computer-assisted cross-checks.** The finite replay checks all
message/tape pairs of the delayed construction through length three,
the zero-error support partition, restrictions, overload and fixed-error
thresholds, the two-use projection test, CF witnesses including a marked
erasure, the local certificate (9), the integer optimization through
$k=64$, the joint decoder through length four, the two-lane joint decoder
in two vector uses and the reset rows. As a separate check with all $256$
two-use source words and $`T_1=(0,1)`$, the likelihood peak sums are
$16,32,20,8$ respectively when $`T_2`$ is the same tag pair, the whole
preceding pair, two copies of its first packet, or two copies of its XOR.
Only the whole-pair policy among these four attains (2) at $K=256$.
For integer weights of total $N$, write
$`D(U)=\prod_u n_u^{n_u}`$ for marginal counts $`n_u`$. The exact test
uses $`2^{NI(A;B\mid C)}=D(ABC)D(C)/(D(AC)D(BC))`$, not floating logs.
It also checks (15) on every nonempty indicator at
$`\lambda=2/3,\gamma=1/24`$. For row and column sums $`r_i,c_j`$ and
total $m$, raising to the power $144$ gives

```math
\left[(\sum_i r_i^{24/23})^{23}+(\sum_j c_j^{24/23})^{23}\right]^6
 \le2^{11}m^{140}.
```

Rounding each fractional power **up** to a multiple of $1/1024$ by
integer powering suffices. This check does not prove the arbitrary-function
bound or any all-length converse.

**Formal scope.** The separate Lean 4 development
proves the ordinary and zero-error capacities for binary-vector packets
and an arithmetic single-letter inequality. Its code fixes the initial
read ($3n-2$ bits for two-bit packets), and its counting lemma uses all
output letters ($`K P_{\rm c}\le2^{3n}`$). For its scalar inequality take
$`d=d_0-g\le1`$ and $`i_a=b_a`$; the hypothesis $`i_0+i_1\le2-d`$ follows
analytically from $`b_0+b_1\le c\le\ell+g\le2-d_0+g`$. The sharper startup
law, the reduction of CF to the scalar inequality, the grouped optimum,
the additional decoding claims and the reset bounds are **not** attributed
to Lean.

## References

- [S] C. E. Shannon, [The zero error capacity of a noisy channel](https://doi.org/10.1109/TIT.1956.1056798), *IRE Transactions on Information Theory* **2**(3), 8-19, 1956.
- [Sib] R. Sibson, [Information radius](https://doi.org/10.1007/BF00537520), *Z. Wahrscheinlichkeitstheorie verw. Gebiete* **14**(2), 149-160, 1969.
- [M] E. C. van der Meulen, [Three-terminal communication channels](https://doi.org/10.2307/1426331), *Advances in Applied Probability* **3**(1), 120-154, 1971.
- [WZ] A. D. Wyner and J. Ziv, [The rate-distortion function for source coding with side information at the decoder](https://doi.org/10.1109/TIT.1976.1055508), *IEEE Transactions on Information Theory* **22**(1), 1-10, 1976.
- [CK] I. Csiszar and J. Korner, [Broadcast channels with confidential messages](https://doi.org/10.1109/TIT.1978.1055892), *IEEE Transactions on Information Theory* **24**(3), 339-348, 1978.
- [CE] T. M. Cover and A. El Gamal, [Capacity theorems for the relay channel](https://doi.org/10.1109/TIT.1979.1056084), *IEEE Transactions on Information Theory* **25**(5), 572-584, 1979.
- [EA] A. El Gamal and M. Aref, [The capacity of the semideterministic relay channel](https://doi.org/10.1109/TIT.1982.1056502), *IEEE Transactions on Information Theory* **28**(3), 536, 1982.
- [AH] R. Ahlswede and T. S. Han, [On source coding with side information via a multiple-access channel and related problems in multi-user information theory](https://doi.org/10.1109/TIT.1983.1056669), *IEEE Transactions on Information Theory* **29**(3), 396-412, 1983.
- [Cov] T. M. Cover, [The Capacity of the Relay Channel](https://doi.org/10.1007/978-1-4612-4808-8_17), in *Open Problems in Communication and Computation*, Springer, 72-73, 1987.
- [Stk] Yu. M. Shtar'kov, [Universal Sequential Coding of Single Messages](https://www.mathnet.ru/eng/ppi811), *Problems of Information Transmission* **23**(3), 175-186, 1987.
- [EMZ] A. El Gamal, M. Mohseni and S. Zahedi, [Bounds on capacity and minimum energy-per-bit for AWGN relay channels](https://doi.org/10.1109/TIT.2006.871579), *IEEE Transactions on Information Theory* **52**(4), 1545-1561, 2006. Equivalent CF characterization, also displayed in [NNC].
- [CKim] T. M. Cover and Y.-H. Kim, [Capacity of a Class of Deterministic Relay Channels](https://doi.org/10.1109/ISIT.2007.4557289), IEEE ISIT, 591-595, 2007; [preprint](https://arxiv.org/abs/cs/0611053).
- [EHM] A. El Gamal, N. Hassanpour and J. Mammen, [Relay Networks With Delays](https://doi.org/10.1109/TIT.2007.904838), *IEEE Transactions on Information Theory* **53**(10), 3413-3431, 2007.
- [K] Y.-H. Kim, [Capacity of a Class of Deterministic Relay Channels](https://doi.org/10.1109/TIT.2007.915921), *IEEE Transactions on Information Theory* **54**(3), 1328-1329, 2008.
- [TU] R. Tandon and S. Ulukus, [A New Upper Bound on the Capacity of a Class of Primitive Relay Channels](https://doi.org/10.1109/ALLERTON.2008.4797748), 46th Allerton Conference on Communication, Control, and Computing, 1562-1569, 2008; [preprint](https://arxiv.org/abs/0810.0747).
- [ARY] M. Aleksic, P. Razaghi and W. Yu, [Capacity of a Class of Modulo-Sum Relay Channels](https://doi.org/10.1109/TIT.2008.2011518), *IEEE Transactions on Information Theory* **55**(3), 921-930, 2009; [conference version](https://arxiv.org/abs/0704.3591).
- [WX] X. Wu and L.-L. Xie, [On the Optimal Compressions in the Compress-and-Forward Relay Schemes](https://doi.org/10.1109/TIT.2013.2241818), *IEEE Transactions on Information Theory* **59**(5), 2613-2628, 2013; [preprint](https://arxiv.org/abs/1009.5959v3).
- [NNC] S. H. Lim, Y.-H. Kim, A. El Gamal and S.-Y. Chung, [Noisy Network Coding](https://doi.org/10.1109/TIT.2011.2119930), *IEEE Transactions on Information Theory* **57**(5), 3132-3152, 2011; equation numbers refer to [arXiv:1002.3188v2](https://arxiv.org/abs/1002.3188v2).
- [EK] A. El Gamal and Y.-H. Kim, [Network Information Theory](https://doi.org/10.1017/CBO9781139030687), Cambridge University Press, 2011.
- [LSY] M. Li, O. Simeone and A. Yener, [Message and State Cooperation in a Relay Channel When the Relay Has Strictly Causal State Information](https://doi.org/10.1109/ITA.2011.5743602), ITA 2011, 1-6 ([preprint](https://arxiv.org/abs/1102.0755)); [Message and State Cooperation in a Relay Channel When Only the Relay Knows the State](https://arxiv.org/abs/1102.0768v2), 2014 version, Sec. IV-A.
- [LS] A. Lapidoth and Y. Steinberg, [A Note on Multiple-Access Channels with Strictly-Causal State Information](https://arxiv.org/abs/1106.0380), 2011, Example 1 and its independent-state variant.
- [MAC] M. Li, O. Simeone and A. Yener, [Multiple Access Channels With States Causally Known at Transmitters](https://doi.org/10.1109/TIT.2012.2229459), *IEEE Transactions on Information Theory* **59**(3), 1394-1404, 2013; [preprint](https://arxiv.org/abs/1011.6639v2).
- [IWK] I. Issa, A. B. Wagner and S. Kamath, [An Operational Approach to Information Leakage](https://doi.org/10.1109/TIT.2019.2962804), *IEEE Transactions on Information Theory* **66**(3), 1625-1657, 2020; [arXiv:1807.07878v1](https://arxiv.org/abs/1807.07878v1), Theorem 1 (log of the discrete sum of likelihood peaks).
- [EGNO] A. El Gamal, A. Gohari and C. Nair, [Achievable Rates for the Relay Channel with Orthogonal Receiver Components](https://doi.org/10.1109/ITW48936.2021.9611407), IEEE ITW, 2021 ([conference text](https://isl.stanford.edu/~abbas/papers/Achievable_Rates_for_the_Relay_Channel_with_Orthogonal_Receiver_Components.pdf)); see also [journal version](https://doi.org/10.1109/TIT.2026.3693057), *IEEE Transactions on Information Theory* **72**(7), 4508-4521, 2026.
- [GN] A. Gohari and C. Nair, [Outer Bounds for Multiuser Settings: The Auxiliary Receiver Approach](https://doi.org/10.1109/TIT.2021.3128136), *IEEE Transactions on Information Theory* **68**(2), 701-736, 2022.
- [EGN] A. El Gamal, A. Gohari and C. Nair, [A Strengthened Cutset Upper Bound on the Capacity of the Relay Channel and Applications](https://doi.org/10.1109/TIT.2022.3163647), *IEEE Transactions on Information Theory* **68**(8), 5013-5043, 2022; [arXiv:2101.11139v3](https://arxiv.org/abs/2101.11139v3), Theorem 1 and Remarks 3-5.
- [P] J. Ponniah, [The Capacity of the Relay Channel](https://arxiv.org/abs/2609.15709v2), v2, September 20, 2026, Sec. IV, (79)-(98), Theorem 4.
- [Sh] C. H. M. Shiu, [Counterexample to a Proposed Capacity Characterization of the Relay Channel](https://arxiv.org/abs/2609.18727v1), v1, September 16, 2026.
