# Infinite memory and finite certificates for the binary deletion channel

**Abstract.** For every $0<d<1$ a stationary input attains operational
capacity. For every such input, the predictive matrix at **each
positive-mass raw marker** has infinite rank. The formal statement and
scope are in Section 7. Separately, we bound the information transmitted by arbitrary binary
words through one independently thinned, unmarked trace. A conditional
mask code and a bounded potential produce finitely many inequalities.
A second, reversed calculation allows a joint spectral price for the
observable trace. Physical gap tests are imposed at the final deletion
probability, not necessarily the raw certificate's anchor. The attached
integer verifier checks the finite inequalities; this note supplies the
analytical reduction. A first-thinning price improves the bound near
complete deletion. At low deletion we use prices on up to 20 consecutive
marks for individual points, and prove continuous bounds through $1/5$.
These numerical bounds and the separate kernel theorems have
different witnesses. Logs are natural unless bits are indicated.

## 1. Operational reduction

Messages are uniform, average error tends to zero and codes are required
at all sufficiently large lengths. For a raw word of length $n$, write
$d$ for the deletion probability and $s=1-d$. Fano's inequality converts
any uniform upper $I(X;Y)\le nU+o(n)$ to $C(d)\le U/\ln 2$. In
particular, output length is independent of the input and the expected
number of binary letters is $ns$, so $C(d)\le s$.

Fix a certificate at $p\le d$, $t=1-p$. First retain with probability
$s/t$ and call the intermediate string $Z$, length $L$. Thin it with
retention $t$ and mask $D$ to obtain the final trace $Y$, length $M$.
The concatenated experiment has the original law. Reveal $L$, independent
of the input, and apply data processing:

$$
 I(X;Y)\le I(Z;Y\mid L)
 = H(Y\mid L)+H(D\mid Z,Y,L)-E[L]h(p).
$$

Here $h$ is binary entropy in nats. The equality uses independence of the
second flags given the intermediate length, and determinism of the trace
given string and flags. No source model or stationary optimizer is used.

## 2. Local code and telescope

Read words nearest letter first. At a site with bit $b$ let $w$ be
the prefix leaf of the following raw string, and $z$ the first $k$
surviving letters strictly following the site. Pad right tails with zeros;
independent flags on extra raw zeros have the same effect. Write
$B_c z=c z_{1:k-1}$. Price the flags left to right conditional on
$Z,Y$. The already priced flags specify the unread trace. If its first
letter differs from $b$, price a drop with probability one. Otherwise
use keep probability $R_{w,b}(u)$ indexed by the next $k-1$ letters
after that first letter. This defines normalized probabilities on the
flag tree and never excludes a true path. Use $q(b\mid u)$ for the
backward output predictor given the following $k-1$ marks. With $\lambda$
equal to the integer `tilt` divided by $10^6$, put

$$
 G(bu)=q(b\mid u)2^{\lambda\,1_{\{bu\text{ constant}\}}}\exp(\psi(bu)).
$$

When present, $\psi$ is the signed `energy` vector divided by `scale`.
Index by $u$ for $b=0$ and its bit complement for $b=1$. Otherwise
$\psi=0$. This is a weight, **not** a probability. Its full cost is
included in the output pressure below.

The local expected mask log loss minus mask entropy, less the log of
the output weight on a keep, is

$$
 g_{w,b}(z)=p\ln p+t\ln t
 -t\ln(R_{w,b}(z_{1:k-1})G(bz_{1:k-1}))
 -p\,1_{z_1=b}\ln(1-R_{w,b}(z_{2:k})).
$$

Let $T_c f(z)=p f(z)+t f(B_c z)$ and
$T_{c_1\ldots c_m}=T_{c_m}\cdots T_{c_1}$. For $bw=w'e$ with new
prefix leaf $w'$, the checked inequality at every exterior register $u$
is

$$
 (T_w g_{w,b})(u)+(T_e V_{w'})(u)-V_w(u)+E_{w,b}(u)\le P .
$$

Indeed $u$ now starts **beyond** $w$. Given $Z$ and the exterior,
the flags inside $w$ are independent. Pushing the survivors of $e$
on the register gives precisely the new exterior after prepending $b$.
The last term is zero unless the certificate has `local` or positive
`radius`, when it has nonnegative mean as proved below. Thus the potential differences
telescope in expectation, with at most $2\max |V|$ boundary cost.
Cross entropy bounds the conditional mask
entropy. Writing $Q(Y)$ for the product of output weights at
the actual output length gives

$$
 I(X;Y)\le E[L]P+O(1)+H(Y\mid L)+E\ln Q(Y).
$$

The verifier checks a prefix-free complete partition with folded Kraft
mass $1/2$ and finds every next leaf inside $bw$. The missing orientation
is defined by bit complement on raw and mark registers and actions;
the predictor's complement identity is checked. The entries in each
text row are length, binary integer, potential vector, and the two
selector vectors. Integers are MSB first, including leading zeros.
The index specifies potential scale and probability denominator.

For packed entries (`radius` present), the index instead lists the
folded leaves and selector dictionary. In leaf order, store $2^k$
signed 32-bit potential entries, then in a separate array two rows
of $2^{k-1}$ unsigned 16-bit selector indices per leaf. If the radius
is positive, a third array has two rows of $2^{k-2}$ unsigned 32-bit
panel entries per leaf. The raw scales are $2^{30}$ for potentials
and panels, $2^{23}$ for selector and predictor probabilities.
An entry with `source` reads those three arrays from that parent
and adds a signed 32-bit potential increment at the same scale.
If `bias_depth` is $l$, this increment depends only on the first
$l$ register bits, repeated over the $2^{k-l}$ suffixes.
It **replaces** the signed energy by its own vector at scale $2^{32}$.
Only the child's intermediate and final mark charges are used.
Each array is little endian and split separately into chunks of
at most $2^{24}$ bytes. Each file is one hex-encoded zlib stream.
The checker enforces decoded sizes, end-of-stream, consecutive
numbering and the SHA-256 of the concatenated decoded arrays.

### A price beyond the raw leaf

The panel consists of two vectors, one per action. Each vector has a
half for anchor color 1, then a half for color 0. Starting immediately
after $w$, look for the first mark of that color. If preceded by
$j=0,1,2$ opposite marks, read the following $k-3$ bits (complemented
for anchor 0) to index the half. An entry $16a+t$, $0\le t<16$,
contributes $a$ divided by the potential scale times entry $j$ of
$(t(t+1),-2Rt,2R^2)$. Here $R=4$ for `local` and is `radius`
for a packed entry. Other cases contribute zero. Sum both colors.
This term is **outside** $T_w$; it is not an output pressure discount.

Fix the whole intermediate raw word, including the zero padding with
independent flags. Condition on the anchor-color flags through the first
retained anchor and the flags after it. If no anchor occurs the contribution
is zero. Otherwise the multiplier and context are fixed, and the count
before the anchor is binomial on $N$ free opposite sites. At $R(1-p)=p$
the expected entry divided by $p^N$ is
$t(t+1)-2tN+N(N-1)=(N-t)(N-t-1)\ge0$. For $R(1-p)\le p$ average this
polynomial at a binomial count with parameters $N,R(1-p)/p$.
Its first two factorial moments give exactly the required rescaling.
The checker enforces this domain at the **intermediate** deletion
parameter, not just at the final channel.

For a packed pair, or a packed bank requiring extra first thinning,
we can sharpen the first entry. Let $d_0$ be its earliest deletion
rate before final mark restrictions, $H=d_0/(1-d_0)\ge R$.
Set $u=R/H$ and use
$\max_{m\in\mathbb N}(2tu m-u^2 m(m-1))$ in place of $t(t+1)$.
This is nonnegative, and comparison at $m=N$ proves the sign
directly. The successive difference is $2u(t-um)$, so it suffices
to check through $\lfloor t/u\rfloor+1$. Only this entry changes,
and the product with its multiplier is rounded up.

For $d_0>p$ this stronger sign uses a different conditioning.
Index a site by its original raw position. Expose the original
input and first-stage flags up to and including the stopping leaf
following that site, given that the site was kept. Pad the original
text by zeros with fresh coins. Beyond the stopped prefix the
composite flags are independent, with retention $s$. Thus the
same proof applies at $H$ and at any larger inverse odds by
binomial thinning. Do **not** condition this argument on $Z$ or
$L$. The telescope and the sign are separate statements about
expectations. In particular the stronger panel does not justify
moving any bound to the left of $d_0$.

### Prices on the intermediate text

When `intermediate` is present, add its price on $bw$ to the left
side of the raw inequality, outside both pushes. A prefix is folded
by complementing all bits if its first bit is one. Sum all matching
prefix charges in units of $2^{-46}$ nats. The folded action words
partition the zero-headed rays: the orientation of the following
leaf is fixed by its first bit. Each charged prefix must be seen on
an action word. Prefix freedom then excludes any action word that
would stop strictly inside that prefix. Incomplete occurrences at
the ends cost only a bounded amount.

Each `reverse` entry adds a coefficient on one folded word and
subtracts it on the folded reversal. Complete occurrences cancel
on averaging the entire bound for the original and reversed inputs:
information is the same and both thinnings commute with reversal.
Stationarity alone would not imply this cancellation.

The remaining charges require $h=$ `odds_inv` positive. The first
retention $s/t$ must be at most $1/(1+h)$, so $d_0=1-t/(1+h)$.
When $h=0$ only reversal is allowed and $d_0=p$. For fixed original
text, fix the raw positions of the required retained anchors, the
outside contexts, and the deletion of each intervening bit of the
**right** anchor's color. Counts of opposite bits kept in the gaps
are then independent binomials, without conditioning on lengths.
Test at first-stage keep-to-drop odds $1/h$; smaller odds follow
by binomial subsampling as in Section 3.

Write $v$ for the left context ending in anchor $c$, and $u$ for
the right context. A `gaps` entry pays $x,y,z$ on
$v\bar c^{j+i}cu$ for $i=0,1,2$. With $m$ free sites there is
no charge if $m<j$. Otherwise divide the mean by the probability
of count $j$ and multiply by $h^2(j+1)(j+2)$. At $a=m-j$ this is

$$
 z a(a-1)+h(j+2)y a+h^2(j+1)(j+2)x .
$$

For $z>0$ the first nonnegative argument with nonnegative forward
difference minimizes this polynomial on the nonnegative integers.
The `pascal` case uses a finite column from count zero and the
one-dimensional difference test of Section 3.

For `c00` and `c01` use $v\bar c^{j+a}c\bar e^{l+b}eu$ with
$e=c,\bar c$ respectively. Pay $f,g,w,x,y,z$ at offsets
$(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)$ only. Now let $a,b$ be
the two **free site counts** less $j,l$. If either is negative
the price vanishes. Otherwise, with $A=h(j+1), B=h(l+1)$, division
by the probability of the two initial counts gives

$$
 f+\frac{ga}A+\frac{wb}B+
 \frac{x a(a-1)}{A(A+h)}+\frac{yab}{AB}+\frac{z b(b-1)}{B(B+h)} .
$$

The seven nonempty principal minors of its symmetric matrix in
$(1,a,b)$ are checked nonnegative, sufficient for nonnegativity.
These tests certify the mean sign of the summed intermediate price.
It is not another independently deductible mark pressure.

### Two committed sites

For an entry with `pair` true or a `source`, partition the intermediate word into
disjoint pairs from the right. A leftover site costs a bounded amount.
Let $R^*_{w,b}$ be the complete left side of the single-site inequality
above, including the potential difference. For consecutive prepends
$b,a$ the potential at the intermediate cut cancels. For each register
the two-site expression before savings is
$R^*_{w,b}+T_e R^*_{w',a}$. Both raw bits are fixed before averaging
the exit flags. When $b=1$ the next leaf is stored complemented, so
the second action is indexed by $a\mathbin{\mathrm{xor}}b$ and both
the second residual and its selector need reflected registers.

If $a=b$, let $l,r$ be the physical left and right keep selectors.
For the mark register $z$ following this pair and $u=z_{1:k-1}$,
the two paths emitting exactly one letter $b$ have code masses

$$
 x=(1-l(u))r(u),\qquad
 y=l(u)\begin{cases}1-r(z_{2:k}) & z_1=b,\\1 & z_1\ne b.\end{cases}
$$

They enter at the same pointer and leave at the same pointer, so
replacing both masses by their average preserves normalization.
This operation is made at matching incoming pointers only and does
not alter the output weight. Each physical path has probability $pt$.
The saving in expected mask loss is therefore
$pt\,T_w\ln((x+y)^2/(4xy))$. For unequal letters use zero. For
$v=(x-y)^2/((x-y)^2+8xy)$ the logarithm is $2\operatorname{atanh}(v)$,
at least $2v+2v^3/3$. The text-row verifier uses this lower bound;
the packed verifier uses the logarithm enclosure in Section 4.
Both round this saving down and each
residual up, subtracts the saving **once** and takes half the maximum
over registers and ordered pairs as $P$. The same expectation telescope
now holds at pair cuts. No saving on overlapping pairs is used.

With intermediate charges, repeat the calculation with the other
pair parity and average. The ordinary prefix price enters at **both**
sites. An optional `start` price is evaluated on $abw$ by the same
prefix rules, multiplied by two and charged once per selected pair.
Each complete start occurs in one of the two parities. This gives
the full occurrence sum before applying the sign and reversal
arguments, up to bounded end terms. In particular the proof does
not require a sign conditional on the parity of a random length.

### A balanced bound in the middle range

The four `sweep` recipes use a second, **raw** code. Work in bits in
this subsection. Set $\theta=1/480$, $\alpha=1-\theta$. Combine two
upper bounds on $I(Z;Y\mid L)$ with weights $\alpha,\theta$: use the
mask argument above for the first and $H(Z\mid L,D)=H(Z\mid L)$
for the second. The raw code reads $Z$ backwards given $L,D$, so the
entire future raw word and its surviving letters are known.

Use a mark register of length $a=\mathtt{k}-1$ for the site cost:
the predictor now uses **all** $a$ following letters, while the
keep selector still uses $a-1$. There is no tilt or signed energy.
For the potential retain only the first $r=\mathtt{sweep.r}$ exterior
letters $u$. Integrate the cost inside $w$ as above, then maximize
over the unknown last $a-r$ exterior letters, calling the resulting
upper in bits $E_b(w,u)$. The potential term uses the actual exit
word $e$ pushed on the shorter register. Linearity of conditional
expectation suffices; there is no independence assumption between
the site and continuation terms.

Set $L_b=\alpha E_b(w,u)+(T_e V_{w'})(u)$. Use raw probabilities
proportional to $2^{L_b/\theta}$. For either true action, adding
$\theta$ times its raw code loss to $L_b$ gives the same quantity.
The finite test is

$$
 \max_{w,u}\left\{\theta\log_2\sum_{b=0}^1 2^{L_b/\theta}
                       - V_w(u)\right\}\le B.
$$

Telescoping gives $E[L]B+O(1)$ plus **$\alpha$ times** the output
entropy and expected log predictor. Thus the normalized result after
the next section is $B/t+\alpha\log_2\Lambda$, not $B/t+\log_2\Lambda$.
This is a separate bound, not a correction to the single-site or
paired witnesses.

## 3. Reversal, gap prices and normalization

Apply the same estimate to the reversed input and average. Information,
lengths and entropy are unchanged. Matching each complete output
window with its reverse gives log edge weights, up to bounded end terms,

$$
 W_b(u)=\sqrt{G(bu)\,G({\rm rev}(bu))},
 \qquad h=k-1 .
$$

For each initial mark $b$ use the three patterns

$$
 b\,\bar b^j b,\qquad b\,\bar b^j b\,\bar b^\ell b,\qquad
 b\,\bar b^j b\,b^\ell\bar b .
$$

Each subsequent anchor is the **first** occurrence of the required
color after the preceding anchor. Index the three arrays in `gaps.json`
by $j$, $(j,\ell)$ and $(j,\ell)$ respectively, starting at zero. The
last index is the next `r` bits after the final anchor, each XORed with
that anchor, in most-significant-first order. Divide each integer by
`unit` to get nats. Add all three charges to the log weight; an empty
array or out-of-range index contributes zero. With finite support only
a bounded number of terminal terms can depend on padding.

An optional `outside` array specifies two widths $l,r'$ and a one-gap
price conditioned on **both** exteriors. In a window starting with the
prepended letter, start the pattern $b\,\bar b^j b$ at offset $l$.
Concatenate the $l$ preceding marks and the $r'$ marks following the
second $b$, XOR each with $b$, and read the result as a big-endian
column number. Its entry at $j$ has the same unit as the other charges.
Each column's length is one plus its last supported $j$; larger gaps
cost zero. The shift changes only
bounded end terms. Shorter offsets can also be inspected to close the
prefix tree under prepending; **only** offset $l$ is charged.
`additional` lists further such arrays. All terms enter **one** matrix.

An optional `slices` list adds three-gap prices. After the
initial $b$, seek successively $b,\bar b,b$, always at the first match.
Count intervening marks in each gap. A list entry gives the three
inclusive cutoffs, a zero-based free axis, and a flattened array in
last-coordinate-fastest order. A missing match or exceeded cutoff
contributes zero. The four anchors and the two counts on the other
axes can be fixed without conditioning on any free flag on the chosen
axis. Hence each one-dimensional slice needs its own sign test; it
is not enough to test the average slice.

Fix the **original** raw text. Sum over possible ordered tuples of
raw anchors with the indicated colors. Require the anchor keeps,
deletion in each open interval of all bits of its right anchor's color,
and the specified exterior contexts before the first and after the
last anchor. Even the requirement of having enough exterior marks
uses none of the other flags inside those intervals. The remaining counts
are independent binomials with parameters $N_i,s$, where $N_i$ is the
number of opposite-color raw sites in interval $i$. This calculation
must be made unconditionally in the two random lengths.

Put $\theta=s/d$. The expected addition divided by $d^N$ is
$\sum_j\binom Nj\theta^j c_j$ for a single gap, and the analogous
tensor product for two gaps after division by $d^{N_1+N_2}$.
At $\theta=1/R$, for $R=a/b$ and degree $m$, the initial differences
are the integer entries multiplied by $b^j a^{m-j}$, up to a common
positive factor. Test the values below
$M=\max(3m,\operatorname{round}(2mR))$ and all differences at $M$.
Each step adds the next difference, using zero past the degree.
An exterior column can stop earlier if all current differences are
already nonnegative, since all future steps preserve this property.
For a tensor, apply this transformation in **both** coordinates;
the tests include both mixed finite/tail regions and the tail corner.
Newton's formula in each variable proves nonnegativity everywhere.
At smaller $\theta$, average the polynomial
at a binomial count with parameters $N,R\theta$; its binomial moments
give exactly the required powers. If `base_odds` is present, the first
three arrays are tested at that inverse odds and the exterior columns
at the listed cutoff, which must be at least as large. This proves
nonnegativity of the **sum** in expectation on the common domain;
there is only one pressure calculation for that sum. The separate
one-gap controls in `prices.json` illustrate this restriction:
at $d=4/5$, $N=2$ the two cutoff-256 numerators after clearing
$16\cdot10^{10}$ are $-2614733,-1993646$. These columns are not
used for the reported upper bounds.

Build a prefix tree by splitting until the first $h$ letters and
the charges for either prepend are determined. Bounded supports and
context lengths make this tree finite. Check that each prepend
reaches a new leaf using only the known letters. A fixed padded
continuation realizes an initial state. For the resulting matrix
$A$ of weights $W_b\exp(\text{sum of charges})$ the verifier
constructs $v>0$ and checks $Av\le\Lambda v$ by maximum row ratio.
Each edge times $v_{\rm next}/(\Lambda v_{\rm current})$ is a
subprobability predictor. At fixed $L,M$, conditional cross entropy
and telescoping bound trace entropy plus mean log weight by
$M\ln\Lambda+O(1)$. Pay $H(M\mid L)\le\ln(n+1)$ and uncondition
**before** applying the gap test. Since $E[L]=ns/t$ and $E[M]=ns$,

$$
 \frac{C(d)}{1-d}\le \frac{P/t+\ln\Lambda}{\ln2}.
$$

## 4. Outward arithmetic

The common log scale is $T=2^{96}$. Reduce a positive ratio by inversion
and powers of two to $1\le x\le2$. For $z=(x-1)/(x+1)$, sum the
32 terms $2z^j/j$ for odd $1\le j\le63$ rounding down. The remainder
is at most $2/(65\cdot3^{65}(1-1/9))<1/T$, so 33 extra ticks suffice.
For many selectors $x/D$, round $x$ down to a positive leading-bit
prefix $b$ at its original scale. From an upper for $\ln(D/b)$
subtract the four downward-rounded terms through degree seven for
$\ln(x/b)$. All omitted terms are nonnegative.
The raw pushes use integer numerators and common denominator
$\operatorname{den}(p)^{|w|+1}$; multiply the future term by
$\operatorname{den}(p)^{|w'|}$ before comparison. To speed up $T_w$
subtract the minimum entry, then accumulate subsequences with $j<k$
keeps in separate integer lanes. Each lane sums at most
$\binom{|w|}{j}$ shifted entries, so the chosen byte width prevents
carries. Each additional keep selects the indicated half of the previous
array. The $k$-th keep fixes the register independently of the exterior;
all more distant flags then contribute their total mass. Restore the
constant and compare with the direct recurrence for each length and
action. Integer square root plus one rounds up. For $|x|\le1/2$ a
degree-24 exponential sum plus $2/(2^{25}25!)$ bounds $\exp(x)$
above. Matrix iteration proposes
a vector only. The positive total numerator is divided by a lower
bound on $\ln2$. All published upper ceilings are checked after rounding.

### Packed raw comparisons

Write $p=D/L$, $J=L-D$, $B=2^{40}$. `guarded.cpp` uses $LB$ ticks
per nat. Individual log losses are rounded up on the $B$ grid before
multiplication by $D$ or $J$. The common constant (negative flag
entropy) is restored once per site. Add one nat to the predictor loss
and subtract the same constant outside the pushes. Add $2^{32}$ to
each potential numerator before pushing and subtract the shifted old
value. These shifts cancel exactly. Each stochastic step computes
$\lceil(Dx+Jy)/L\rceil$ on nonnegative integers. Thus all rounding
in a site or continuation term is upward.

For pairs form the entire table of one-step residuals first. For
equal actions compute the log saving using the integer numerators
$x,y$ of the two code masses above (common denominator $2^{46}$).
For $1\le z\le2^{47}$ write $z=2^e m$, $1\le m<2$. Bound
$B\ln z$ below by $e\lfloor B\ln2\rfloor$ plus a downward-rounded
linear interpolation of $\lfloor B\ln m\rfloor$ on the grid of
step $2^{-16}$. The grid floors are checked using both log endpoints.
The 32 interpolation fraction bits suffice since $e\le47$.
Concavity and $|(\ln m)''|\le1$ bound the error by
$47+1+1+B2^{-32}/8=81$ ticks. Use these lower logs at $x+y$,
an upper log at 2 and subtract both lower logs at $x,y$ **plus**
168 ticks. The maximum of this result and zero is still a lower
bound. Multiply by $DJ/L$ and floor to get a refund in $LB$ ticks.
Push the negative refund and the next residual after adding $2^{54}$
to each, then undo the shifts. Only the equal-action case earns a
refund. The final maximum is divided by two for pairs.

All signed accumulations use 64 bits except for the first panel
product before division. $L\le40$, shifted biases are
below $2^{33}$ before multiplication by $1024L$, and the site
array is checked below $2^{50}$. Intermediate prices, including
weighted pair starts, are rounded up separately to the $LB$ grid
and checked smaller than $2^{50}$ in absolute value. Each panel
multiplier is below $2^{28}$; $R\le9$ and the absolute factor is
at most 270. With $H=A/B'$ in lowest terms, $A\le8192$, the
first-entry numerator is at most $2^{28}\cdot40960\cdot A^2\cdot240$;
the checker uses a 128-bit intermediate before dividing by $A^2$.
Thus a single residual has magnitude below $2^{54}$ and the shifted
pushes fit with their rounding offsets. The refund is smaller than
the shift since its logarithm is at most $94\ln 2$ and $DJ/L\le10$.
As a check, the verifier also compares both first-leaf actions and
a maximizing action to arbitrary-precision subsequence calculations.

### Reconstructing the balanced rows

The compact recipes do not assume a precomputed potential. In
`middle.cpp` stop a raw prefix at the first length reaching its
`caps` entry, indexed by the number of bit changes and saturating at
the last index. The checker counts leaves and Kraft volume independently,
then checks each folded prepend. The `prior` generates selectors only:
push the positive array from the far end of the leaf, rounding and
clamping to at least one, then clip the proposed keep numerators to
$[1,16383]$ over $16384$. The site bound uses the actual deletion law,
not this auxiliary distribution.

Here one bit is $J=2^{23}$ ticks. Upper-round the log losses and the
negative binary entropy separately, and round each stochastic step up.
For a signed integer cost $g$, $g-\lfloor g/480\rfloor$ rounds
$\alpha g$ up. The correction above the larger of two scores in bits is
$\log_2(1+2^{-x})/480$ where $x$ is their absolute difference times
480. Round $x$ **down** to a multiple of $1/1024$ and cap at 22.
Ten upward square roots of $1/2$, upward products and the log
enclosure give upper entries. This bounds the increasing soft maximum
in both scores. Start the shifted potential at $7J$ and update it by
the floor of $5/8$ times the residual centered at the old first
potential minus $7J$, clipping to $[0,14J]$. The last pass checks the
maximum residual on **all** cells of this one potential before updating.
The iteration need not converge.

For the checked recipes the anchor denominator $M$ is at most 20.
The prior mass grows by at most $2^a$ per push; its checked upper
bound times $M$, with the rounding offset, fits an unsigned 32-bit
word. Selector ratios use 64-bit products. The predictor and selector
losses are at most $4J$ and $14J$. Thus the nonnegative pushes have
numerators at most $18MJ+M<2^{32}$, also covering shifted potentials.
The site cost lies between $-J$ and $18J$; differences and the centered
relaxation numerator have magnitude at most $200J<2^{31}$. The table
index uses $480\cdot1024/J=15/256$ with the difference clipped above
the saturation threshold. Signed right shift is floor division in
C++20. A negative log-pressure is divided by the **upper** endpoint
for $\ln2$ before the balanced coefficient is added.

## 5. Low deletion: signed openings on integer spans

The `o` and `n` certificates work directly at $d$, without the intermediate
channel. Put $r=d/s$. Pad the input on the right with zeros and
independent flags, so the trace continuation is all zeros. To bound
$H(D\mid X,Y)$, expose the true earlier flags as in Section 2. The
unread padded output is then known. For a raw prefix of length $k$
at the current site, form the tree of distinct subsequences, including
the empty word. At node $y$ let $a_y,b_y$ count embeddings dropping
and keeping that first site. With $j=k-|y|$, the emission probability
is $s^k r^j(a_y+b_y)$ and the keep fraction is $p_y=b_y/(a_y+b_y)$.
The checker constructs both counts for every word starting with zero,
using complement for the others. It verifies $p_y\le p_{yc}$ on every
edge by integer cross multiplication.

Pool nodes from the leaves upward. Each connected block uses its
weighted mean $q$ of the $p_y$, with weights $r^j(a_y+b_y)$. While a
child block has higher mean, merge a highest such child into the
current block and promote its children. Check that all remaining
child means are at most their parent's. Thus for any descendant $z$
of $y$, either $q_z=q_y$ or $p_y\le q_z\le q_y$: in the latter case
the whole block containing $z$ is below $y$. Use $q_z$ at the
longest tree prefix of the unread output. If the actual emission of
the $k$ sites was $y$, that prefix extends $y$. Given $X,y$, the
subsequent letters use fresh flags, so the first flag still has
fraction $p_y$. Binary cross entropy at $q_z$ cannot exceed that at
$q_y$. Pure blocks have zero cost on their possible outcomes.
Consequently the expected flag loss is bounded by $s^k K_k$, with

$$
 K_k=\sum_y r^j[-a_y\ln(1-q_y)-b_y\ln q_y].
$$

This calculation can use a different code at each depth. Use the
same upward-rounded $K_k$ whenever it reappears, including in a
subtraction.

For a function $f$ on $k$ letters, let $G_j f$ sum it over choices
of $j$ interior letters to omit from $k+j$ **marks**, retaining both
ends. For a list of positive integer roots $A$ put

$$
 L_A(i)=\prod_{a\in A}(1-i/a)=\sum_j c_j\binom ij,\qquad
 T_A f=\sum_j c_j r^j G_j f .
$$

Condition on retaining the current site. In the expectation of this
mark price, a particular raw $k$-tuple starting there and spanning
$k+i$ sites has coefficient $s^{k-1}d^i L_A(i)$. Indeed, among
the $i$ intervening extra sites, any $j$ can be retained and then
omitted; the factor $r^j$ cancels their change of probability.
All sums converge absolutely by geometric tails and finite degrees.
Adjacent pairs $(a,a+1)$ give a nonnegative product on the integers.
An extra root at one makes the product nonpositive on $i\ge1$;
in either case $L_A(0)=1$. Hence for nonnegative $f$ with paired
roots, or nonpositive $f$ with the extra root, the expectation is
at least $s^{k-1}f$ on the consecutive raw prefix.

Use depths $7,8,10,12,13,14$ for `o` and append 15 for `n`.
At the first depth apply the paired
opening to $K_7$. For each subsequent $k$ with predecessor $h$ form
$F_k=K_k-(1+r)^{k-h}K_h$ using the shorter prefix. Apply the paired
opening to $\max(F_k,0)$ and the opening with the extra root to
$\min(F_k,0)$. The starts of the pairs are in `OPENINGS`.
The checker computes $c_j$ by forward differences at zero; repeated
single omissions count each set $j!$ times, which is divided out.
For `n`, use the depth-12 pair starts also at depth 13 and
shift the last two lists one depth later. The sum $W$ of the
resulting prices uses at most $N=19$ or $20$ marks respectively.
Multiplying back by the retention probability $s$ and summing over
raw starts gives

$$
 H(D\mid X,Y)\le E\sum_{\text{actual marks}} W .
$$

Indeed the consecutive terms telescope to $s^k K_k$ at the last depth
site since $s(1+r)=1$. Padding just supplies the last few arguments
of the functions; no artificial mark is used as a starting site.

Apply the argument also to the reversed input and average. Reversal
preserves mutual information, and complete mark windows pair off
up to a bounded end cost. On the length-$(N-1)$ binary shift use edge
weights $\exp((W+W^{\rm rev})/2)$, identifying complementary histories.
The checker obtains the exponential above by dividing the exponent
by 16, using the degree-24 bound and squaring up four times; for
negative exponents it instead inverts a downward-rounded positive
series. The maximum row ratio for a positive vector on $2^{N-2}$
states gives $\Lambda$. Conditional cross entropy at fixed trace
length, then the length entropy bound of Section 3, now give

$$
 C(d)\le (s\ln\Lambda-h(d))/\ln2 .
$$

These are point estimates. They move to the right only by the
normalized transport below; no uniform polynomial fit is assumed.

### The stationary formulation for intervals

Let $\mu$ be a stationary raw law, $P$ its mark law sampled at
independent geometric spacings of parameter $s$. Conditioning on a
keep at the origin gives the same forward mark law, by independence
and stationarity. Write $e(x)$ for the first-flag entropy on a fixed
raw ray given its infinite trace. In nats the information rate is

$$
 s h(P)-h(d)+E_\mu e .
$$

Indeed the finite mask chain rule gives the corresponding sum of
first-flag entropies conditional on each remaining finite trace.
These entropies increase to $e$: revealing the last flag recovers
the shorter experiment; appending an independent tail simulates the
infinite one; and any fixed number of initial marks is available
with probability tending to one. Use bounded convergence and
Cesaro averaging. The entropy of the trace differs from that of
$\lfloor ns\rfloor$ marks by $o(n)$: specify the random count and
the unmatched suffix of expected length $O(\sqrt n)$. The supremum
over stationary inputs gives capacity by Section 7. Equivalently one
can concatenate independent blocks with a uniform random phase,
paying at most the count entropy per block and bounded end costs.

Put $a_*=\sum_{j\ge1}j\ln(j)/2^{j+1}$,
$A_1=1+(1-a_*)/\ln 2$ and $D(d)=1+d\log_2 d-A_1d$.
The checker bounds the series through 111 and uses $j^2$ for the
tail. Given $E_\mu e/s\le E_P W$, the target $D(d)+c d^2$
follows from

$$
 h(P)-\ln2+E_P W \le P_c(r)
 =a_* r+c(\ln2)r^2/(1+r)-r+\ln(1+r).
$$

Fit the pooling fractions at the midpoint of each odds interval
but evaluate the same rounded log losses at the actual odds.
The pooling proof works at all odds. In a depth difference $F_k$
replace its positive part by any constant $B_k\ge\max(0,F_k)$
valid on that interval; open $F_k-B_k$ with the extra root and
$B_k$ without. At each charged endpoint the checker finds $v>0$
with $\sum_{i\to j}\exp(\Psi_{ij})v_j\le 2v_i$. Thus
$h(P)-\ln 2+E_P\Psi\le0$ for **every** stationary mark law, by
the log loss argument. We interpolate these fixed-law inequalities,
not capacities, fitted vectors or optimizers.

### Closed intervals below and above one tenth

Take $c=1.741640$ on the 37 closed odds intervals
$[i/(72\cdot2^j),(i+1)/(72\cdot2^j)]$ for $j=8,\ldots,0$,
$i=4,\ldots,7$, bisecting the interval $(j,i)=(1,4)$.
In deletion probability this covers $[1/4609,1/10]$. Write
$r=(a+t)/b$, $|t|\le1$, so $a=2i+1$ and $b=144\cdot2^j$,
using the finer indices and denominator on the split interval.
The last nine intervals use depths/orders $(7,10),(10,7),(12,5),(14,3)$.
The first 28 use $(13,2),(16,1)$ if $j\ge5$ and $(13,4),(16,1)$
otherwise. Here an order one opening has just the root 1 on the
negative part and no roots on the positive part.

The latter depth-16 refinement is optional **per raw prefix**.
For each nonconstant zero-headed 13-bit word selected by
`two_paths(13,14)` and its complement use the new bill on all
eight extensions. Elsewhere set the difference $F_{16}=0$,
retaining the shorter bound, not discarding any input. For a
constant prefix of length $m=13$ use a run correction instead.
Write $F(i)=i\ln i$, $F(0)=0$,
$R(i)=F(i)-F(i-1)$. For initial run length $l\ge m$ and $K$
drops there, $E h(K/l)\le dR(l)$ since $h(x)/x$ decreases.
From observed initial run length $N'$ predict a drop by
$d^2+(1-d^2)(1-N'/l)_+$. Since $N'\ge l-K$, the extra loss on
a keep is at most $-\ln(1-d^2)\le1.1d^2$. Extra loss on a drop
requires deletion of the first opposite bit too, costing at most
$2d^2\ln(1/d)$ in expectation. Also $e\le d(1+\ln(1/d))$.
With a keep imposed, mark run length $L$ dominates
$J=1+\operatorname{Bin}(l-1,s)$. By $R(j+1)-R(j)\le2/j$
and $E(1/J)=(1-d^l)/(ls)$, $E[R(l)-R(J)]\le2r$.
At lower deletion endpoint $d_-$ replace the constant prefix bill by

$$
 r(1+r)^{m-1}\big[R(m)+r(3.1+2\ln(1/d_-))\big].
$$

Add directly on marks the affine price $rT(L)$, with $T=0$
through $m$, $T(j)=R(j)-R(m)$ up to 51 thereafter, and
$T(j)=1+\ln(1/d_-)-R(m)$ from 52 on. This covers the capped
excess including constant rays. Initial and ending run lengths have
the same tails by stationarity, so the shift can remember the ending
age through 52. No curvature allowance is needed for this term.

For $1/10\le d\le1/5$ take $c=1.84$, $b=144$ and
$a=17,19,\ldots,35$. Use $(6,10),(8,9),(10,7),(12,5)$
with `HIGH_ROOTS`. The ten intervals meet exactly.

In either construction, bound a centered polynomial by its constant
plus the absolute sum of higher coefficients to choose $B_k$.
Set $B=3/4$ on the first 37 intervals and $B=1$ on the last ten.
Since $P_c''(r)=(2c\ln2-1-r)/(1+r)^3\le2B$, its chord exceeds
it by at most $B(1-t^2)/b^2$. For $W=\sum w_jt^j$ the quadratic
contributes $-w_2(1-t^2)$ above its chord, and each higher power
differs from its chord by at most one by parity. Add
$\max(0,B/b^2-w_2)+\sum_{j\ge3}|w_j|$ to $W-P_c$ at **each**
endpoint, rounding the addition up and the subtracted budget down.

The signed polynomial calculation evaluates at the formal variable
$2^{640}$ and recovers coefficients by centered remainders. To
exclude carries, bound the sum of absolute coefficients. After
clearing denominators the combined weight per letter is at most
$36864+36<2^{16}$, the span at most 17 (allow one extra degree
for a constant run), and the rounded log losses below $2^{106}$
ticks. Allow factors $2^4$ for differencing and repair, $2^{17}$
for omissions, $2^{11}24^{11}$ for forward
differences, $2^{56}$ for the common root product multiple and
$2^8$ for summing. Even an additional factor $11!$ before exact
division leaves the bound below $2^{639}$. The explicit constant-run
replacement has smaller coefficients by the binomial theorem.

### Dyadic tail to zero

Take $2^{-q-1}\le d\le2^{-q}$, $q\ge q_0$, $n=4q$.
The row below gives the constants checked by `tiny_band`;
write $r_0=1/(2^{q_0}-1)$.

| $q_0$ | $a$ | $b$ | $\rho$ | $g$ | $\eta$ | $c$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 1.0013 | .807 | .5006 | .0015 | .001 | 1.730359 |

Let $e_k$ denote first-flag entropy given the trace of $k$ sites.
Revealing the last flag shows $e_k-e_{k-1}$ is conditional mutual
information between endpoint flags. Group embeddings by text and
number $j$ of drops. Write $S_{kj}$ for the sum over texts of
total mass in embedding counts times mutual information of their
two-by-two endpoint tables. The increment is
$s^k\sum_j r^j S_{kj}$; the single-drop term is
$A_k=S_{k1}=(R(k)-R(k-1))1_{\rm constant}$ since moving one
drop preserves the trace only within a run. Use the order-two
opening with roots 1 and 2 on $A_k$, order zero on higher shells:

$$
 E_\mu e_n/s\le rE_P R(\min(L,n))+r^2 E_P V,\quad
 V=\sum_{k=2}^n\left[-G_1 A_k+r G_2 A_k+
                       \sum_{j=2}^{k-1}r^{j-2}S_{kj}\right].
$$

The displayed positive and negative sums separately are at most
$1.05 n(1+\ln n)$. Indeed the negative magnitude is at most
$nR(n)$ and the second omission costs at most $rn^2R(n)/2$.
For the remaining sum lift each increment by $(1+r)^{n-k}$
with nonnegative coefficients. Forgetting the text given the
count bounds coefficient $j$ of $s^{-n}e_n$ by
$\binom nj h(j/n)\le\binom{n-1}{j-1}(1+\ln n)$. Sum from
$j=2$ to get at most $n(1+\ln n)(1+r)^{n-2}$ after division by $r^2$.

Use renewal weights $w_j=2^{-j}\exp(rG(j)-\lambda j)$ with
$G(j)=\sum_{i=1}^j R(\min(i,n))$ and $\lambda=a_*r+br^2$.
They sum to at most one: $G(j)\le F(j)$ bounds the linear
contribution by $-2br^2$; the remainder is at most
$2r^2\sum_j\rho^j(G(j)-(a_*+br)j)^2/4<2br^2$.
Here $\exp(r(1+\ln n))\le2\rho\le a$, and the checker uses
$.893<a_*+br<.894$, $\ln3\le G(j)/j\le\ln j$ for $j\ge3$,
and the $j^4$ tail from 100. At age $i$ stop with probability
$1/v_i=w_i/\sum_{j\ge i}w_j$. Successive weight ratios bound
both transition probabilities between $(2-a)/2$ and $a/2$.
The log transition is at least
$-\ln2-\lambda+rR(\min(i',n))+\ln v_{i'}-\ln v_i$ for new age
$i'$ (equality on a continuation). Telescoping leaves

$$
 h(P)-\ln2+rE_P R(\min(L,n))\le\lambda-\delta,\qquad
 E_P B\le k\delta/t+\sup_i\ln E_i\exp(tB)/t .
$$

Here $\delta$ is mean conditional relative entropy to this forecast
given the entire past. The second inequality for a next-$k$ function
$B$ and $t>0$ is the entropy inequality from the same past, costing
$k\delta$ by the chain rule; $E_i$ starts the forecast at age $i$.

For fair letters, the bound used for positive shells is

$$
 E_0 S_{kj}\le
 2^{j+1-k}\binom{k-2}{j-1}\binom{k-1}{j-1}/j .
$$

In an endpoint table with entries $x,y,z,u$ in row order, $yz-xu$
counts strictly separated embedding pairs: swapping tails at the
first interior tie cancels $xu$. Chi-squared divergence bounds
mass times mutual information by twice this determinant, since
each nondegenerate marginal product is at least both the determinant
and total minus one. Reflection at the first order violation leaves
$\binom{k-2}{j-1}^2-\binom{k-2}{j-2}\binom{k-2}j$ choices of the
two interior deletion sets. This equals the binomial product divided
by $j$ above. The $k-j$ matched equalities point strictly forward
with in-degree and out-degree at most one, costing $2^{j-k}$ under
fair letters. For $j=2,k\le26$ enumerate the two-root chains
instead, pricing their tables by directed logs and verifying the
summed determinant $(k-1)(k-2)$ over zero-headed words.

Upper-bound each positive fair mean of length $k$ by multiplying by
$a^k$; lower-bound the negative magnitude through $k=20$ by
$(2-a)^{k+1}E_0 G_1 A_k$. Here
$E_0 G_j A_k=\binom{k+j-2}j2^{1-k}(R(k)-R(k-1))$.
The two-drop bound from 27 has ratio below $3/5$. Higher drops use
$r_0$ through length 80, then $(2a/r_0).55^{k-1}$ by squaring
the binomial sum at $\sqrt{2r_0}$. The second omission costs
at most $r_0 a^4/(1-a/2)^3$. Call these bounds $P_+,P_-$.
With $t=2(n+2)$ we have $|tr^2 V|\le g$, so
$\exp(x)\le1+x+\eta|x|$ in this range. The entropy inequality
gives $E_P r^2 V\le\delta/2+r^2 J$ where
$J=(1+\eta)P_+-(1-\eta)P_-$.

For the remaining error draw two independent posterior masks given
the ray and marks. Swap prefixes at the first equal-count cut by
$n$. Conditional on counts and tails this involution preserves
weights and both counts at $n$. The new first flag agrees with an
independent copy except on nonmeeting, of probability $p_x$ after
averaging marks. Thus its conditional information with its own
count is at most $h(p_x)$ by disclosing the disagreement bit.
Giving the count recovers the finite trace, so $e-e_n\le h(p_x)$.
Let $U_{nj}$ count lagging masks with $j$ drops admitting a strictly
leading prefix match. Each averaged posterior marginal is fresh:
$p_x\le2s^n\sum_j r^j U_{nj}$. The lagger drops site one, the
leader keeps it and drops at most $j-1$ sites. The same forest count
gives $E_0 U_{nj}\le2^{j-n}\binom{n-1}{j-1}\sum_{i<j}\binom{n-1}i$.
Use the tangent bound $h(p)\le n(\ln2)p+2^{-n}$ and set

$$
 B=\min\{s^{-n}h(d),\ 2n(\ln2)\sum_j r^j U_{nj}+s^{-n}2^{-n}\}.
$$

Consecutive retentions alone give $E_\mu(e-e_n)/s\le E_P B$.
Bounding the last binomial sum by $n^{j-1}$ yields
$E_0B\le[4n(\ln2)r\exp(2n^2r)+s^{-n}]2^{-n}<3\cdot2^{-n}$.
Use $t=2n$, $tB\le1/2$ and the actual forecast distortion
$\exp(nr(1+\ln n))<5/4$ to obtain
$E_P B\le\delta/2+8\cdot2^{-n}$. The checks at $q_0$ suffice:
maximal odds more than halve at each step while each of
$n,n+2,1+\ln n,1+q\ln2$ grows by at most $12/11$.
At the lower dyadic endpoint $8\cdot2^{-n}/r^2\le32/2^{2q_0}$.
The two charges exhaust exactly the available $\delta$. The checker
finally verifies

$$
 \big[(b+J+32/2^{2q_0})(1+r_0)+1/2+r_0/6\big]/\ln2<c .
$$

This gives a uniform upper bound, not a Taylor coefficient.

## 6. Lower bounds and transport

For independent fair input bits, $H(Y)\ge ns\ln2$. Conditional on
the raw text and the number of keeps in each run, the flags are uniform
within runs and the output is determined. A length-$m$ run with $j$
keeps saves $\log_2\binom mj$ bits of mask ambiguity. The limiting
density of complete length-$m$ runs is $2^{-m-1}$, by fixing the two
boundary transitions and $m-1$ nontransitions. Keeping only $m\le28$
gives the lower

$$
 s-h_2(d)+\sum_{m=2}^{28}2^{-m-1}
 \sum_{j=1}^{m-1}\binom mj s^j d^{m-j}\log_2\binom mj.
$$

To see achievability, concatenate independent copies of a fixed length
$n$ input law. For $r$ blocks test the product information density
against $r(I_n-\delta)$ in bits, trying all at most $(n+1)^r$ output
splits. The true split passes with probability tending to one by the
law of large numbers. For each fixed split a wrong independent word
passes with probability at most $2^{-r(I_n-\delta)}$ by the likelihood
ratio expectation (reject zero marginal). A union bound gives every
rate below $(I_n-\log_2(n+1))/n$ as $\delta$ decreases. A final
partial block costs at most another factor $n+1$ in the list of splits.
Let $n$ grow. This argument and Fano with independent split lengths
or subadditivity of maximum block information identify capacity with
the limit of maximum block information per bit: for the upper, reveal
each block trace, use output subadditivity and conditional independence.

For $a\le b<1$ first retain with probability $(1-b)/(1-a)$, then use
deletion $a$. Revealing intermediate length and bounding conditional
information by its length-specific maximum gives
$C(b)/(1-b)\le C(a)/(1-a)$: for all lengths the maximum at $a$
is at most length times $C(a)+\epsilon$ plus a constant by the limit
just proved. Thus normalized uppers travel right and lowers left.
Testing every overlapping pair suffices for the whole real interval.
The other lower inputs are the quartic and half-deletion statements
identified in the table. No finite sequence of these computations
implies an exponential approximation theorem.

## 7. Formal scope

The separate Lean proofs `DeletionCapacity.Upper.ThreeQuarters.sharpened`
and `DeletionCapacity.Upper.BelowFifth.sharpened` give, respectively,
$C(d)\le(208220991/10^9)(1-d)$ from $3/4$ and
$C(d)\le(19898959/10^8)(1-d)$ from $4/5$, through $d=1$.
`BelowFifth.signed_limsup` and `BelowFifth.limsup_lt` concern
the normalized left upper limit, not the rate at complete deletion.
`Routing.two_anchor` requires two valid input envelopes. These
proofs use their own hypotheses and finite witnesses.
`Upper.Bounds.all_d` takes the minimum over survival, six certified
transports and the routed bounds. In particular, routing between
$a<b$ at $a<d<b$ uses survivor fraction
$t=(b-d)(1-a)/((b-a)(1-d))$ from the first route. The normalized
charge is $t S_a+(1-t)S_b+h_2(t)$ for certified coefficients $S_a,S_b$,
not linear interpolation. `Upper.SignedConverse` proves a reduction
for signed energies subject to its row and mark tests.
`Upper.IntermediatePricing.Invoice.certified` is a reduction requiring
the specified raw, exterior, intermediate and mark tests. It does not
check the stopping-leaf strengthening or these concrete banks.
The finite Pascal and thinning tests in `Upper.PhysicalGap`
are distinct from verifying the concrete matrices above.
Neither the sharper numerical table nor the analytical argument above
is certified by a kernel audit of those declarations.

### Infinite memory of every attaining stationary law

`Structural.Information` identifies the operational and information
rates and proves stationary attainment. For each real $0<d<1$,
`Structural.part1_operational` gives an attaining law and, for
**every** attaining stationary law $\mu$, the following conclusion.
At each finite raw word $z$ of positive cylinder probability,

$$
 K_z(x,y)=\mu(xzy),\qquad x,y\text{ arbitrary finite binary words},
$$

has no finite rank bound over the reals. `marker_minors` exhibits
existence of a nonzero minor of every size, not nonvanishing of
every minor. The empty word is supported and gives the ordinary
predictive matrix. A null marker would give the zero matrix; a
marker in the trace is a different question. There is no ergodicity
or full-support premise. `part1AnalyticInputs` supplies the cut
bound, score tail and `gapBill` to the rank argument; the latter
compares two filling laws with a common, possibly correlated exterior.
These are proved inputs, not assumptions on the user of the theorem.

Finite bit order and finite hidden-state presentations are excluded.
The run-length result excludes any fixed number of previous exact
lengths, also allowing a fixed finite set of labels, without a length
cutoff. The run argument uses supported raw markers, not an assumption
that the ordinary predictive rank of a run model must be finite.
`marker_gap` fixes the marker, a positive mass floor and a rank bound;
`run_gap` fixes the order and number of labels. Their strict losses
are existential, not effective estimates as memory grows.

### Window convergence is a separate question

`Structural.WindowHierarchy` defines $a_j,b_j$ as successive entropy
increments in bits for the first $j$ marks, respectively without
and with the whole input given. Put
$A_j=\sup_\mu s(a_j-b_j)$ over stationary inputs. Its `operational`
theorem gives $A_j\downarrow C(d)$ with
$0\le A_j-C(d)\le\log_2(1+j)/j$ for $j\ge1$.
For the penalized two-horizon statistic $\theta_m$ defined there,
`theta_bounds` gives
$s\theta_m^2\le A_m-A_{2m}\le s(2\theta_m-\theta_m^2)$.
`exponential_iff` equates exponential decay of the upper error
with that of this statistic. It does **not** establish either decay,
an exponential two-sided bracket, or polynomial-time evaluation.
