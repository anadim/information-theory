# Arc descriptions, distributed rate-distortion and private feedback

All source and channel alphabets are finite. Reproductions are finite
except for the explicit log-loss problem. Logarithms are binary,
$`h_2`$ denotes binary entropy, rates are log range sizes per use,
and $`[x]_+=\max(x,0)`$. Take closures with vanishing
rate slack. Source constraints are **separate** upper bounds on
expected per-letter losses, also with vanishing slack. Channel errors
are joint errors, averaged over independent uniform messages and channel
draws (A), unless maximal over message tuples (M) or identically zero
on the support (Z) is specified. Codes are unassisted and deterministic
once their designs have been fixed.

| Problem | Conclusion | Scope of the contribution |
|---|---|---|
| One description per arc, plus a common one | Full budget region (1); equal-source minimum $`(a+\beta)R_X(D)`$ | Specific reduction, not general multiple descriptions. The index cost is not eliminated. Perfect fair-bit books converge from above; (4) refines the finite converse. |
| Separate encoders, one decoder | Under conditional independence given the decoder's side data, the closed joint-loss region is computable even on a binding face | The identity and auxiliary sizes have classical precedents. Separate refinements: the finite error guarantee, parity evaluations and one total surcharge (7). Beyond independence the bracket need not collapse. |
| Capped helpers and a hidden target | Computable interval (8a) for lossless direct rate, testing and log loss; exact under independence given the target and side data | Keeping the helper caps differs from keeping the direct cap (8c). The midpoints are estimates, not coding theorems. |
| One-sided private generalized feedback (GF-MAC) | Own-input observation marginal: A sum and a cone of prices; deterministic observation: A/M first axis; fixed partition: A region | The sum, relay and cribbing formulas have classical reductions. Even on the first slice the A first axis is not uniformly computable. The two-slot example (9b) has a sharp two-user finite success law. |

Computable means uniform to requested absolute accuracy on explicit
rational data, using finite rational Hausdorff nets in the sup norm
for compact sets. It does not mean exact equality testing, polynomial
running time, or that any finite design attains a limiting optimum.

## 1. Multiple descriptions with singleton and row demands

Let $G$ be a finite loopless digraph on $`v\ge1`$ vertices, $a$ its arc
count, $`N_i=\{j:i\to j\}`$. The direction means *receiver $i$ knows
word $j$* in the associated index problem. Its broadcast cost for
independent words of widths $`x=(x_i)`$ bits per unit is $`\beta_G(x)`$;
$`\beta=\beta_G(\mathbf1)`$, not its reciprocal. See [I1-I4] below.

There is **one** encoder of the independent memoryless sources
$`X_1,\ldots,X_v`$. It produces a common description $J$ and one
separately charged description $`L_{ij}`$ per arc. There is no external
side information:

* $`L_{ij}`$ **alone** must reproduce $`X_j`$.
* $`(J,L_i)`$, where $`L_i=(L_{ij}:j\in N_i)`$, must reproduce $`X_i`$.

Descriptions can be arbitrary functions of **all** the source words.
If several demands use the same subset, impose them all. Use the same
bounded loss and feasible ceiling $`D_i`$ at every demand for $`X_i`$.
Here each $`d_i`$ is a function of that one source letter and its
own reproduction, not of the whole tuple. The lossless access
pattern belongs to the independent distributed source coding
networks of [M3], with **full** source access at the description
maps. It differs both from external side information [I4,M4]
and from the local observation constraints of Section 2.
Put $`r_i=R_{X_i}(D_i)=\min_{\mathbb E d_i\le D_i}I(X_i;\widehat X_i)`$,
or $`r_i=H(X_i)`$ for lossless recovery with vanishing block error [S1].

**Theorem 1 (arc budgets; [N4, (55), (56b)]).** For common budget $R$ and private budgets
$`c_{ij}`$ the exact closed region is

```math
c_{ij}\ge r_j,\qquad R\ge\beta_G(t),\qquad
 t_i=\left[r_i-\sum_{j\in N_i}(c_{ij}-r_j)\right]_+ .          \tag{1}
```

Consequently the minimum sum, **per vector source letter**, is

```math
\begin{aligned}
 R_{\rm sum}^{\min}&=\sum_{i\to j}r_j+\beta_G(r)
 =\sum_j\deg^-(j)r_j+\beta_G(r),\\
 \boxed{R_{\rm sum}^{\min}=(a+\beta)R_X(D)}
 &\qquad\text{for independent identical copies and targets}.
 \end{aligned}                                               \tag{2}
```

For example, fair bits under Hamming loss give
$`(a+\beta)(1-h_2(D))`$ for $`0\le D\le1/2`$ and zero above that range.

### Index cost and simultaneous thinning

Let $`A_G(m)`$ be the largest size of a set of binary tuples of integer
widths $`m_i`$ on which agreement on $`N_i`$ implies agreement at $i$,
for every $i$. Width zero means a singleton. Write

```math
\gamma_G(x)=\lim_{l\to\infty}l^{-1}\log A_G(\lfloor lx\rfloor),
 \qquad \beta_G(x)=\sum_i x_i-\gamma_G(x).
```

Concatenation and padding give superadditivity for the log sizes.
Adding $d$ bits increases log size by between zero and $d$: for the
upper bound freeze the added bits at their most frequent joint value.
Thus both limits are monotone, 1-Lipschitz in $`\ell_1`$, and homogeneous
by integer subsequences, rational scaling and continuity.

For uniform independent words the successfully decoded part of each
broadcast fiber is such a storage set. Conversely, if the cube size
is $W$ and the maximum storage size $A$, then
$`\lceil(1+\ln W)W/A\rceil`$ independent uniform XOR translates miss
fewer than one point in expectation. Fix a cover, send the translate
index and undo the shifts. This proves the broadcast interpretation
for zero and vanishing average error, with a **zero-error** direct
code usable even on nonuniform inputs. This is classical storage /
index duality [I2,I3].

The following repair argument is useful even without independent
coordinates. Allow a finite list of requests $`i\leftarrow S`$,
$`i\notin S`$, using those requests to define storage. If
$`H(Z_i\mid J)\le b_i`$, $`0\le u_i\le b_i`$ and
$`H(Z_i\mid J,Z_S)\le u_i`$ at each request, then

```math
H(Z_{[v]}\mid J)\le\sum_i u_i+\gamma_G(b-u).                 \tag{3}
```

For a rational law take a large denominator multiple $l$ and fix a
word of $J$-type $`p_J`$. The conditional joint type contains
$`2^{lH(Z_{[v]}\mid J)-o(l)}`$ tuples. In coordinate list $i$, of
size $`B_i\le2^{lb_i}`$, retain a uniform subset of size
$`\max(1,\lfloor B_i2^{-lu_i}/(2c)\rfloor)`$ independently across
lists, where $c$ is at least one and at least the number of requests.
Each tuple survives with probability at least
$`(4c)^{-v}2^{-l\sum_i u_i}`$. Given its survival, a **different**
value of coordinate $i$ survives with probability at most
$`2^{-lu_i}/(2c)`$ by sampling without replacement; a singleton has
no rival. At fixed side words there are at most $`2^{lu_i}`$ candidate
values by conditional type counting. Delete any survivor with a
surviving rival at any request. In expectation at least half the
expected survivors remain. They form storage, with each list fitting
in $`\lceil l(b_i-u_i)\rceil`$ bits. Divide the log bound by $l$ and
pass to the limit. Approximate general finite laws by rational laws
with vanishing upward slack in both bounds. A coordinate is thinned
once, not once per request.

If the request bounds are not known to hold, raise each $`u_i`$ to
the maximum of itself and the actual conditional entropies for
that coordinate. This stays below $`b_i`$. By monotonicity of
$`\gamma_G`$, adding just
$`\sum_i\max_{i\leftarrow S}[H(Z_i\mid J,Z_S)-u_i]_+`$
to (3) suffices (empty maximum zero). This also implies the
per-request penalty version [N4, (56a)].

### Proof of Theorem 1

At blocklength $n$ let $`Z_i=X_i^n`$ and temporarily take the rates to
be actual log sizes divided by $n$. Evaluate $`r'_i`$ at the largest
achieved mean loss among the demands for $i$. Each reconstruction has
information at least $`nr'_i`$ about $`Z_i`$: use temporal independence,
subadditivity of conditional entropy, and convexity of the scalar
rate-distortion function. For lossless demands use $`H(X_i)-o(1)`$
clipped at zero by the error-indicator bound. Therefore

```math
\begin{aligned}
 H(L_{ij}\mid Z_j)&\le n(c_{ij}-r'_j),\\
 H(Z_i\mid J,Z_{N_i})&\le n(H(X_i)-r'_i)
                         +\sum_{j\in N_i}H(L_{ij}\mid Z_j).
 \end{aligned}
```

The first line uses the singleton demand. For the second, adjoin the
outgoing row, then use the vertex demand. Set $`b_i=nH(X_i)`$ and
$`u_i=b_i-nt'_i`$ with $`t'`$ from (1) at $`r'`$. The trivial bound $`b_i`$
handles the positive-part truncation. By independence and (3),

```math
\sum_i b_i-\log|\mathcal J|\le H(Z_{[v]}\mid J)
 \le\sum_i b_i-n\beta_G(t').
```

For prescribed ceilings and budgets with slack $`\epsilon`$, lower
bound $`r'_i`$ by $`R_{X_i}(D_i+\epsilon)`$ and upper bound each actual
$`c_{ij}`$ by its budget plus $`\epsilon`$. Both changes can only decrease
$`t'_i`$. Right continuity at feasible ceilings (compactness of test
channels) and continuity of $`\beta_G`$ give (1).

Equivalently, here the independent inputs permit the **packing
argument** of [I4, Theorem 2]: use independent random books of
repeated $`Z_i`$ letters with broadcast $J$ applied coordinatewise.
Receiver $i$ knows its neighbors' book indices, hence their words.
A wrong word is independent of the true $`(J,Z_{N_i})`$ sequence,
so each active receiver can pack below
$`I(Z_i;J\mid Z_{N_i})\ge nt'_i`$ at broadcast cost $`\log|\mathcal J|`$
per repetition, up to rounding after concatenation. Use one entry
for zero rates. This uses their proof, not the auxiliary-size
restriction in their theorem statement: the $`Z_i`$ need not fit
in the alphabet of $J$.

Conversely compress each source once at rate approaching $`r_i`$.
Send the entire index of $j$ on every $`i\to j`$. Split as much of
index $i$ as fits into its row's excess capacities. Broadcast all
remainders by a zero-error unequal-width index code: each receiver
can compute its neighbors' remainders from their entire indices.
Use one source block per encoder design and pad its indices, allowing
vanishing private overhead. The translate bound applies at the
actual integer residual widths: an extra $`\delta`$ per letter on
each residual index costs at most $`v\delta`$ publicly, apart from
the vanishing log-cover overhead. In the lossless case only the
finitely many scalar source errors need to be union-bounded.
This also works at $`r_i=0`$. Finally $`\beta_G(r)-\beta_G(t)`$ is at most
$`\sum_i(r_i-t_i)`$, bounded by the total excess; no excess improves
the minimum sum. Setting every arc at its singleton rate proves (2).

**Tests of the hypotheses.** On $`1\to2`$ the index cost is $`r_1+r_2`$
by acyclicity (recover word 2 first); the sum is $`r_1+2r_2`$.
Removing the singleton demands yields $`\sum_i r_i`$ for any graph:
pool all reconstructions for the lower bound and send everything in
$J$ for the upper. A limiting cap is not a finite elimination rule:
for fair bits $`L_{12}=(X_2^n,X_{11})`$ and
$`J=(X_2^n,X_{1,2:n})`$ meet all demands with limiting arc rate one,
but $`H(X_1^n\mid J,X_2^n)=1`$. With unlimited free private wires the
minimum common rate is only $`\sum_{i:N_i=\varnothing}r_i`$.

Pooling distortions changes (2). With a reciprocal pair and an
isolate, fair bits and Hamming loss, there are four demands on the
pair and one on the isolate. At pooled target $0<D<1/2$ use
$`D-\epsilon`$ on the pair and $`D+4\epsilon`$ on the isolate. This costs
$`3r(D-\epsilon)+r(D+4\epsilon)<4r(D)`$ for small positive $`\epsilon`$,
since $`r(d)=1-h_2(d)`$ and the derivative at zero in $`\epsilon`$ is
$`r'(D)<0`$. In contrast, with separate targets a uniform ternary
letter has $`R_X(1/3)=\log 3-h_2(1/3)-1/3=1/3`$ by the error flag
and symmetric test channel. Three disjoint graph copies thus read
out $`a+\beta`$ even at this interior distortion: storage multiplies
by products and projection. The formula transfers the index problem;
it is **not** a general precision algorithm for $`\beta`$ or a solution
of unrestricted multiple descriptions [M1,M2].

### Finite success, effective construction and linear encoders

**Fair-bit finite success.** At width $n$ let $p$ be the fraction
of input tuples with **every** demand correct. For
$`\Delta=\max_j\deg^-(j)`$ one has

```math
p^{1+a}2^{n(v+a)}\le p^{1+\Delta}2^{n(v+a)}\le
 |\mathcal J|\prod_{ij}|\mathcal L_{ij}|\ A_G(n\mathbf1).       \tag{4}
```

Here is a finite refinement by conditioning on success, **without**
assuming the words remain independent. If $p>0$, use that conditional
law for all entropies below, with $`Z_i`$ the $n$-bit words. For
each supported $J=j$ choose recovery functions independently, drawing
the value for side tuple $s$ from $`p(Z_i\mid j,Z_{N_i}=s)`$, arbitrarily
at null contexts. The simultaneous fixed points form storage. The
expected number of fixed points on the conditional support is
$`\sum_z\prod_i p(z_i\mid j,z_{N_i})`$ over supported tuples. Divide
the summands by $`p(z\mid j)`$ and average with that law. Jensen for
$`\log`$, then averaging over $j$, gives

```math
H(Z_{[v]}\mid J)-\sum_i H(Z_i\mid J,Z_{N_i})
 \le\log A_G(n\mathbf1).
```

On success $`(J,L_i)`$ determines $`Z_i`$, and crucially each
$`L_{ij}`$ **alone** determines $`Z_j`$. Thus

```math
\begin{aligned}
 H(Z_i\mid J,Z_{N_i})
 &\le H(L_i\mid J,Z_{N_i})\le\sum_{j\in N_i}H(L_{ij}\mid Z_j)\\
 &=\sum_{j\in N_i}\bigl(H(L_{ij})-H(Z_j)\bigr)
 \le\sum_{j\in N_i}\bigl(\log|\mathcal L_{ij}|-H(Z_j)\bigr).
\end{aligned}
```

Now $`H(Z_{[v]})=nv+\log p`$ and
$`\sum_j(n-H(Z_j))\le-\log p`$ by subadditivity. Thus the cost of
the marginal deficits, counted with indegrees, is at most
$`-\Delta\log p`$. Substitution proves (4); $`p=0`$ is trivial.

The power $`1+\Delta`$ is best possible as a function of maximum
indegree alone. Take $`\Delta`$ leaves pointing to a center. Send
only the leaves in $J$, use constant arcs and always guess the
center as zero. The graph is acyclic so $`A_G=1`$, and
$p=2^{-n}$ gives equality. This is not a claim of a sharp success
curve on every graph. Since $`\log A_G(n\mathbf1)\le n\gamma_G(\mathbf1)`$,
a sum shortfall $`\eta>0`$ below $`a+\beta`$ forces
$`p\le 2^{-n\eta/(1+\Delta)}`$. Raw arcs and the translate code attain
$`a+\beta`$ in the limit even with zero error.

**Formal scope.** For integer bit lengths the weaker $1+a$
bound and convergence of the optimum for allowed joint errors tending
to any $`\delta<1`$ are Lean 4 results
(`PureMultipleDescriptions.success_converse`, `tendsto_mdMinSumBits`).
`md_sumRate_eq` and `md_zeroDistortion_sumRate_eq` cover fair bits,
zero or vanishing block error and vanishing mean Hamming loss.
The indegree improvement, general arc budgets, general sources and
positive distortion are analytic, not included in these declarations.

**Printing codes versus computing the limit.** There is also a
uniform constructive Lean 4 result. For each $n$ keep all arcs raw.
In increasing widths $`0\le b\le nv`$ enumerate all common-word
tables on the $2^{nv}$ source tuples. Accept a table if any two
tuples with the same common word and the same row of side words
agree on the requested coordinate at every such row. Decode by
the first matching tuple. The identity table suffices at $nv$.
This bounded search is primitive recursive and returns the least
common width $`b_n`$ **with raw arcs**, not a claim of minimum
finite sum over all arc maps. The rates $`s_n=a+b_n/n`$ are upper
bounds converging to $`a+\beta`$ by the translate argument
(`primrec_mdPerfectBook`, `MDCodebook.build_spec`,
`MDCodebook.tendsto_buildRate`, `md_perfect_code_program`).

Strict upper tests are semidecidable: for integers $`k\ge0,d>0`$,
$`a+\beta<k/d`$ iff for some $`n\ge1`$,

```math
2^{nd(v+a)} < 2^{nk} A_G(n\mathbf1)^d .
```

This follows from the supremum formula for $`\gamma_G`$ and is the
storage test in `md_sumRate_lt_iff`. For a proposed positive
integer optimum $k$, search at precision $`p\in\mathbb N`$ for
$`n\ge\max(1,p)`$ with $`k\le s_n\le k+1/(p+1)`$. If $k$ is right
this always returns a perfect book; if wrong, convergence rules
out all sufficiently large $p$ (`MDCodebook.threshold_iff_synthesize`).
This is a **partial** search, neither a decider from one returned
book nor an effective convergence modulus.

**Linear encoders.** For independent uniform $`\mathbb F_q`$ sources
under symbol error, require every encoder map to be linear but allow
arbitrary decoders. Let $`\beta_q`$ be the exact vector-linear index
infimum in field symbols per symbol. The closed sum in those units is

```math
(a+\beta_q)[1-D/(1-1/q)]_+ .                                \tag{5}
```

Given linear observations each scalar coordinate is determined or
uniform. At achieved worst mean loss $D'$ at most
$`u=\min(n,\lfloor nD'/(1-1/q)\rfloor)`$ coordinates per demand are
undetermined. Each arc length $`l_{ij}`$ is at least $n-u$.
With $`K=\ker J`$ and coordinate projections $`P_S`$, put
$`B_i=P_i(K\cap\ker P_{N_i})`$, $`e_i=\dim B_i`$. These dimensions
are the row conditional entropies in field units, so the same arc
argument gives $`e_i\le u+\sum_{j\in N_i}(l_{ij}-n+u)`$.
Restrict coordinate $i$ to a subspace of dimension
$`n-\max(u,e_i)`$ disjoint from $`B_i`$ except at zero, by taking a
subspace of a complement. The common kernel restricted to their
product is linear storage: every difference vanishing on the
neighbors must vanish at $i$. Embed the restricted coordinates into
width $n-u$ by zero padding. Its dimension is at most
$`(n-u)(v-\beta_q)`$, by broadcasting cosets (trivial at width zero).
The restriction lost at most $`vu+\sum_i[e_i-u]_+`$ dimensions.
Subtract the resulting bound on $`\dim K`$ from $nv$ and add the arc
lengths; the excesses cancel, giving at least $`(n-u)(a+\beta_q)`$.
Time share exact linear codes with guessing for equality. In bits
the unrestricted scalar rate $`\log q-h_2(D)-D\log(q-1)`$ is strictly
below its endpoint chord for $0<D<1-1/q$. Since $`\beta\le\beta_q`$
by long-block alphabet conversion, linearity strictly loses there
whenever $`a+\beta>0`$ (automatic here: a receiver lacks its own
independent word). This holds even when $`\beta_q=\beta`$; it does
not require a scalar linear/nonlinear separation as in [I5].

## 2. Separate encoders and a common decoder

Let $`(T,S,O_1,\ldots,O_m)`$ repeat independently in time. Encoder $i$
sees only $`O_i^n`$ and produces $`M_i`$. The decoder sees $`(S^n,M)`$,
not $T^n$, and produces a finite letter $Z$ at each site. Impose $d$
bounded losses $`\ell_j(T,S,O,Z)`$ at ceilings $`D_j`$. A hidden $T$
can be averaged out given the **whole** $`(S,O)`$ letter; the other
sites do not alter its posterior (compare the indirect source
precedents in [S15]). Write $I=[m]$, $`B=I\setminus A`$,
$`r(A)=\sum_{i\in A}r_i`$.

**Theorem 2 (exact computable slice; compare [N4, Section 7.7]).**
Suppose for every supported $s$

```math
p(o\mid s)=\prod_i p(o_i\mid s).
```

Constant $S$ gives independent observations. The closed region at
$D$ consists of all nonnegative rates with

```math
\begin{gathered}
 r_i\ge I(O_i;U_i\mid S,Q),\qquad
 p(t,s,o,q,u)=p(t,s,o)p(q)\prod_i p_i(u_i\mid o_i,q),\\
 Z=\phi(S,U,Q),\qquad \mathbb E\ell_j\le D_j\quad(1\le j\le d).
 \end{gathered}                                               \tag{6}
```

In the convex hull one may take $`|U_i|\le|\operatorname{supp}O_i|`$
and $`|Q|\le m+d+1`$. These are sufficient, not claimed minimal.
For a single linear price and $d$ losses, $d+2$ shares suffice by
retaining only those $d+1$ coordinates. In particular the looser
$`|\mathcal O_i|+d+1`$ bound also suffices. Finite rational laws, losses
and ceilings permit a decision of loss feasibility and, when feasible,
two-sided nets for a compact generating region and computation of
every nonnegative rational weighted minimum. Add the positive orthant
to obtain the full rate region.

**Converse.** Take an independent uniform site $J$, set
$`Q=(J,S^{-J})`$ (the other side letters) and $`U_i=M_i`$. The other
observation tapes are independent across terminals conditional on $Q$
and independent of the current letter. Thus the kernels in (6) factor
without access to $`S_J`$. The decoder can produce its actual site
decision. Conditional independence in time yields

```math
\log|\mathcal M_i|\ge I(O_i^n;M_i\mid S^n)
 \ge\sum_t I(O_{it};M_i\mid S^n)
 = n I(O_{iJ};U_i\mid S_J,Q).
```

Bare time can fail when the other side letters correlate the messages.
Independence given an **unobserved** target is not this condition.

**Achievability and the general inner region.** For arbitrary
observations keep the product kernels but use the Berger-Tung cuts
$`r(A)\ge f(A)=I(O_A;U_A\mid S,U_B,Q)`$ [S2-S4]. In any order, the
corner charges $`I(O_i;U_i\mid S,U_{<i},Q)`$ satisfy every cut:
add all outside auxiliaries to the conditioning in the positive
output entropy; the entropy given $`O_i,Q`$ is unchanged. Suffix cuts
are equalities. Sorting nonnegative prices increasingly expresses
their objective as a nonnegative combination of suffix sums, so the
region is the convex upper hull of order corners with their losses.
Under the hypothesis of Theorem 2 the auxiliaries are independent
given $`(S,Q)`$ and all orders give (6).

For each fixed time share independently generate marginal $`U_i`$ books
at rates just above $`I(O_i;U_i)`$. Choose the first word of a rounded
conditional type on the kernel support. On a typical input the hit
probability per trial is $`2^{-n(I(O_i;U_i)+o(1))}`$ by type counting.
Given the input tapes and success the choices are independent uniform
within their conditional classes; refining joint counts by successive
sampling without replacement has conditional variance $`O(n)`$ per
cell. Hence the joint type, including the source and side data,
concentrates. Bin independently of selection and decode in order.
Against the **true** $`S^n,U_{<i}^n`$, the expected number of typical
candidates before selection is at most the book size times
$`2^{-n(I(U_i;S,U_{<i})-o(1))}`$ on typical side data. Each wrong
candidate shares the selected bin with probability the inverse bin
count. This avoids assuming independence after a trial was rejected.
The difference of the two exponents is the corner charge. Bound the
first decoding error. The sum of the absolute deviations of all
empirical losses from their intended means tends to zero in
expectation, so averaging fixes one design controlling all losses.
Concatenate fixed subblocks
for time sharing. No side data are supplied to the actual encoders.

**Finite hull (compare [S10]).** At one corner fix all kernels but
$i$'s. Fix also its positive-output posteriors $`p_u(o_i)`$ and
the associated decoder slices.
Vary their weights $`w_u\ge0`$ subject to
$`\sum_u w_u p_u=p_{O_i}`$. Recover each supported kernel row by Bayes'
rule. Conditional distributions given $u$ stay fixed. Earlier corner
charges are unchanged, the current one is a fixed entropy minus an
average over $u$, and each later charge averages both entropies.
Losses are affine too. Split the weights into vertices, each having
at most $`|\operatorname{supp}O_i|`$ positive entries by linear
independence of the active columns. Iterate for all terminals.
This preserves the vector **in convex combination**, not necessarily
by one shortened kernel. Affine elimination in $m+d$ coordinates
gives the stated time bound. The bounded generators are compact;
their upper hull is closed, justifying all limits.

**Computing an equality face without an interior promise.** First
test the rational linear constraints on raw decisions $`a(z\mid s,o)`$.
Every code induces such a channel at a random site. Conversely, full
reporting and time sharing among deterministic tables implement all
raw channels in closure. An empty slice means infeasibility, not zero
rate. For a feasible slice use this finite algorithm:

1. List deterministic decoder tables, orders and denominator $N$
   grids for all kernel rows within the above bounds. Mix the resulting
   corners subject to the **exact** rational mean-loss constraints.
   This is a rational polytope in the weights, not a test of individual
   grid points. Enumerate its vertices by active linear systems.
2. Each true row is a mixture of grid rows in its coordinatewise
   floor/ceiling box: a vertex of the box intersected with the simplex
   has at most one free entry, also on the grid by normalization.
   Mix these choices independently over rows and terminals as extra
   time shares. Multilinearity preserves all mean losses **exactly**.
   At a fixed share, total variation of the joint law changes by at
   most $`\delta=\sum_i|U_i|/(2N)`$. For $`\delta\le1/2`$ use
   $`w_L(\delta)=h_2(\delta)+\delta\log L`$ on an alphabet of size $L$,
   by coupling and the disagreement flag. Each rate changes by at
   most $`4w_L(\delta)`$ for $`L=|\mathcal S|\prod_i|\mathcal O_i||U_i|`$.
3. Use enclosing rational log intervals for the grid rates, with
   $`0\log0=0`$. For example, compare $`\log x`$ to $a/b$ for rational
   $x>0$ and integers $a,b$, $b>0$, by comparing $x^b$ to $2^a$.
   Minimize a linear price at the vertices, allowing
   the interval error and $`4\|c\|_1 w_L(\delta)`$ for the true weighted
   minimum. More explicitly, if $V^-,V^+$ are the minima of the
   lower and upper enclosed costs, use
   $`[V^--4\|c\|_1 w_L(\delta),V^+]`$. The upper end comes with the
   schedule minimizing the upper enclosure. For nets mesh the
   convex hull of the vertex rate images,
   add the orthant and clip coordinates at
   $`\lceil\log|\mathcal O_i|\rceil`$ (all generators lie in the box).
   Clipping is nonexpansive. Grid mixtures are genuine product points;
   Step 2 approximates every feasible generator from the true hull.
   Refining both meshes and intervals gives any requested accuracy.

This also computes the **inner** region for arbitrary observations,
including any specified finite superletter (divide rates by its
length). It does not decide exact membership at arbitrary rate caps.
Earlier LP approximation algorithms for side-information problems
[S11] and numerical distributed Blahut-Arimoto methods [S12] are
important precedents. Here the guarantee concerns the whole clipped
region at **simultaneous**, possibly binding, joint-loss caps. No
local-to-global convergence assumption is needed.

**Attribution and the role of joint decisions.** Gastpar [S3,
Theorem 6] treats separate distortions. For the identity itself take
the separator $X$ constant in Wagner-Anantharam [S4, Theorem 1],
put their independent mixer $`(W,T)`$ in the schedule (their $T$
is not our target) and, if needed,
split randomized decoder tables into deterministic ones. Their
singleton lower cuts become (6); their Proposition 1 gives the
reverse. To require the *same* reproduction in several tests one
can first apply this argument to each nonnegative weighted sum of
losses, a single test. Separation of the closed convex upper hulls
in rates and losses then gives the simultaneous statement. The
finite hull argument above is a direct posterior-weight proof,
not a priority claim for the auxiliary sizes [S10].

The indirect coding specialization with decoder side information
is also treated in [S12,S15]. Preserving just the individual $`(O_i,U_i,S)`$
marginals, as in Tang and Yang [S12, proof of Theorem 3, (26)-(27)],
does **not** in itself preserve the decoder condition (22).
For example let $`O_1,O_2`$
be independent fair bits, $`U_i=O_i\oplus N`$ with the same independent
fair mask, $`T=O_1\oplus O_2`$ and $S$ constant; a third encoder and
observation can be constant. The pair of outputs determines the parity. Independent
masks give the very same individual marginals but parity error
$1/2$. This is a warning about an inference, not an operational
zero-rate scheme: if the mask is put in $Q$, each conditional rate
is one. Both (6) and the grid algorithm keep a **common** schedule
and evaluate the joint law before averaging.

### A computable residual bound beyond independence

For fixed feasible $D$ let $`\mathcal A(D)`$ be the raw decision
polytope. A separator $V$ extends $`(S,O)`$ so that
$`p(o\mid s,v)=\prod_i p(o_i\mid s,v)`$. Draw it independently of $Z$
given $`(S,O)`$; it is not supplied to the terminals. Define

```math
K(D)=\max_{a\in\mathcal A(D)}\min_V I(V;O\mid S,Z),
 \qquad C(O\mid S)=\min_V I(V;O\mid S).
```

The latter is conditional multivariate Wyner common information [S5].
The chain rule gives $`0\le K(D)\le C(O\mid S)`$. Denote the operational
and product weighted minima by $`R_c`$ and $`B_c`$ respectively.

**Theorem 3 (one total surcharge).** Every operational $`(r,D)`$ can
be moved into the one-letter product region at the same losses by
some $`e\ge0`$ with $`\sum_i e_i\le K(D)`$. In particular

```math
0\le B_c(D)-R_c(D)\le\|c\|_\infty K(D),\qquad c\ge0 .         \tag{7}
```

This is one total increment, **not** an allowance per encoder or
permission to exceed fixed individual caps. $`B_c`$ is an achievable
upper cost. The midpoint of the resulting interval (truncate the
lower end at zero) is an estimator with error at most
$`\|c\|_\infty K(D)/2`$ before numerical rounding, not necessarily
achievable. In particular the guarantee is uniform over the
number of encoders; the size of $K$ itself is source dependent.

**Proof.** Attach independent extension coins at the sites of an
actual code. Use $`Q=(J,S^{-J},V^{-J})`$, $`U_i=M_i`$. The mixer $Q$
is independent of the current $`(T_J,S_J,O_J,V_J)`$; it does not
supply the current separator to any terminal. The other tapes
now give product kernels and the actual random-site decision. Put

```math
b_B=n^{-1}H(V^n\mid S^n,M_B)-H(V_J\mid S_J,U_B,Q)\ge0;
```

to see the sign, condition each chain-rule term additionally on the
other latent sites. Independence given $`(S^n,V^n)`$ gives

```math
\begin{aligned}
 nr(A)&\ge H(M_A\mid S^n,M_B)\\
 &= H(V^n\mid S^n,M_B)-H(V^n\mid S^n,M)
                         +\sum_{i\in A}H(M_i\mid S^n,V^n).
 \end{aligned}
```

The last summands dominate $`nI(O_{iJ};U_i\mid S_J,V_J,Q)`$ by the
same temporal inequality as before. At one site, adjoin $`V_J`$ to
$`O_A`$ in $`f(A)`$, which costs nothing by the kernels. This yields
$`I(V_J;U_A\mid S_J,U_B,Q)`$ plus those single-site terms. Thus

```math
r(A)\ge f(A)+b_B-b_I,\qquad
 b_I\le H(V_J\mid S_J,Z_J)-H(V_J\mid S_J,O_J)=I(V;O\mid S,Z).
```

For the last inequality retain only the site decision and side
letter in the positive entropy, and **give** current observations
in the subtracted entropy. The extension coin is fresh given them.

Minimize $`\sum_i e_i`$ over nonnegative repairs to the cuts. Each
positive increment belongs to a tight cut, or could be reduced.
Since $`f(A)=H(U\mid S,Q)-H(U_B\mid S,Q)-\sum_{i\in A}H(U_i\mid O_i,Q)`$
is supermodular, unions of tight cuts are tight. One cut therefore
pays for all increments and its deficit is at most $`b_I`$. In closure
take a subsequence of raw laws converging to a feasible $a$, and
use its minimizing separator on the entire subsequence. Continuity
and compactness of the reduced hull and increments give (7).

This estimates the cost of exposing the independent mixer in
the Wagner-Anantharam outer bound [S4]. Indeed, writing its two
mixer variables as $`(W,Q_0)`$ and $`Q=(W,Q_0)`$, the increase in
the separator part of cut $A$ is

```math
I(V;W\mid S,U,Q_0)-I(V;W\mid S,U_B,Q_0)
 \le I(V;O\mid S,Z).
```

For the inequality, the first term is at most
$`H(V\mid S,Z)-H(V\mid S,O)`$ by the decoder and extension Markov
conditions. The direct proof above keeps the same feasible raw
decision when choosing the separator, even for several losses.

**Effectivity, including a zero test.** For each $s$ decompose
$`p(o\mid s)`$ into product laws $`q_v`$ with weights $`x_v`$. At fixed
$a$ the objective there is
$`H(O\mid Z,s)-\sum_v x_v H_{q_va}(O\mid Z,s)`$. Take the compact
convex hull of the product-law/entropy graph, then a weight vertex
maximizing the subtracted average at the prescribed barycenter.
At most $`\prod_i|\mathcal O_i|`$ terms per $s$ suffice. The mixture
constraints are compact polynomial constraints independent of $a$.
For rational data, test intersection with closed rational mesh boxes
by real closed field decision [A1] and enclose entropies with the
preceding modulus. Mesh both spaces keeping **max then min**; uniform
continuity controls both extrema. Constant $Z$ gives $C$.

Average rational feasible witnesses for all possible positive entries
to get $`a_{\ast}`$ of maximal support. $`K(D)=0`$ iff a bounded separator
satisfies $`V\perp O\mid S,Z`$ for $`a_{\ast}`$. Indeed at each $`(s,z)`$
the posterior $`p(v\mid s,o)`$ must be constant over supported $o$
leading to $z$. Deleting edges preserves that property. Test the
conditional independence by cross multiplication of joint masses,
including zero cells, with the polynomial mixture constraints.
This is an exact test for **this bound** to vanish, not a necessary
criterion for Berger-Tung optimality. It includes the case where all
feasible decisions recover a deterministic separator given $S$; for
two observations one can take $`V=O_1`$ if $`O_1`$ is required losslessly
(compare [S4, Proposition 7] and [S6]). This also gives vanishing
**block** error in the direct construction: each active zero-loss
corner recovers the symbol on its entire support, and joint strong
typicality excludes every unsupported tuple at every site.
More generally if every
feasible decision permits recovery of such a deterministic $V$
with error at most $`\delta\le1/2`$, then
$`K(D)\le w_{|\mathcal V|}(\delta)`$ by the error flag. No actual
encoder need see $V$.

An elementary exact price regime is worth separating from this
estimate. With no side data or rate caps, a loss only on the first
observation, unit helper prices and direct price $`0<\lambda\le1`$,
the minimum is $`\lambda R_{O_1}(D)`$. Pool all messages for the
converse and use the direct encoder alone for equality. Neither
higher direct prices nor a direct cap are covered by this argument.

**Sharp coefficient and closure.** Let $X$ be fair, $`Y=X\oplus N`$
with independent Bernoulli$`(p)`$ noise, $0<p<1/2$, and demand parity
at vanishing mean error. At zero kernel loss every supported product
rectangle is monochromatic. Full support makes each a singleton, so
the product sum is $`1+h_2(p)`$. Operationally each terminal needs at
least $`h_2(p)`$: reveal the other word and bound the entropy of the
bit-error vector by $`nh_2(D_n)`$. Apply the same binary linear syndrome
to the two words; subtraction gives the noise syndrome. With
$`\lceil n(h_2(p)+\epsilon)\rceil`$ random rows each typical rival
collides with probability two to the negative row count, so a union
bound over the typical noise set gives vanishing block error [S7].
The gap is $`1-h_2(p)`$ while $V=X$ gives $`K\le1`$. Thus the coefficient
one in (7) cannot be reduced uniformly, by $`p\downarrow0`$.

The rectangle obstruction holds also at **every fixed superletter**
with exact zero kernel loss. For general observations the operational
formula is $`\lim_{\delta\downarrow0}\inf_{n\ge1} B_{c,n}(D+\delta\mathbf1)`$
(compare the multiletter descriptions in [S10]),
where the product optimization uses $n$-letter inputs and normalized
rates and losses. Codes give point-mass superletter kernels; repeating
superletters and diagonalizing proves the reverse (corner rates stay
bounded even at zero prices). Neither dropping the outer limit nor
inferring a computable stopping length is justified.

### Evaluating joint losses: simultaneous parity demands

For independent bits $`X_i`$ without side data write
$`a_i=|\mathbb E(-1)^{X_i}|`$. For any family of nonempty sets $A$ ask
for each parity $`\bigoplus_{i\in A}X_i`$ under its own bit-error cap.
The exact rate/loss region is the upward closure of the convex hull
of the following points, for $`a_i\le b_i\le1`$:

```math
r_i=H(X_i)-h_2((1-b_i)/2),\qquad d_A=(1-\prod_{i\in A}b_i)/2 . \tag{8}
```

At one share take $`b_i=\mathbb E|\mathbb E[(-1)^{X_i}\mid U_i]|`$.
Posterior signs multiply, so the Bayes parity errors have the displayed
form simultaneously; concavity of $`h_2`$ bounds each rate from below.
For equality write $`X_i=\widehat X_i\oplus N_i`$, the flip noise
independent of the guess with probability $`(1-b_i)/2`$. Give the guess
signed bias $`\mathbb E(-1)^{X_i}/b_i`$ (arbitrary when $`b_i=0`$).
Use the resulting reverse conditional law of the guess given the
source as each kernel and take parities of guesses. Apply (6).

For one parity of $k$ fair bits, prices $`w_i>0`$, put $z=1-2D$,
$`g(b)=1-h_2((1-b)/2)`$. Use silence for $`D\ge1/2`$. Otherwise take
the lower convex envelope of
$`F(z)=\min_{\prod b_i=z}\sum_i w_i g(b_i)`$, $`F(0)=0`$, by (8) and
monotonicity. At $z=1$ all $`b_i=1`$. For $0<z<1$ strict convexity
in $`\ln b_i`$ gives the unique solution $`w_i b_i g'(b_i)=c`$,
$`\prod b_i=z`$: each left side increases from zero to infinity,
so no upper endpoint binds. Differentiating,

```math
F'(z)=c/z,\qquad
 \frac{d\ln z}{d\ln c}=\Psi(c)=\sum_i
 \frac{\operatorname{atanh} b_i}{\operatorname{atanh} b_i+b_i/(1-b_i^2)} .
```

Each summand decreases from $1/2$ to zero because with
$`u=\operatorname{atanh} b_i`$ the ratio of the second denominator
term to the first is $`\sinh(2u)/(2u)`$. The sign of $F''$ is that of
$`1-\Psi`$. For $`k\le2`$ no convexification is needed. For $k>2$,
$zF'-F$ starts at zero in the limit, decreases then increases to
infinity since its derivative is $zF''$. The unique interior zero
$`z_{\ast}`$ minimizes $`F(z)/z`$. The envelope is the chord from the origin
to $`z_{\ast}`$ followed by $F$; time sharing is strictly better for $`0<z<z_{\ast}`$.
At equal unit prices $`F(z)=k g(z^{1/k})`$. In particular the sum for
two fair bits is $`2-2h_2((1-\sqrt{1-2D})/2)`$ on $[0,1/2]$.
At zero limiting mean error each needs one bit despite the parity
being independent of either bit alone: reveal the other word and
apply the error-vector bound instead of conditioning on a single
rare word. Compare the different objectives and methods in [S7-S9].

### A different guarantee: keeping the helper budgets fixed

Now the rates of the observation encoders are capped by $`R_i\ge0`$.
Keep the same memoryless law but distinguish three tasks.

* $`F_T`$: least additional rate of an encoder of $T^n$ for recovery
  of $T^n$ at vanishing **block** error from its index and $`(S^n,M)`$.
* $`E_T`$: best type-II exponent at vanishing type-I error for one
  detector seeing $`(T^n,S^n,M)`$, against the i.i.d. alternative
  $`p(s)p(t\mid s)p(o\mid s)`$. The **joint** helper marginal given
  $S$ is preserved.
* $`L_T`$: least expected per-site logarithmic loss for predicting
  $T$ from $`(S^n,M)`$ alone. Here the decoder outputs probability
  distributions; this is not a bounded letter loss as in (6).

Write $`h_B=H(T\mid S,U_B,Q)`$ and let $`P_T`$ minimize $`h_I`$ under
the product cuts $`f(A)\le R(A)`$. For a finite extension $V$ making
the observations independent given **$`(T,S,V)`$**, put
$`a_i=I(O_i;U_i\mid T,S,V,Q)`$ and $`a(A)=\sum_{i\in A}a_i`$.
Over scheduled product kernels as in (6), now **without** rate
constraints, set

```math
G_V=\min_{\rm product}\max_{A\subseteq I}
             \{h_B+a(A)-R(A)\},\qquad G_*=\sup_V G_V .
```

Use one kernel choice for all cuts, including the empty cut. No
helper observes $V$, and the current $V$ is absent from $`h_B`$.

**Theorem 4 (fixed caps).** At rational data $`G_{\ast},P_T`$ are computable,
as is $`G_V`$ for a specified rational extension. One has

```math
\begin{aligned}
 G_V\le G_* \le F_T &= H(T\mid S)-E_T\le L_T\le P_T,\\
 0\le P_T-G_V&\le I(V;O\mid T,S),\qquad
 P_T-G_*\le C(O\mid T,S).                                   \tag{8a}
 \end{aligned}
```

Thus $`(G_{\ast}+P_T)/2`$ estimates both minima, and subtracting it
from $`H(T\mid S)`$ estimates the exponent, all within half the
interval width before rounding. $`P_T`$ is attainable in closure;
the midpoint is **not** asserted attainable. A constant $V$
closes the interval under independence given $`(T,S)`$, including
one arbitrary helper. This hypothesis is different from (6).
See [S4,S6,S13,S14,S16] for earlier helper, testing and log-loss
converses. The comparison here is the **effective width and
optimization** under correlation, not a new claim to those exact
independent-sensor formulas.

**Proof.** Both $`F_T`$ and $`H(T\mid S)-E_T`$ equal the infimum of
$`D_n=H(T^n\mid S^n,M)/n`$ over helper blocks within the caps. Use
Fano for the direct index. For testing the divergence is
$`I(T^n;M\mid S^n)`$, at least
$`(1-\alpha_n)\log(1/\beta_n)-h_2(\alpha_n)`$ by binary data
processing for the two actual errors. Conversely repeat one helper
block independently; bin the target against the side data and
indices just above conditional entropy [S1], or test the summed
log likelihood just below its true mean. The law of large numbers
and change of measure give the exponent. Repeating before truncating
indices to the caps costs at most the deleted bits in block
equivocation plus a rounding bit per helper, so vanishing slack
does not change this infimum even at zero caps.

The Bayes letter log loss is instead
$`n^{-1}\sum_t H(T_t\mid S^n,M)\ge D_n`$; the parity of two fair
target bits leaves one bit jointly and two marginally. The product
code gives $`L_T\le P_T`$: smooth each intended posterior by a fixed
uniform admixture $`\epsilon`$, bounding the loss on atypical or
failed words and paying at most $`-\log(1-\epsilon)`$ in the intended
average. Take the coding limit before $`\epsilon\downarrow0`$.

Attach independent extensions at each site. Use
$`Q=(J,T^{-J},S^{-J},V^{-J})`$, $`U_i=M_i`$, again giving local product
kernels. With actual helper rates $r$,

```math
\begin{aligned}
 n(D_n+r(A))
 &\ge H(T^n\mid S^n,M)+H(M_A\mid S^n,M_B)\\
 &= H(T^n\mid S^n,M_B)+H(M_A\mid T^n,S^n,M_B)\\
 &\ge n h_B+\sum_{i\in A}H(M_i\mid T^n,S^n,V^n)
 \ge n(h_B+a(A)).
 \end{aligned}
```

In the first entropy grant the *other* target and separator sites
in each chain term, not $`V_J`$. In the second grant all of $V^n$;
conditional independence separates the messages, and the time
inequality in (6) applies. This proves the lower endpoint. It
also follows from Rahman-Wagner [S14, Theorem 2]: specialize
the separating variable to $`(T,V)`$, leave their extra detector
observation constant, and denote their independent mixer by
$`(W,Q_0)`$, $`Q=(W,Q_0)`$. Their exponent and rate bounds give

```math
H(T\mid S)-E_T+R(A)
 \ge H(T\mid S,U,Q_0)+I(T;U_A\mid S,U_B,Q_0)+a(A)
 \ge h_B+a(A).
```

Here we dropped the nonnegative $V$ part of a joint information
and finally gave $W$ in the conditional entropy. Take limits for
the closure. For independent sensors given $`(T,S)`$ compare
Zaidi [S14, (15)-(16)] and the discrete theorem in [S16].

The key upper-endpoint identity, valid for arbitrary observations, is

```math
\begin{aligned}
 P_T&=\min_{\rm product}\{h_I+\max_{A\subseteq I}[f(A)-R(A)]\},\\
 h_I+f(A)&=h_B+a(A)+\Delta_A,\qquad
 \Delta_A=I(V;U_A\mid T,S,U_B,Q).                            \tag{8b}
 \end{aligned}
```

For the first line let $`b(\lambda)`$ be the minimum of
$`h_I+\lambda\cdot r`$ in the product upper hull. At a corner
ordered by increasing nonnegative price, delete the suffix with
prices at least one. Earlier charges are unchanged and the
increase in $`h_I`$ is at most the removed unweighted charges by
$`I(T;U_i\mid S,U_{<i},Q)\le I(O_i;U_i\mid S,U_{<i},Q)`$.
Consequently $`b(\lambda)=b(\min(\lambda,\mathbf1))`$: apply the
deletion to an optimizer at clipped prices, and use monotonicity
for the other direction. Separating points strictly below $`P_T`$
from the closed convex upper hull gives
$`P_T=\sup_{\lambda\ge0}(b(\lambda)-\lambda\cdot R)`$; the loss
coefficient is positive since silence is feasible at these caps.
It suffices to use $`0\le\lambda_i\le1`$. For **any** kernels the
ordered price minus $`\lambda\cdot R`$ is a convex combination of
suffix excesses $`f(A)-R(A)`$, using successive price differences
and the empty set. This bounds $`P_T`$ above by the first minimum;
a feasible optimizer proves the reverse. For the second line
adjoin $`(T,V)`$ in $`f(A)`$ and use conditional independence. Since
$`0\le\Delta_A\le I(V;U\mid T,S,Q)\le I(V;O\mid T,S)`$, comparison
cut by cut proves (8a). No exchange of extrema is needed.

**Effective extrema.** Preserve the vector of $2^m$ cut expressions
in either minimum by posterior-weight splitting: write $`f(A)`$
as a difference of conditional entropies of $`O_A`$, and $`a_i`$
as one for $`O_i`$. Thus $`|U_i|\le|\operatorname{supp}O_i|`$ and
$`|Q|\le2^m+1`$ suffice independently of $`|V|`$. Mesh those compact
parameters. Both extrema are 1-Lipschitz in the sum norm on the
caps by the max formulas. A total cap may therefore be treated by
minimizing each endpoint over the compact simplex of splits.

For $`G_{\ast}`$ partition the product of the marginal simplices at each
supported $`(t,s)`$ into cells of marginal variation diameter $`\eta`$.
In each occupied cell keep its mass and the barycenter of its
**joint product laws**, using at most $`\prod_i|\mathcal O_i|`$
original components by affine elimination. This keeps the full
observed law and every $`h_B`$ unchanged. For fixed local kernels
the oscillation of each conditional mutual information within the
cell is at most $`w_{|U_i|}(\eta)+\eta\log|U_i|`$ by output entropy
minus average row entropy. Sum the errors over $i$; this works
uniformly for the minimization. Label components separately at
each $`(t,s)`$. The resulting alphabet bound suffices to the chosen
precision, without assuming a maximizer of unrestricted size.
Mesh **all** mixtures up to that bound with the exact polynomial
barycenter tests [A1]. The kernel space is independent of the
mixture. Uniform continuity controls both extrema in their stated
order.

**A strict improvement.** Enlarging the target to $`(T,V)`$ and
subtracting $`H(V\mid T,S)`$ from its direct minimum puts an extra
$`-I(V;U_B\mid T,S,Q)`$ inside the maximum for $`G_V`$, by the exact
case. Let $T,N$ be independent fair bits, $X$ a crossover $1/16$
version of $T$ independent of $N$, $`O_1=(X,N)`$, $`O_2=N`$, $S$
constant and both caps $1/4$. Every separator determines $N$ given
$T,V$: two conditionally independent copies agree surely. Spending
the rates on disjoint quarters of $N^n$ saves half a bit for the
enlarged target, optimal by the sum bound, leaving $1/2$ after
subtraction. But in $`G_N`$ conditioning $`h_B`$ further on $N$
lowers the expression to a single sensor $X$ with schedule $`(Q,N)`$
and a constant sensor. Its optimum at $1/4$ is attained in the
original problem by ignoring $N$. It is strictly above $3/4$:
equality would require a compact optimizer with
$`I(T;U\mid Q)=I(X;U\mid Q)=1/4`$, forcing
$`I(X;U\mid T,Q)=0`$, impossible at full crossover support unless
the two kernel rows agree at every active time.

### Lossless direct demand with additional bounded losses

Retain the encoder of $T^n$, its block-error demand, and any finite
list of bounded joint mean losses at the same decoder. In the
product region insert raw $T$ at any position in the decoding
order and allow $`Z=\phi(T,S,U,Q)`$. Every operational point
$`(r_0,r,D)`$ has a product match

```math
(r_0,r+e,D),\qquad e\ge0,\qquad \sum_i e_i\le C(O\mid T,S).
                                                               \tag{8c}
```

The direct rate **does not increase**. This recovers exactness
under independence given $`(T,S)`$ [S4,S13] but does not preserve
arbitrary individual helper caps in the correlated case.

Indeed $`T_J,Q`$ reconstruct the direct index, so the actual decision
is available. The helper-only cuts are $`a(A)+\Delta_A`$; the cuts
including the direct encoder are $`h_B+a(A)+\Delta_A`$. The actual
rates pay these without $`\Delta_A`$, up to vanishing slack: use
the preceding block calculation with $`r_0\ge D_n-o(1)`$ for the
second, its fully conditioned helper term for the first. In any
order put $`e_i=I(V;U_i\mid T,S,Q,U_{<i})`$. Expanding $`\Delta_A`$
in that order, extra outside conditioning can only lower the
positive entropy and leaves the entropy given $V$ unchanged.
Hence $`\Delta_A\le e(A)`$ for all cuts, and the sum is at most
$`I(V;O\mid T,S)`$. Minimize and pass to closure in the bounded
corner hull. For coding, decode early helpers first, then bin
the raw target conditionally on those helpers and $S$, then decode
the later helpers also against $T$. They may matter for the extra
losses. At prices $`(c_0,c)\ge0`$ the cost gap is at most
$`\|c\|_\infty C(O\mid T,S)`$ even with a direct cap and no helper
caps.

For this variant the raw feasibility test uses $`a(z\mid t,s,o)`$;
the direct auxiliary stays $T$ and $m+d+2$ order corners suffice
in $m+1+d$ coordinates. For feasible bounded losses the minimum possible direct cap is
$`d_0=H(T\mid S,O)`$ by full reporting and the converse with all
observations given. Comparison to a rational cap is exact by
clearing denominators in rational-log sums and comparing products.
At equality every active order corner has
$`H(T\mid S,U_{\rm early})=d_0`$. At each $s$ the target posterior
must be constant over the supported observations in each early-output
rectangle, by zero conditional information. Enumerate support
patterns passing this rational test and mesh their **closed**
faces, imposing only forbidden zeros. Row splitting preserves these
faces and the losses. Above the floor use the loss-feasible mesh
and rational lower enclosures of the direct rate. Impose the cap
on these enclosures with the rounding modulus added, choosing the modulus plus the
enclosure width at most $`\delta`$. This includes a rounded image
of each feasible design; any excess of at most $`\delta`$ is
repaired by mixing a raw feasible design in proportion
$`\delta/(\delta+\mathrm{cap}-d_0)`$, costing at most this fraction
times a known raw price bound. A certified positive rational lower
bound on $`\mathrm{cap}-d_0`$ gives a safe rational mixing fraction.
Thus the product minimum is effective
also at a rational direct cap. The same floor test with all helpers
early applies to minimum sum at a log-loss ceiling in the exact
case of (8a), not to arbitrary simultaneous entropy constraints.

### How close to the minimum log loss?

Assume independence given $`(T,S)`$ as in the exact case of (8a).
There is a quantitative version of the posterior test. Write
$`q_{so}=p(T=\cdot\mid s,o)`$ on supported letters. If no two
posteriors at the same $s$ differ, silence attains the floor
$`d_0`$. Otherwise let $`p_{\ast}`$ be the least positive $`p(s,o)`$,
$`l_{\ast}`$ the least nonzero $`\ell_1`$ distance between posteriors
at a common $s$, and $`\kappa=p_{\ast}l_{\ast}^2/8`$. At each $s$ consider
inclusion-minimal boxes $`\prod_i\{o_i,o'_i\}`$ containing two
supported observations with different posteriors. Let $b$ be
the greatest number of two-letter factors of any such minimal
box. Put $`L=\sum_i|\operatorname{supp}O_i|`$,
$`A_0=|\mathcal T||\mathcal S|\prod_i|\mathcal O_i|^2`$,
$`\omega_a(v)=h_2(\min(v,1/2))+v\log a`$.
Any rate vector feasible at $`d_0+\epsilon`$ is feasible at $`d_0`$
after increasing **each** coordinate by at most

```math
4\omega_{A_0}\!\left(\min\{1,L(2\epsilon/\kappa)^{1/b}\}\right).
                                                               \tag{8d}
```

Constants are for the specified source, not uniform under support
changes. At one order corner the excess is

```math
e=I(T;O\mid S,U)=
 \sum_{s,o,u}p(s,o,u)\,D_{\rm KL}(q_{so}\Vert p(T\mid s,u))
```

in bits. If $e>0$ put $`\tau=(2e/\kappa)^{1/b}`$. Use raw reports
when $`L\tau\ge1`$; otherwise delete entries below $`\tau`$ in each
supported row and renormalize. No row empties and the variation
change is at most $`L\tau`$. If a conflict survives, take a minimal
conflicting box inside the output rectangle. Its witnesses differ
on every two-letter factor, indexed by $B$. Keep those outputs
fixed and **sum over all completions on $B^c$ in the old law**.
For each completion of positive common weight the two original masses are at least
$`p_{\ast}\tau^{|B|}`$ times the same product on $B^c$. At least one
posterior is at distance $`l_{\ast}/2`$ or more from the output posterior.
By the binary grouping bound $`D_{\rm KL}(p\Vert q)\ge \|p-q\|_1^2/2`$ (group the positive differences and use the binary
second derivative), this forces $`e\ge\kappa\tau^{|B|}\ge2e`$.
Thus the new corner is at the floor. Keep zero-excess corners
unchanged. Pad auxiliary alphabets to their support bounds and
use four entropy moduli for the rate change. Concavity of the
clipped power and of $`\omega`$ gives (8d) on averaging.

The exponent $1/m$ can be necessary for **kernel perturbation**,
not asserted for optimal rate loss. Let all $`O_i=T`$ be the same
fair bit. With binary outputs leave zero fixed and independently
flip one to zero with probability $t$. The excess is
$`(1+t^m)h_2(t^m/(1+t^m))/2`$. At zero excess some row must eliminate
the common zero output, a variation change of at least $t$.
No larger power of the excess can suffice as $`t\downarrow0`$.
With a third output symbol, independent erasures of probability
$t$ give excess exactly $t^m$ and the same obstruction.

If $`p(t,o\mid s)>0`$ throughout each supported $s$, then $b=1$
when conflicts exist, by changing letters one at a time. The
exact floor rates have a simpler form. Group sensor $i$'s letters
by proportionality of $`(p(o_i\mid t,s))_t`$ at **each** $s$,
allowing the ratio to depend on $s$, and call the class $`K_i`$.
Then the cuts are precisely

```math
R(A)\ge H(K_A\mid S,K_B).
```

Indeed two letters sharing a kernel output at a floor corner
must be equivalent: hold every other observation fixed and
cancel its positive likelihood in Bayes' rule. Hence $`U_i`$
determines $`K_i`$. Conversely the classes determine the posterior
given $S$, and given $`(K,S)`$ the residual letters are independent
of each other and $T$, with laws depending only on $`(K_i,S)`$.
So each order charge dominates
$`H(K_i\mid S,U_{<i})=H(K_i\mid S,K_{<i})`$. Send the classes by
Slepian-Wolf [S1] for equality. This is a log-loss endpoint, not
a general hidden-symbol-error code.

More precisely at excess $`\epsilon`$, set
$`v_i=\min(1,|\mathcal O_i|\epsilon/\kappa)`$ when conflicts exist.
Then

```math
R(A)\ge H(K_A\mid S,K_B)
             -\sum_{i\in A}\omega_{|\mathcal K_i|}(v_i).       \tag{8e}
```

At fixed share and output $`u_i`$, choose an $`o_i^{\ast}`$ maximizing
$`p_i(u_i\mid o_i)`$. For any $`o_i`$ of a different class choose a
witnessing $s$, and hold the other observations fixed. The same
two-posterior argument, summed over all other outputs, bounds
the contribution to $e$ at $`u_i`$ from below by
$`\kappa p_i(u_i\mid o_i)`$. Summing the resulting upper bounds on
error probabilities over alternatives, outputs and shares, the
class of $`o_i^{\ast}`$ guesses $`K_i`$ from $`(U_i,Q)`$ with error at most
$`v_i`$. Apply data processing in $`f(A)`$ to $`K_A`$. The positive
entropy $`H(K_A\mid S,U_B,Q)`$ is at least $`H(K_A\mid S,K_B)`$
by the residual independence above, and the subtracted entropy
is bounded by the individual disagreement flags. This proves (8e).
The order
$`O(\epsilon\log(1/\epsilon))`$ in (8d) here cannot generally be
reduced to $`O(\epsilon)`$: a fair target with one crossover $p$
sensor, $0<p<1/2$, and an additional crossover $t$ kernel saves
$`h_2(t)`$ from floor rate one at excess
$`h_2(p+(1-2p)t)-h_2(p)\sim(1-2p)t\log((1-p)/p)`$.

## 3. Which generalized-feedback MAC quantities are computable?

Use a finite memoryless joint row $`W(y,o\mid a,b)`$. Sender A is
open loop; $`B_t=b_t(M_B,O^{<t})`$. The only decoder sees $Y^n$, not
$O^n$. No common output is fed back. The simultaneous noises can
be correlated. Use the actual induced joint law in all formulas.

**Own-input marginal [N4, Section 6.6].** If $`\sum_y W(y,o\mid a,b)=K(o\mid b)`$
for **every** row, the A sum is

```math
C_\Sigma=\max_{p(a)p(b)} I(A,B;Y).                            \tag{9}
```

Indeed conditional on both messages the law of the private history
depends only on $`M_B`$, by induction. Thus the current inputs are
independent unconditionally. For $`M=(M_A,M_B)`$, adjoin the current
inputs in the subtracted entropy in the chain for $`I(M;Y^n)`$.
Memorylessness gives the upper bound $`\sum_t I(A_t,B_t;Y_t)`$.
Fano's inequality and the ordinary MAC code ignoring feedback [C1]
give equality. This does not condition the independence assertion
on the decoder history.

In fact, for $`0\le\lambda\le\mu`$, the A support at prices
$`(\lambda,\mu)`$ is the maximum over the **same products** of
$`\lambda I(A,B;Y)+(\mu-\lambda)I(B;Y\mid A)`$. Give $`M_A`$ for the
second-rate cut, retaining $`A_t`$ in each positive entropy. Combine
with the sum bound before averaging, and attain the ordinary MAC
corner $`(I(A;Y),I(B;Y\mid A))`$. This consequence does not handle a
higher price on A. Even without the marginal condition the B axis
is $`\max_{a,p_B} I(B;Y\mid A=a)`$ for A and M by the same conditional
cut, a fixed A letter and one-user expurgation (compare [C11]).

Equation (9) also follows from the classical strictly causal
double-state sum theorem [C2, Double State, Proposition 1].
Sample independently across uses a
vector $`(S_b)_b`$ of independent coordinates of laws $`K(\cdot\mid b)`$.
Set $`O=S_B`$, draw $Y$ from the original conditional law given
$`(A,B,O)`$ and give B the **whole past vector**. This stronger
exogenous-state model (the other state constant) can simulate the
original feedback; its sum cannot improve. Compare also their
Propositions 2-3 (asymmetric case and outer bound), with users
interchanged. The price cone follows by combining the appropriate
cuts, not by assuming their entire outer bound is tight. It is not
necessary to assume $O$ and $Y$ independent given the inputs.

**Where the price test stops.** On this very promise, (9) and the
support formula are effective for fixed rational
$`0\le\lambda\le\mu`$. For $`\lambda>\mu\ge0`$ there is no uniform
estimator even to any fixed positive additive accuracy over growing
alphabets. This negative boundary is an independent Lean 4 result:
`GFMAC2.first_capacity_uncomputable` concerns the one-sided first
intercept; `first_capacity_no_partrec`, `tilted_capacity_no_partrec`
and `hausdorff_no_partrec` in the same namespace already use a
fresh fair private tape (a finite binary cube), with $Y$ deterministic
**given the tape and the two inputs**. Its marginal satisfies (9).
For $`\mu>0`$ divide by $`\mu`$ and use the tilt $`\lambda/\mu>1`$;
for $`\mu=0`$ use the intercept. The cited declarations concern A
and Z; the positive product-input formula is for A. A first
intercept under M agrees with the A one by freezing and one-user
expurgation, not by a general A-to-M conversion [C7]. These
uniform obstructions require no individual table to have a
noncomputable value. None of the positive formulas uses them.

**A separate conditional comparison.** If the marginal may instead
depend on the **open-loop** input A alone, the companion result
[N1, Appendix A.7, Theorem A.2] states, **conditional on (FA)**,
that equality of the A sum to the no-feedback sum is
$`\Pi^0_1`$-complete even on strictly positive dyadic tables.
Here (FA) is an effective finite-action gap: from a program one
obtains a test of word fixations in permutations and a positive
rational gap, with a perfect finite action on halting and at
least that fraction of failing vertices in every nonempty finite
action otherwise [N2]. The hardness input is specifically [N1,
(A9)]: the no-feedback sum is a printed $r$, the assisted sum
equals $r$ on nonhalting and is at least $r+3/4$ on halting.
Membership follows from the lower records below and computability
of the open-loop benchmark. This is a cited conditional reduction,
not a Lean corollary of the fresh-tape intercept result or an
assumption for (9).

**Two self returns and a price for shared noise.** More generally
allow each sender its own strictly past $`F_i`$, and also a prescribed
part of a strictly past tape $L$. Assume the **joint** return
marginal in each row is

```math
p(l)K_1(f_1\mid a)K_2(f_2\mid b)
```

with arbitrary coupling to $Y$. Write $`V_0`$ for (9)'s product
maximum. An informed-decoder bound (compare [C2, Common State,
Proposition 2] without the private returns) gives the adaptive
A sum $V$ the following computable bracket:

```math
V_0\le V\le V_L:=\max_{p(a)p(b)} I(A,B;Y\mid L)\le V_0+\Lambda,
 \qquad
 \Lambda=\max_{a,b} I(L;Y\mid A=a,B=b).                       \tag{9a}
```

Give the decoder $L^n$ and expand its information in chronological
pairs $`(Y_t,L_t)`$. Given $L^{<t}$ the two
owner processes are independent after marginalizing the outputs:
the remaining histories use separate messages and separate kernels.
Retain the tape past but not the output past in the positive
entropy; give both inputs in the subtraction. Memorylessness and
freshness give

```math
I(M;Y_t,L_t\mid Y^{<t},L^{<t})
 \le I(A_t,B_t;Y_t,L_t\mid L^{<t})
 = I(A_t,B_t;Y_t\mid L^{\le t})\le V_L .
```

For each product law, expanding **first** $Y$, **then** $L$ gives
$`I(A,B;Y\mid L)=I(A,B;Y)+I(L;Y\mid A,B)-I(L;Y)`$.
Sum the bounds and apply Fano; ignore all returns for the lower
bound. With $L$ constant this proves (9) for two independent self
returns too [C2]. More generally $`\Lambda=0`$ still gives equality.
The midpoint $`(V_0+V_L)/2`$ is an estimator with error at most
$`(V_L-V_0)/2\le\Lambda/2`$ before rounding, **not** a guaranteed
rate or a sharp constant claim. For example, for
$`Y=A\oplus B\oplus L`$ with a fresh fair bit $L$ given strictly
causally to both, each output is uniform even given the messages
and past. Thus $`V=V_0=0`$ but $`V_L=1`$. Conversely for
$`Y=(A\oplus B,L)`$ one has $`V_0=V_L=1`$ even though $`\Lambda=1`$.
Blind individual marginals do not
give the required factorization: two fair-looking coordinates
$`N,N\oplus A`$ of the same return can jointly reveal A.

**A special zero-error sum.** Suppose $`Y=(E,D,P\oplus T)`$ with $E$
of $k$ bits determined by A, $D$ of $w$ bits determined by the
inputs, $`P=P(a,b)`$ a $w$-bit input payload, and $T$ a $w$-bit uniform
read of a fresh private tape for each fixed row. The tape at $t$
is independent of the messages, past inputs and observations and
both current inputs. Its read can depend on the current address;
it need not be independent of the simultaneous private observation.
Assume a selectable rectangle: choose $`a_e`$ for every $k$-bit $e$
and $`b_d`$ for every $w$-bit $d$ with $`(E,D)=(e,d)`$ on the entire
rectangle. Send $E,D$ directly and ignore the masked field.
This one-use Z code attains $k+w$ under A/M/Z. Each conditional
destination row has maximum atom $2^{-w}$, still an upper bound
after mixing given past outputs and messages. Thus with $M$ message
pairs joint success is at most $`\min(1,2^{n(k+w)}/M)`$ by summing
over output words. More generally, conditional on each message
pair and output past, the current law is a mixture of destination
rows. Bounding each letter probability by its row maximum gives

```math
M P_{\rm c}\le \left(\sum_y\max_{a,b}p(y\mid a,b)\right)^n
```

(compare [C10] for the single-use quantity). In particular
$`\max_{a,b,y}p(y\mid a,b)\le 2^c/|\mathcal Y|`$ suffices for
$`M P_{\rm c}\le 2^{nc}`$ (`GFMAC2.RowBound.count` for integer $c$).
That inequality alone is a **converse**, not the rectangle or
its achievability. In particular it gives no general M/Z equality
for own-input tapes.

In [N4, (21), Section 6.5] there are $u=gP$ ports with
two-bit choices and $h$-bit reads. Here $P$ in $gP$ denotes the
copy count of that manuscript. The visible challenge and choices
give $k=b+2u$ and the payload width is $w=uh$. Each fresh table
is independent and a fixed read selects distinct fair bits.
Choose a registry misreporting the empty challenge for every
challenge value. The resulting failure labels are fixed, so fixing
the negative selectors too makes the positions read in B's tables
known. Fill those positions with B's bits. This supplies the
rectangle on **both** branches, without finding a good action.

**A two-user finite law for the two-slot channel.** In the relay
example [N3, Proposition 4] give B an independent message as well.
A sends bits $S,R$ and a $w$-bit $U$, $`w\ge1`$. B sends two $w$-bit
packets $`(T_0,T_1)`$ and privately receives fresh independent
uniform $w$-bit packets $`(X_0,X_1)`$. The sink sees
$`(S,D,Z)=(S,T_R,U\oplus X_S)`$. With delay $`1\le d\le n`$, B can
use its message and the pairs through time $t-d$ only. For bit
lengths $`k_A,k_B\in\mathbb Z_{\ge0}`$ set

```math
A_n=n+d+(n-d)w,\qquad B_n=nw,\qquad C_n=n(1+w).
```

The **optimal average success** for independent uniform books of
sizes $`2^{k_A},2^{k_B}`$ is

```math
P_{\rm c}^*
 =2^{-\max\{0,\ k_A-A_n,\ k_B-B_n,\ k_A+k_B-C_n\}}.          \tag{9b}
```

In particular for fixed delay the entire closed A/M/Z region is
$`R_A,R_B\ge0`$, $`R_B\le w`$, $`R_A+R_B\le1+w`$.

At each message pair $Z^n$ alone is uniform, so each complete
output word has probability at most $2^{-nw}$. Summing these
peaks over all words bounds the sum of conditional successes by
$`2^{C_n}`$. Fix B's message: the first $d$ reads each have at most
two values, so there are at most $`2^{n+d+(n-d)w+nw}`$ words. Fix
A's message instead: $S^n$ is then fixed and there are at most
$2^{2nw}$ words. In each count a word can be correct for only one
pair. Average the last two bounds over the fixed message to get
the individual exponents.

To attain every integer point inside the three bounds, send up to
$n$ A bits in $S^n$. Allocate the remaining $`[k_A-n]_+`$ to read
positions, at most one per time $`t\le d`$ and at most $w$ per
later time. An allocated initial bit is $`R_t`$: put a zero and
a one in the first bit of B's two slots. At $t>d$, for an
allocation of $j$ bits put them in $`U_{t-d}`$, set $`R_t=S_{t-d}`$
and put the first $j$ bits of $`X_{t-d,0}`$ and $`X_{t-d,1}`$ in
the respective slots. XOR the read bits with the earlier masked
bits. All unused read positions carry identical B bits in both
slots; their count $`nw-[k_A-n]_+`$ suffices. Fix unused fields.
This code has zero error for every tape, with no knowledge of
$S$ at B. For overload, keep
$`k'_A=\min(k_A,A_n)`$ and $`k'_B=\min(k_B,B_n,C_n-k'_A)`$.
Their sum is $`\min(k_A+k_B,A_n+k_B,k_A+B_n,C_n)`$ since
$`A_n+B_n\ge C_n`$. Duplicate encodings for excess labels and
decode only the retained subbooks. This proves (9b), not an
overloaded worst-message formula or a rounding rule for arbitrary
non-power-of-two book sizes.

For instance at $n=d=1,w=2$ with three labels each, the best
average success is $7/9$, not $8/9$. The mask is uniform and
only distinct $`(S,D)`$ matter. A selector used by one A label
gives at most three reads, one used by two or more at most four.
Use $`(S,R)=(0,0),(0,1),(1,0)`$ and slot pairs
$`(0,1),(1,2),(2,3)`$ in the four-symbol packet alphabet to attain
seven distinct outputs after ignoring the mask.

Forwarding past state is classical [C2,C9]. The single-message
startup count is [N3]; (9b) is a two-message extension. Lean 4
proves the simultaneous point $`(1,w)`$ by duplicating the B packet
(`GFMAC2.toy_joint`) and the relay capacities $1+w$
(`Relay.toyRelayChannel_capacity`, `Relay.toyRelayChannel_zeroErrorCapacity`).
The formal delay-one relay construction `Relay.toyRelayChannel_zeroError_code`
fixes the initial read and sends $`n+(n-1)w`$ bits. The freed initial
bit and the complete two-user success curve are analytic.

**Deterministic private observation, first axis [N4, Section 6.5].** If $`O=f(A,B)`$
with no partition assumption, the largest $`R_A`$ at $`R_B=0`$ under A
and M is

```math
\max_{p(a,b)}\min\{I(A,B;Y),\ H(O\mid B)+I(A;Y\mid B,O)\}.    \tag{10}
```

Freeze a favorable second message even if its code has a subexponential
number of choices. This is exactly the semideterministic relay theorem
[C3], **not** a sum formula. In the information chain for $Y^n$ the
source message determines both inputs recursively. For $`(O^n,Y^n)`$
the past also determines the current relay input, giving
$`I(A;O,Y\mid B)`$ per use as the second bound. Both bounds are
concave in the joint input law (conditional entropy minus linear row
entropy), so use the same time-averaged law.

For achievability in each independent block the previous forwarded
index selects a relay word from $`p_B^n`$; the new forwarded index
selects a word from $`p_{O\mid B}^n`$ and a private index selects a
word from $`p_{A\mid B,O}^n`$. A knows both forwarded indices. The
actual crib is the selected word, so B can match below $`H(O\mid B)`$.
Decode backwards knowing the new index. A wrong private word in the
right row costs exponent $`I(A;Y\mid B,O)`$; a wrong previous index
redraws the whole candidate at exponent $`I(A,B;Y)`$ against the sum
rate. Fix the initial and final forwarded indices, omit singleton
rivals and union-bound first errors with correct earlier decisions
supplied. Grow blocklength then block count. Optimize the split and
expurgate the single active message for M.

The joint optimization matters. Let $B,C,D$ be trits, $`A=(C,D)`$,
$Y=B$ and $O=D$ if $C=B$, zero otherwise. Take $B$ uniform,
$C=B$, $D$ independently uniform. Both cuts equal $`\log 3`$;
forwarding the preceding trit attains this in closure. A product law
at equality would need uniform $B$ and uniform $O$ for **every** $B$,
so $`\Pr(C=b)\ge2/3`$ for all three $b$, impossible.

**Constant partition, whole A region [N4, (C2)].** Require

```math
f(a,b)=f(a',b)\quad\Longleftrightarrow\quad
 f(a,b')=f(a',b')\qquad\text{for all }a,a',b,b'.
```

Compare each column against one reference column in
$`O(|\mathcal A|^2|\mathcal B|)`$ equality tests. With $`U=u(A)`$ the
class, observing $O$ and knowing one's own $B$ is equivalent to
observing $U$: each column just relabels the classes injectively.
This is exactly one-way strictly causal partial cribbing [C4,C5].
For the union over $`p(q)p(a\mid q)p(b\mid q)`$ take nonnegative rates

```math
\begin{aligned}
 R_A &\le H(U\mid Q)+I(A;Y\mid B,U,Q),\\
 R_B &\le I(B;Y\mid A,Q),\\
 R_A+R_B &\le H(U\mid Q)+I(A,B;Y\mid U,Q),\\
 R_A+R_B &\le I(A,B;Y).
 \end{aligned}                                                \tag{11}
```

Here $Q$ is a cloud variable, not just a public time schedule.
At a uniform site use $`Q=(t,U^{<t})`$. The prefix depends only on
$`M_A`$, so the inputs factor given $Q$. For the first and third
bounds disclose $U^n$ once, charging $`\sum_t H(U_t\mid U^{<t})`$.
For the first bound also give $`M_B`$, which then fixes $B^n$. For
the second, $`M_A`$ fixes $A^n,U^n$. In the positive output entropies
retain the displayed current variables, and in the subtractions
both messages determine the entire input pair. The undisclosed
joint cut uses concavity to remove time.

Split off $`r=\min(R_A,H(U\mid Q))`$ for forwarding. In independent
blocks use a $Q$ word indexed by the previous forwarded part, a
conditional $U$ word for the new part, a conditional $A$ word given
$`(Q,U)`$ for its private remainder, and an independent conditional $B$
word given $Q$ for B's message. B matches the class word; a wrong
one matches a typical word with exponent $`H(U\mid Q)`$. Decode backwards
with the new forwarded part known. In the right cloud the private
subset exponents are the usual MAC ones given $`(U,Q)`$:
$`I(A;Y\mid B,U,Q)`$, $`I(B;Y\mid A,Q)`$ and $`I(A,B;Y\mid U,Q)`$.
If $`r=R_A`$, the second bound alone suffices for the private sum;
otherwise subtract $r$ in the first and third bounds. A wrong old
cloud redraws the pair independently against all sum-rate rivals at
exponent $`I(A,B;Y)`$. Back off positive parts and flush as in (10).
Full cribbing sets $U=A$; a constant class recovers the ordinary MAC.

**Bilateral and ordered cribs.** More generally, with strictly past separate cribs
$`Z_i=g_i(X_i)`$ sent to the other encoder, use
$`p(q)p(x_1\mid q)p(x_2\mid q)`$, $`a_i=H(Z_i\mid Q)`$
[C5, Theorem 1, Case A]. If sender 2 also sees **current** $`Z_1`$,
instead use $`p(x_2\mid q,z_1)`$ and
$`a_2=H(Z_2\mid Q,Z_1)`$. In both cases the A bounds are
$`R(S)\le\sum_{i\in S}a_i+I(X_S;Y\mid X_{S^c},Z_1,Z_2,Q)`$ for
nonempty $S$, and $`R_1+R_2\le I(X_1,X_2;Y)`$. At fixed past cribs
the consistency tests on the two messages separate: the whole
first-crib prefix used in testing the second sender is prescribed.
Thus $`Q=(t,Z_1^{<t},Z_2^{<t})`$ gives the stated factorization.
Given the complementary messages disclose the requested cribs in sampling
order, reconstructing the complementary past and, for $`S=\{2\}`$,
the current first crib. The disclosure fixes the complementary
inputs. Retain only these inputs, both current cribs and the
prefix in the positive output entropy; both messages fix the
channel inputs in the negative term. This gives the subset bounds.
Split off $`\min(R_i,a_i)`$ and apply the subset inequalities just
to the positive private remainders, then enlarge by the chain rule.
Use the previous cribbed pair as cloud index. In the ordered case
prepare independent second-encoder entries for each possible current
$`z_1`$ at each position, sampling $`Z_2`$ then $`X_2`$ conditionally.
Share the crib table among satellites of the same cribbed index.
The first sender knows its own current crib, so matching the other
crib has exponent $`a_2`$. Given both cribs and the cloud the satellites
are independent. A wrong cloud redraws the entire path even when
the new indices agree. The same backward tests and boundary blocks
therefore suffice. This is not a rule for instantaneous cycles.

In particular, in either model the A sum is the maximum of

```math
\min\{I(X_1,X_2;Y),\
 H(Z_1,Z_2\mid Q)+I(X_1,X_2;Y\mid Q,Z_1,Z_2)\}.
```

The individual ceilings add to at least the second expression:
the excess is $`I(X_1;X_2\mid Y,Q,Z_1,Z_2)`$ since the two inputs
are conditionally independent given $`(Q,Z_1,Z_2)`$.

**Why the conditioning matters.** This is the constant-state case
of Kolte, Özgür and Permuter [C3, Theorems 4-5], including the
conditional charge in their (5). The mixed-case formula is **not**
a quotation of [C5, arXiv v1, (7)-(8), Case B] or of
[C8, arXiv v1, (10)-(11), Case B, zero cooperation]. Those displays retain
$`H(Z_2\mid Q)`$ in the second individual inequality. Read literally,
that larger expression can enlarge even the union over input laws.
Take binary full cribs, $`Y=X_1`$ when $`X_1=X_2`$, and an independent
fair output otherwise. With $`X_2=X_1`$ fair and $Q$ constant the
unconditional expression allows $`(0,1)`$. But if $d$ is the average
mismatch probability, the sum cut gives at most $1-d$, and the
second cut at most $`H(X_2\mid X_1,Q)\le h_2(d)`$ by the mismatch
flag. The maximum of $`\min(1-d,h_2(d))`$ is strictly below one.
This discrepancy does not affect the strictly past result (11).

**Computation and limits.** Preserve the joint input distribution
and the three conditional bounds in (11) or its bilateral version;
affine elimination gives $`|Q|\le|\mathcal A||\mathcal B|+3`$.
Alternatively preserve the output distribution, mean row entropy
and the three complete conditional right sides, giving
$`|Q|\le|\mathcal Y|+4`$. These are sufficient bounds, not claimed
minimal; compare the sharper bounds in [C3, Theorems 4-5].
Mesh these finite probability simplexes; use the entropy modulus in
Section 2 and rational inner approximations to the bounds, clipped
at zero. If all right sides decrease by at most $`\epsilon`$, trimming
each rate by $`\epsilon`$ down to zero suffices for every subset.
Meshing the remaining polygons gives two-sided nets. Only the
partition **test**, not the precision optimization, is claimed
polynomial here.

### An incidence test for one passive joint sink

Here is a broader **sufficient** diagram test for the unweighted
A sum; it is not a classification of individual channels. Each
independent message starts at a nonempty set of transmitting
controllers. One passive sink demands all messages, has no side
data, and its output $Y$ can depend on all inputs. Each controller
gets either no return, the actual sink past (public), or the
strict past of its private coordinates, with these roles disjoint.
Each private coordinate has one reader. The conditional marginal
on all private blocks is $`\prod_b K_b(z_b\mid x_{P_b})`$ with one
parent list per block, arbitrary coupling to $Y$. Let $`S_b`$ be
the readers of block $b$, and $`\mathcal H`$ the distinct maximal
holder sets. With no messages the sum is zero; otherwise test:

1. If there are several maxima, every public controller lies in
   $`\bigcap\mathcal H`$.
2. For each $b$, some $`H\in\mathcal H`$ contains all of $`S_b`$.
3. For every $b,H$, $`P_b\cap H\ne\varnothing`$ implies $`S_b\subseteq H`$.

On passing, the sum is

```math
\max I(X;Y),\qquad
 X_i=f_i((W_H)_{H\ni i}),\qquad p(w)=\prod_H p_H(w_H).         \tag{12}
```

An empty argument means a fixed setting. First merge each message
into one maximal superset of its holders. This can only help, and
the optimum is realizable by giving each aggregate to an original
message with that maximal set and using singleton others. This
uses zero rates and the **unweighted sum**. Independent books for
the $`W_H`$ and ordinary successive decoding achieve (12) without
returns [C1,C7]: rates $`I(W_H;Y\mid W_{\rm earlier})`$ telescope.
Keeping the physical input law fixed, reduce one factor at a time
by affine elimination to at most $`\prod_i|\mathcal X_i|`$ symbols.
Enumerate the maps and mesh the marginals. This is computable,
not a polynomial-time capacity optimization.

For the converse with multiple maxima, trace the private ancestors
of inputs outside $`\bigcap\mathcal H`$. By tests 1 and 3 none is
public, since a path starting in every maximum would stay there.
Marginalize the sink, never condition on its noise. Use independent
finite seeds for private blocks at each past use to generate these
ancestors (a common denominator suffices). Assign each block's
seeds to one containing maximum by test 2. Test 3 keeps every
influence of a seed or original message inside its assigned set.
Thus the partial inputs have the representation (12). The full
holders can sample their actual joint law conditional on the partial
inputs with an extra independent seed in any factor, ignored by
the partial maps. This represents the current law for the ordinary
information bound, not shared randomness handed to a code.
With one maximum, all inputs inside it may have any joint law.
Outside it private readers are excluded and public inputs are
determined by the sink past. Keep those settings in the positive
entropy and maximize conditionally; this gives (12) again. In
this one-maximum case one-book expurgation also gives the M sum.
The tests do not confer a Z formula or a weighted region. In
particular a failing diagram may still carry a trivial constant law.

### Marginals, histories and limits

Two distinctions prevent incorrect extensions:

* With fresh fair $N$, take $O=N$, $`Y=(B,A\oplus N)`$. Forwarding
  the previous $N$ gives A-axis rate one. Replacing only the mask
  at the sink by an independent fair bit leaves both marginals
  unchanged but gives axis zero. Both A sums are one by (9).
  A marginal depending on **A alone** need not satisfy (9);
  $O=A$ already breaks the independence induction. Independent
  noisy cribbing would require $`W(y,o\mid a,b)=P(y\mid a,b)K(o\mid a)`$
  on every row, not a factorization after averaging inputs. Neither
  that marginal alone nor failure of the partition test classifies
  an arbitrary table.
* Feedback of the decoder's actual output is a different model
  [C6,C11]. Its A/M axes are ordinary one-user maxima with the other
  input fixed: give the other message, making that input known
  from the output past. This need not hold for a private tape.
  For general private feedback, finite independent strategy books
  give achievable A sum records $`n^{-1}I(M_A,M_B;Y^n)`$ by resetting
  and repeating them as a MAC. Fano gives equality only after
  taking the supremum. The no-feedback sum is computable by
  product nets, so strict improvement is computably enumerable.
  For supplied rational channels and finite codes the exact joint
  error and zero-error flag are computable by summing trajectories
  (Lean 4: `GFMAC2.Code.error_program`). Neither this calculation
  nor enumerating rational books gives a two-sided stopping rule.

## References and scope of attribution

The specific budget transformation, finite comparisons, binding-loss
algorithm, residual and fixed-cap estimates, parity evaluations and
observation tests should be distinguished from the classical
capacity and coding results below. Section and theorem numbers for
preprints refer to the linked versions. Lean names are relative to
`ExtraChannels` except for `Relay.*`; exact finite examples do not
certify the asymptotic assertions.

* **[I1]** Z. Bar-Yossef, Y. Birk, T. S. Jayram and T. Kol, “Index
  Coding With Side Information,” IEEE TIT (2011),
  [doi:10.1109/TIT.2010.2103753](https://doi.org/10.1109/TIT.2010.2103753).
  N. Alon, A. Hassidim, E. Lubetzky, U. Stav and A. Weinstein,
  “Broadcasting with Side Information,” FOCS (2008),
  [doi:10.1109/FOCS.2008.41](https://doi.org/10.1109/FOCS.2008.41).
* **[I2]** A. Blasiak, R. Kleinberg and E. Lubetzky, “Broadcasting
  With Side Information: Bounding and Approximating the Broadcast
  Rate,” IEEE TIT (2013), [doi:10.1109/TIT.2013.2264472](https://doi.org/10.1109/TIT.2013.2264472).
  A. Mazumdar, “On a Duality Between Recoverable Distributed Storage
  and Index Coding,” ISIT (2014), [doi:10.1109/ISIT.2014.6875179](https://doi.org/10.1109/ISIT.2014.6875179).
* **[I3]** F. Arbabjolfaei and Y.-H. Kim, “Three Stories on a
  Two-Sided Coin: Index Coding, Locally Recoverable Distributed
  Storage, and Guessing Games on Graphs,” Allerton (2015),
  [doi:10.1109/ALLERTON.2015.7447094](https://doi.org/10.1109/ALLERTON.2015.7447094).
* **[I4]** F. Arbabjolfaei and Y.-H. Kim, “Generalized Lexicographic
  Products and the Index Coding Capacity,” IEEE TIT (2020),
  [doi:10.1109/TIT.2019.2961919](https://doi.org/10.1109/TIT.2019.2961919),
  [arXiv:1608.03689v2](https://arxiv.org/abs/1608.03689v2), Theorem 2.
  S. Unal and A. B. Wagner, “A Rate-Distortion Approach to Index
  Coding,” IEEE TIT (2016), [doi:10.1109/TIT.2016.2608943](https://doi.org/10.1109/TIT.2016.2608943)
  (external receiver side information rather than charged arcs).
* **[I5]** E. Lubetzky and U. Stav, “Nonlinear Index Coding
  Outperforming the Linear Optimum,” IEEE TIT 55 (2009), 3544-3551,
  [doi:10.1109/TIT.2009.2023702](https://doi.org/10.1109/TIT.2009.2023702).
* **[M1]** L. Ozarow, “On a Source-Coding Problem with Two Channels
  and Three Receivers,” Bell System Technical Journal (1980),
  [doi:10.1002/j.1538-7305.1980.tb03344.x](https://doi.org/10.1002/j.1538-7305.1980.tb03344.x).
  A. El Gamal and T. M. Cover, “Achievable Rates for Multiple
  Descriptions,” IEEE TIT (1982), [doi:10.1109/TIT.1982.1056588](https://doi.org/10.1109/TIT.1982.1056588).
* **[M2]** Z. Zhang and T. Berger, “New Results in Binary Multiple
  Descriptions,” IEEE TIT (1987), [doi:10.1109/TIT.1987.1057330](https://doi.org/10.1109/TIT.1987.1057330).
  These classical two-description problems do not have the above
  growing system of singleton and row demands.
* **[M3]** C. Li, S. Weber and J. M. Walsh, “Computer Aided Proofs
  for Rate Regions of Independent Distributed Source Coding Problems,”
  NetCod (2015), 81-85, [doi:10.1109/NETCOD.2015.7176794](https://doi.org/10.1109/NETCOD.2015.7176794).
* **[M4]** A. Kimura, T. Uyematsu, S. Kuzuoka and S. Watanabe,
  “Universal Source Coding Over Generalized Complementary Delivery
  Networks,” IEEE TIT (2009), [doi:10.1109/TIT.2008.2011438](https://doi.org/10.1109/TIT.2008.2011438).
* **[S1]** C. E. Shannon, “Coding Theorems for a Discrete Source
  With a Fidelity Criterion,” IRE National Convention Record (1959).
  D. Slepian and J. K. Wolf, “Noiseless Coding of Correlated Information
  Sources,” IEEE TIT (1973). A. D. Wyner and J. Ziv, “The Rate-Distortion
  Function for Source Coding with Side Information at the Decoder,”
  IEEE TIT (1976).
* **[S2]** T. Berger, “Multiterminal Source Coding,” in G. Longo,
  ed., *The Information Theory Approach to Communications*, CISM
  229, Springer (1978). S.-Y. Tung, *Multiterminal Source Coding*,
  Ph.D. dissertation, Cornell University (1978).
* **[S3]** M. Gastpar, “The Wyner-Ziv Problem With Multiple Sources,”
  IEEE TIT 50 (2004), 2762-2768, Section V, Theorem 6,
  [doi:10.1109/TIT.2004.836707](https://doi.org/10.1109/TIT.2004.836707).
* **[S4]** A. B. Wagner and V. Anantharam, “An Improved Outer Bound
  for Multiterminal Source Coding,” IEEE TIT (2008),
  [doi:10.1109/TIT.2008.920249](https://doi.org/10.1109/TIT.2008.920249);
  preprint “An Infeasibility Result for the Multiterminal Source-Coding Problem,”
  [arXiv:cs/0511103v1](https://arxiv.org/abs/cs/0511103v1), Theorem 1,
  Propositions 1 and 7 and Appendix F (closed inner bound).
* **[S5]** A. D. Wyner, “The Common Information of Two Dependent
  Random Variables,” IEEE TIT (1975), [doi:10.1109/TIT.1975.1055346](https://doi.org/10.1109/TIT.1975.1055346).
  W. Liu, G. Xu and B. Chen, “The Common Information of N Dependent
  Random Variables,” Allerton (2010), [doi:10.1109/ALLERTON.2010.5706995](https://doi.org/10.1109/ALLERTON.2010.5706995).
* **[S6]** T. Berger and R. W. Yeung, “Multiterminal Source Encoding
  With One Distortion Criterion,” IEEE TIT (1989),
  [doi:10.1109/18.32119](https://doi.org/10.1109/18.32119).
  T. A. Courtade and T. Weissman, “Multiterminal Source Coding Under
  Logarithmic Loss,” IEEE TIT (2014), [doi:10.1109/TIT.2013.2288257](https://doi.org/10.1109/TIT.2013.2288257)
  (distinct log-loss and CEO results, not general bounded losses).
* **[S7]** J. Körner and K. Marton, “How to Encode the Modulo-Two Sum
  of Binary Sources,” IEEE TIT (1979), [doi:10.1109/TIT.1979.1056022](https://doi.org/10.1109/TIT.1979.1056022).
  D. Krithivasan and S. S. Pradhan, “Distributed Source Coding Using
  Abelian Group Codes: A New Achievable Rate-Distortion Region,”
  IEEE TIT (2011), [doi:10.1109/TIT.2010.2103852](https://doi.org/10.1109/TIT.2010.2103852).
  S. H. Lim, C. Feng, A. Pastore, B. Nazer and M. Gastpar,
  “Towards an Algebraic Network Information Theory: Distributed
  Lossy Computation of Linear Functions,” ISIT (2019),
  [doi:10.1109/ISIT.2019.8849363](https://doi.org/10.1109/ISIT.2019.8849363).
* **[S8]** H. Yamamoto, “Wyner-Ziv Theory for a General Function
  of the Correlated Sources,” IEEE TIT (1982),
  [doi:10.1109/TIT.1982.1056560](https://doi.org/10.1109/TIT.1982.1056560)
  (one encoded source and decoder side information).
  A. Orlitsky and J. R. Roche, “Coding for Computing,”
  IEEE TIT (2001), [doi:10.1109/18.915643](https://doi.org/10.1109/18.915643).
  M. Sefidgaran and A. Tchamkerten, “On Computing a
  Function of Correlated Sources,” [arXiv:1107.5806](https://arxiv.org/abs/1107.5806)
  (vanishing-error function computation). S. Basu, D. Seo and
  L. R. Varshney, “Hypergraph-Based Source Codes for Function
  Computation Under Maximal Distortion,” [doi:10.1109/JSAIT.2022.3232222](https://doi.org/10.1109/JSAIT.2022.3232222)
  (vanishing expected tolerance violation).
* **[S9]** T. B. Adikari and S. C. Draper, “Two-Terminal Source Coding
  With Common Sum Reconstruction,” ISIT (2022),
  [doi:10.1109/ISIT50566.2022.9834771](https://doi.org/10.1109/ISIT50566.2022.9834771)
  (common reconstructions, not the one-reader problem).
* **[S10]** S. Jana, “Alphabet Sizes of Auxiliary Variables in
  Canonical Inner Bounds,” [arXiv:0810.1973v1](https://arxiv.org/abs/0810.1973v1)
  (2008), Lemma 2.2 (extreme points); “Unified Theory of Source
  Coding,” Part I, “Two Terminal Problems,” [arXiv:cs/0508118](https://arxiv.org/abs/cs/0508118),
  and Part II, “Multiterminal Problems,” [arXiv:cs/0508119](https://arxiv.org/abs/cs/0508119)
  (2005).
* **[S11]** W. Gu and M. Effros, “On Approximating the Rate Region
  for Source Coding with Coded Side Information,” ITW (2007),
  [doi:10.1109/ITW.2007.4313113](https://doi.org/10.1109/ITW.2007.4313113).
  W. Gu, S. Jana and M. Effros, “On Approximating the Rate Regions
  for Lossy Source Coding with Coded and Uncoded Side Information,”
  ISIT (2008), [doi:10.1109/ISIT.2008.4595373](https://doi.org/10.1109/ISIT.2008.4595373).
* **[S12]** G. Ku, J. Ren and J. M. Walsh, “Computing the Rate
  Distortion Region for the CEO Problem With Independent Sources,”
  IEEE TSP 63 (2015), 567-575, [doi:10.1109/TSP.2014.2379631](https://doi.org/10.1109/TSP.2014.2379631).
  J. Tang and Q. Yang, “Rate-Distortion Analysis of Distributed
  Indirect Source Coding,” Entropy 27 (2025), 844,
  [doi:10.3390/e27080844](https://doi.org/10.3390/e27080844), Sections 4-5.
* **[S13]** A. D. Wyner, “On Source Coding with Side Information at
  the Decoder,” IEEE TIT 21 (1975), 294-300. R. Ahlswede and
  J. Körner, “Source Coding with Side Information and a Converse
  for Degraded Broadcast Channels,” IEEE TIT 21 (1975), 629-637.
  S. I. Gel'fand and M. S. Pinsker, “Coding of Sources on the
  Basis of Observations with Incomplete Information,” Problems
  of Information Transmission 15 (1979), 115-125
  [Math-Net ppi1487](https://www.mathnet.ru/eng/ppi1487).
* **[S14]** R. Ahlswede and I. Csiszár, “Hypothesis Testing with
  Communication Constraints,” IEEE TIT (1986),
  [doi:10.1109/TIT.1986.1057194](https://doi.org/10.1109/TIT.1986.1057194).
  M. S. Rahman and A. B. Wagner, “On the Optimality of Binning for
  Distributed Hypothesis Testing,” IEEE TIT (2012),
  [doi:10.1109/TIT.2012.2206793](https://doi.org/10.1109/TIT.2012.2206793),
  preprint “Optimality of Binning for Distributed Hypothesis Testing,”
  [arXiv:1101.5984v1](https://arxiv.org/abs/1101.5984v1), Theorem 2.
  A. Zaidi, “Rate-Exponent Region for a Class of Distributed
  Hypothesis Testing Against Conditional Independence Problems,”
  IEEE TIT 69 (2023), 703-718, [doi:10.1109/TIT.2022.3208814](https://doi.org/10.1109/TIT.2022.3208814),
  [arXiv:2107.05538v2](https://arxiv.org/abs/2107.05538v2), Proposition 1 and Theorem 1.
* **[S15]** R. Dobrushin and B. Tsybakov, “Information Transmission
  with Additional Noise,” 1962, [doi:10.1109/TIT.1962.1057738](https://doi.org/10.1109/TIT.1962.1057738).
  J. Wolf and J. Ziv, “Transmission of Noisy Information to a Noisy
  Receiver with Minimum Distortion,” IEEE TIT (1970),
  [doi:10.1109/TIT.1970.1054469](https://doi.org/10.1109/TIT.1970.1054469).
  J. Tang, Q. Yang and D. Gündüz, “Distributed Indirect Source Coding
  with Decoder Side Information,” [arXiv:2405.13483](https://arxiv.org/abs/2405.13483).
  J. Tang and Q. Yang, “Rate-Distortion Region for Distributed Indirect
  Source Coding with Decoder Side Information,”
  [arXiv:2501.13784](https://arxiv.org/abs/2501.13784).
* **[S16]** Y. Uğur, I. Estella Aguerri and A. Zaidi, “Vector Gaussian
  CEO Problem Under Logarithmic Loss and Applications,”
  [arXiv:1811.03933v1](https://arxiv.org/abs/1811.03933v1),
  Section III-A, Definition 3, Theorem 1 and Remark 1 (discrete
  memoryless case with decoder side information; **not** Theorem 1
  in v2, which is Gaussian).
* **[C1]** R. Ahlswede, “Multi-Way Communication Channels,” Second
  International Symposium on Information Theory, proceedings (1973);
  H. Liao, *Multiple Access Channels*, Ph.D. dissertation, University
  of Hawaii (1972). See also A. El Gamal and Y.-H. Kim, *Network
  Information Theory*, Cambridge University Press (2011).
* **[C2]** A. Lapidoth and Y. Steinberg, “The Multiple-Access Channel
  With Causal Side Information: Double State,” IEEE TIT 59 (2013),
  1379-1393, Propositions 1-3,
  [doi:10.1109/TIT.2012.2230214](https://doi.org/10.1109/TIT.2012.2230214).
  Compare the same authors, “The Multiple-Access Channel With Causal
  Side Information: Common State,” IEEE TIT 59 (2013), 32-50, Proposition 2,
  [doi:10.1109/TIT.2012.2216096](https://doi.org/10.1109/TIT.2012.2216096).
* **[C3]** T. M. Cover and A. El Gamal, “Capacity Theorems for the
  Relay Channel,” IEEE TIT (1979),
  [doi:10.1109/TIT.1979.1056084](https://doi.org/10.1109/TIT.1979.1056084).
  A. El Gamal and M. Aref, “The
  Capacity of the Semideterministic Relay Channel,” IEEE TIT (1982),
  [doi:10.1109/TIT.1982.1056502](https://doi.org/10.1109/TIT.1982.1056502).
  R. Kolte, A. Özgür and H. H. Permuter, “Cooperative Binning for
  Semideterministic Channels,” IEEE TIT (2016),
  [doi:10.1109/TIT.2016.2515095](https://doi.org/10.1109/TIT.2016.2515095),
  [arXiv:1508.05149v2](https://arxiv.org/abs/1508.05149v2), Theorems 1, 4 and 5.
* **[C4]** F. M. J. Willems, *Information-Theoretical Results for
  the Discrete Memoryless Multiple Access Channel*, Ph.D. dissertation,
  KU Leuven (1982); F. M. J. Willems and E. C. van der Meulen, “The
  Discrete Memoryless Multiple-Access Channel With Cribbing Encoders,”
  IEEE TIT (1985), [doi:10.1109/TIT.1985.1057042](https://doi.org/10.1109/TIT.1985.1057042).
* **[C5]** H. Asnani and H. H. Permuter, “Multiple-Access Channel
  With Partial and Controlled Cribbing Encoders,” IEEE TIT (2013),
  [doi:10.1109/TIT.2012.2231462](https://doi.org/10.1109/TIT.2012.2231462);
  [arXiv:1103.4007v1](https://arxiv.org/abs/1103.4007v1), Theorem 1.
* **[C6]** T. M. Cover and C. S. K. Leung, “An Achievable Rate
  Region for the Multiple-Access Channel With Feedback,” IEEE TIT
  (1981), [doi:10.1109/TIT.1981.1056357](https://doi.org/10.1109/TIT.1981.1056357).
  A. B. Carleial, “Multiple-Access Channels With Different Generalized
  Feedback Signals,” IEEE TIT (1982), [doi:10.1109/TIT.1982.1056587](https://doi.org/10.1109/TIT.1982.1056587).
  N. Gaarder and J. Wolf, “The Capacity Region of a Multiple-Access
  Discrete Memoryless Channel Can Increase with Feedback,” IEEE TIT
  (1975), [doi:10.1109/TIT.1975.1055312](https://doi.org/10.1109/TIT.1975.1055312).
* **[C7]** G. Dueck, “Maximal Error Capacity Regions Are Smaller
  Than Average Error Capacity Regions for Multi-User Channels,”
  Problems of Control and Information Theory 7 (1978), 11-19.
  T. S. Han, “The Capacity Region of General Multiple-Access
  Channel with Certain Correlated Sources,” Information and Control
  40 (1979), 37-60, [doi:10.1016/S0019-9958(79)90337-1](https://doi.org/10.1016/S0019-9958%2879%2990337-1).
* **[C8]** T. Kopetz, H. Permuter and S. Shamai (Shitz), “Multiple
  Access Channels With Combined Cooperation and Partial Cribbing,”
  IEEE TIT (2016), [doi:10.1109/TIT.2015.2499759](https://doi.org/10.1109/TIT.2015.2499759);
  [arXiv:1404.0832v1](https://arxiv.org/abs/1404.0832v1), Theorem 1.
* **[C9]** A. Lapidoth and Y. Steinberg, “A Note on Multiple-Access
  Channels with Strictly-Causal State Information,”
  [arXiv:1106.0380](https://arxiv.org/abs/1106.0380).
  M. Li, O. Simeone and A. Yener, “Multiple Access Channels with
  States Causally Known at Transmitters,”
  [arXiv:1011.6639v2](https://arxiv.org/abs/1011.6639v2), and
  “Message and State Cooperation in a Relay Channel When Only the
  Relay Knows the State,” [arXiv:1102.0768v2](https://arxiv.org/abs/1102.0768v2).
* **[C10]** I. Issa, A. B. Wagner and S. Kamath, “An Operational
  Approach to Information Leakage,” [arXiv:1807.07878v1](https://arxiv.org/abs/1807.07878v1)
  (related sum of likelihood peaks, not a two-user coding theorem).
* **[C11]** C. E. Shannon, “The Zero Error Capacity of a Noisy Channel,”
  IRE Transactions on Information Theory (1956),
  [doi:10.1109/TIT.1956.1056798](https://doi.org/10.1109/TIT.1956.1056798)
  (ordinary single-user feedback converse, not a MAC region).
* **[A1]** A. Tarski, *A Decision Method for Elementary Algebra and
  Geometry*, 2nd ed., University of California Press (1951).
* **[N1]** Companion manuscript, *Undecidable thresholds for noiseless
  multiple unicast and uncomputable capacities in noisy networks*,
  Appendix A, especially A.7, Theorem A.2 and (A9).
* **[N2]** L. Bowen, M. Chapman, A. Lubotzky and T. Vidick, “The
  Aldous-Lyons Conjecture I: Subgroup Tests,”
  [arXiv:2408.00110v1](https://arxiv.org/abs/2408.00110v1);
  L. Bowen, M. Chapman and T. Vidick, “The Aldous-Lyons Conjecture
  II: Undecidability,” [arXiv:2501.00173v1](https://arxiv.org/abs/2501.00173v1).
  These are the external route to (FA) specified in [N1], not
  sources of the channel comparison itself.
* **[N3]** Companion manuscript, *Capacity gaps for a strictly causal
  relay and saturation of a two-relay diamond*, Section 7,
  Proposition 4 and (22) (one message, including the delay variant).
* **[N4]** Companion manuscript, *Multi-User Information Theory Is
  Uncomputable*, Sections 6.1, 6.5-6.6, 7.7, 7.14-7.15, 7.24,
  8.22 and 10.7-10.8. The computable cases used here do not
  depend on a gap assumption.
