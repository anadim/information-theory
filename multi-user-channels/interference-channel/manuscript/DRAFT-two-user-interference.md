# A four-choice construction for two-user interference capacity

**Research draft, 14 December 2026. Proposed reduction, not independently verified.**

**Claim.** Given the finite-action gap theorem stated below, no algorithm can approximate the sum capacity of every finite **deterministic two-user memoryless interference channel** within a fixed finite additive error in bits per use. The same construction would work for zero-error sum capacity. Both senders have independent private messages, each receiver wants only its own message, and there is no feedback, message sharing, random channel state or assistance. Alphabet sizes grow. This does not address a fixed alphabet, the Gaussian channel or a single named noncomputable real.

The proof does not call a broadcast-capacity oracle or use the repeated-game Fourier/PFR reduction. It reuses the finite-action starting point and the elementary registry idea from broadcast reduction, Section 2. The new ingredient is a choice from four overlapping portions of a bit string. Comparing two choices forces the second encoder to use a nearly fixed permutation of the coordinates, independently of the first encoder's message.

**How this differs from the rare switch.** The previous code spent one switch bit across an entire unknown-length witness. Here every positive port carries two independent selector bits in the attaining code. The second sender copies those choices to the negative ports in a predetermined order; the first sender separately copies the tables in the same order. The receivers can then remove one another's interference. The converse must recover that order even when neither sender uses a copy strategy.

## 1. Input theorem and target gap

Use this finite-action problem, with words written in traversal order. The input is a list of words $\mathcal W$ in $g\ge1$ generators and their inverses, a Boolean predicate on the bits saying which words fix a common vertex, and a rational $0<\eta\le1$. A finite model assigns one permutation per generator on a nonempty finite set. We use the following promise:

- **YES:** There is a finite model in which every vertex passes.
- **NO:** In every finite model at least an $\eta$ fraction of the vertices fail.

The imported hardness assertion is that a machine can be effectively mapped to these cases, YES for halting and NO otherwise. The relevant sources are [Bowen, Chapman, Lubotzky and Vidick, Part I, Sections 1.1, 1.3 and 7, especially Theorem 7.3 and the proof of Corollary 7.5](https://arxiv.org/html/2408.00110v1#S7) and [Bowen, Chapman and Vidick, Part II, Theorem 1.1](https://arxiv.org/html/2501.00173v1#S1.Thmtheorem1). A finitely described strategy samples the stabilizer at a uniform vertex; membership in the stabilizer is exactly a fixation bit. Take the union of the finite word lists and conjoin all positive-probability challenges. Perfect finite success is preserved, and the fraction failing the conjunction dominates the average test failure. The effective loss in the NO case is the one in Part I's Corollary 7.5 proof. Reverse word order once if needed. The argument below is conditional on this precise interface, not on the weaker assertion that some exact finite-model question is undecidable.

We construct a deterministic channel and computable numbers $B$ (an integer) and $\epsilon>0$ (rational), without knowing the size of a model, so that

$$
\begin{array}{ll}
\text{YES:}& C_{\rm sum}^{(0)}=C_{\rm sum}=B,\\
\text{NO:}& C_{\rm sum}^{(0)}\le C_{\rm sum}\le B-\epsilon .
\end{array} \tag{1}
$$

Here $C_{\rm sum}^{(0)}$ is the supremum of rates of zero-error product message codes and $C_{\rm sum}$ uses vanishing average error. All logs and entropies are in bits. Section 8 converts (1) to any fixed additive gap. The constants are intentionally loose.

## 2. Local labels test a fixed matching

Let
$$
s=1+|\mathcal W|+\sum_{w\in\mathcal W}|w|,\qquad
\alpha=\frac{\eta}{32gs}.
$$
Choose an integer $b\ge1$ with $s2^{-b}\le\eta/8$. Each use represents a vertex and carries a $b$-bit challenge $z$. Each vertex has one positive and one negative port per generator. A matching from the positive to negative ports of the same generator on $n$ vertices describes a permutation, positive tail to negative head. Write $N=gn$ for the number of ports of **each** sign.

A vertex supplies a registry $\mathcal R$ of pairs (challenge, paint) for every suffix of the tested words, including the empty word. Use $2|\mathcal W|+1$ paints. It also supplies the proposed fixation bits. The empty challenge must equal $z$, the bits must pass the predicate, a claimed fixed endpoint must have the root challenge, and a claimed moving endpoint must have paint different from the root's. All of this is tested locally.

On success, the label on each port contains the generator name and the following lists, with a fixed order for each generator $a$:

| Suffix in the registry | Positive label at vertex $i$ | Negative label at vertex $j$ |
|---|---|---|
| $av$ | $\mathcal R_i(av)$ | $\mathcal R_j(v)$ |
| $a^{-1}v$ | $\mathcal R_i(v)$ | $\mathcal R_j(a^{-1}v)$ |

On failure use special labels distinguishing generator and sign, never matching the opposite sign or a normal label. Number all possible labels $1,\ldots,L$, padding to $L\ge2$. Everything is finite and local, including the label numbering.

**YES.** Given a model, use its matching. Paint the vertices so that each vertex has different paint from all its distinct tested endpoints. The undirected graph has degree at most $2|\mathcal W|$, since every word acts by a permutation. Greedy coloring suffices. Fill the registry by following the actual paths. For **every** challenge vector all matched labels agree.

**NO.** Fix any bijection of the $N$ positive to the $N$ negative ports, independent of the entire first sender's random input. It need not preserve generator names. Keep all same-generator links and complete the rest arbitrarily within generators, before seeing any challenges. This cannot increase the number of mismatches. Let $D$ be the mismatch count before repair. If $Z$ is the vector of challenges and
$$
H(Z)\ge nb-\epsilon n,\qquad 2s\sqrt{\epsilon}\le\eta/8,
$$
then even with arbitrary registries depending on the challenges and other data,
$$
\mathbb E D\ \ge\ \frac{\eta n}{2s}=16\alpha N. \tag{2}
$$

To see this, at most $sD$ roots either fail a local check or traverse any mismatched edge in any tested word. A failed vertex has a mismatched outgoing port, and at any fixed word step the prefix is a permutation. Else the label comparisons along the path identify the registry entry with the true endpoint's empty entry. In particular, a fixed endpoint cannot be reported as moving. A moving endpoint reported as fixed requires a challenge collision. Thus at least $\eta n$ roots are covered by the bad roots just counted and the union of moved-endpoint collisions.

We use the following coupling fact twice. A length-$l$ word of entropy at least $l\log q-a$ on a $q$-letter alphabet couples to a uniform product word at expected Hamming distance at most $\sqrt{la}$. Sequentially maximally couple each conditional symbol given the original past to a fresh uniform symbol. The latter has uniform law given both pasts. Pinsker in bits and Cauchy-Schwarz bound the sum of the mismatch probabilities by $\sqrt{l(\ln 2)a/2}$ by the entropy chain rule. For a fixed word permutation, the expected moved collisions under uniform challenges are at most $n2^{-b}$. Changing one challenge affects at most two comparisons. Summing over words gives at most $sn(2^{-b}+2\sqrt\epsilon)\le\eta n/4$ expected collisions. This proves (2) with slack. The independence of the matching from $Z$ is essential.

## 3. A four-choice probe that distinguishes labels

Set
$$
w=4L,\quad \tau=\frac{\alpha}{64w},\quad
\rho=2^{-68}\tau^2,\quad m=\left\lceil\frac{w+2}{\rho}\right\rceil,\quad
J=\left\lceil\frac{2\lceil\log L\rceil+3}{\alpha}\right\rceil,\quad
\epsilon=\left(\frac{\alpha}{4(m+w)}\right)^2 .
$$
In particular $\epsilon<1$ and the condition on $\epsilon$ in Section 2 holds.

On four symbols $0,1,2,3$ there are three perfect matchings: $01\mid23,\ 02\mid13,\ 03\mid12$. For label $\ell$ assign them weights
$$
(w_{\ell,1},w_{\ell,2},w_{\ell,3})=(0,\ell,w-\ell).
$$
A table is a string of $F=J(4m+2w)$ bits. For its label, partition it into four disjoint private chunks of $Jm$ bits, one per symbol, and two chunks of $Jw_{\ell,r}$ bits for each matching $r$, one per pair. A choice $a$ reads its private chunk and the chunk of the pair containing $a$ in each matching, in the stated order. Denote the resulting $h=J(m+w)$ bits by $P_\ell(X,a)$.

Two reads of this same table have exactly $h+Jd_\ell(a,a')$ **distinct bit positions** in their union, where
$$
d_\ell(a,a')=m\,1_{a\ne a'}+t_\ell(a,a'),\qquad
t_\ell(a,a')=\begin{cases}
0&a=a',\\
w-w_{\ell,r}&\{a,a'\}\text{ is a pair in matching }r .
\end{cases} \tag{3}
$$
In particular $0\le t_\ell\le w$. The three off-diagonal values are $(w,w-\ell,\ell)$. Their sum is always $2w$; their unordered triple identifies $\ell$ because $1\le\ell\le w/4$. Any permutation of the four symbols permutes the three matchings. Consequently for any two unequal labels, under **any** such relabeling, some matching gives a positive difference of at least one in favor of the first label. For equal labels some difference is nonnegative. This constant-sum property prevents a table for a wrong label from dominating all the comparisons.

## 4. The channel and the information budget

One channel use has the following inputs:

- Sender 1: $z$, its registry and claimed bits, a table $X_j$ on each positive port, a table $X'_j$ on each negative port, and a free $2g$-bit string $T$.
- Sender 2: a positive selector $S$ and a negative selector $R$, each a list of $g$ four-symbol choices, and a free $gh$-bit string $U$.

Let $A_S$ be the concatenated positive probes using the positive labels and $S$; let $D_R$ be the corresponding negative probes using the negative labels and $R$. The deterministic outputs are
$$
Y_1=(z,X,S,T\oplus R),\qquad
Y_2=(S,R,D_R,U\oplus A_S). \tag{4}
$$
In the first XOR use the two-bit representation of each symbol. Neither the channel nor the inputs specify a matching across uses. In particular the selectors are **ordinary sender inputs**, not channel states. The first receiver does not see the registry or the negative tables.

Define
$$
B=b+g(F+h+4).
$$
For a length-$n$ code use the same letters for whole words except $Z$ for the challenge word; thus there are $N=gn$ positive and $N$ negative choices. Let $I_i$ denote the mutual information of sender $i$'s entire input with its own output. For arbitrary independent input words (with arbitrary internal correlations),
$$
\begin{aligned}
I_1&\le H(Z,X)+2N-H(R\mid S),\\
I_2&\le H(S,R)+Nh-H(A_S\mid D_R,S,R).
\end{aligned}
$$
For the first bound, expand the entropy of (4) and subtract $H(S,R)$ upon conditioning on sender 1. For the second, $D_R$ conditioned on $S,R$ is independent of $U$. Given $S,R,U$ one may undo the pad; the unmasked negative-probe entropy cancels. In detail, $H(Y_2)\le H(S,R)+H(D_R\mid S,R)+Nh$, whereas $H(Y_2\mid S,R,U)=H(D_R,A_S\mid S,R)$. The negative tables may depend arbitrarily on the positive tables, challenge and registry. Thus
$$
nB-I_1-I_2\ \ge\
\underbrace{nb+NF-H(Z,X)}_{\text{visible data deficit}}+
\underbrace{2N-H(S)}_{\text{choice deficit}}+
\underbrace{H(A_S\mid D_R,S,R)}_{\text{unrecovered probes}} . \tag{5}
$$
Each term is nonnegative. Fano and data processing apply separately to the two independent messages. In particular an upper bound on $I_1+I_2$ for every $n$ gives the same per-use upper bound on operational sum capacity after normalization. No single-letter optimality claim is used.

**YES code.** Take as blocklength the number of vertices of a perfect model. Both codebooks and receivers know its fixed matching. Sender 1 sends all bits of $Z,X,T$ freely, sets the honest registries, and copies each positive table to its matched negative port. Sender 2 sends all of $S,U$ freely and copies each positive choice to its matched negative port. Receiver 1 computes $R$ from $S$, then unmasks $T$. Receiver 2 permutes the negative probes back into positive order, obtaining $A_S$ exactly, then unmasks $U$. This is a zero-error **Cartesian product** code of rates
$$
(B_1,B_2)=(b+g(F+2),\,g(h+2)),\qquad B_1+B_2=B.
$$
Neither transmitter reads the other's data. Concatenation yields the asserted rate. Even a sequence of finite models with vanishing fraction of failing roots would suffice for capacity in closure: use truthful registries, and fix the payload chunks to zero on the at most $2g$ incident positive tails per failing root. Both receivers know which positions are sacrificed. This variant does not assert finite attainment.

## 5. Comparing two hypothetical readings

For contradiction in NO suppose at some $n$ that $I_1+I_2\ge n(B-\epsilon)$. Each deficit in (5) is at most $n\epsilon$. Let $\Lambda$ be the vector of all $2N$ labels. Its entropy is at most $2N\log L$. Condition on $\Lambda=\lambda$ of positive probability and write $\ell_i,\ell'_j$ for the positive and negative labels. Define
$$
a_\lambda=NF-H(X\mid\Lambda=\lambda),\qquad
b_\lambda(s,r)=H(A_s\mid D_r,\Lambda=\lambda).
$$
The law of $(S,R)$ is unaffected by this conditioning. Therefore
$$
\mathbb E a_\Lambda\le n\epsilon+2N\log L,\qquad
\mathbb E_{\Lambda,S,R}b_\Lambda(S,R)\le n\epsilon. \tag{6}
$$
The first inequality charges the **entire** entropy cost of the possibly data-dependent labels. The second is conditioning reducing entropy on average.

For any fixed two selector pairs $(s,r),(s',r')$, read both from the *same* sender-1 word. By (3) the joint positive entropy is at least the number of distinct positive bits read minus $a_\lambda$ (discarding the unread bits loses at most their count). Joint negative entropy is at most the number of distinct negative bits read. Bound the conditional entropy of the two positive probes given both negative probes by $b_\lambda(s,r)+b_\lambda(s',r')$. Cancelling $Nh$ gives
$$
\sum_i d_{\ell_i}(s_i,s'_i)
\le \sum_j d_{\ell'_j}(r_j,r'_j)
+\frac{a_\lambda+b_\lambda(s,r)+b_\lambda(s',r')}{J}. \tag{7}
$$
No invertibility or probabilistic independence of the table entries was used.

Couple $S$ to a uniform product word $V\in[4]^N$ by Section 2, with $\mathbb E d_H(S,V)\le\sqrt{Nn\epsilon}\le N\sqrt\epsilon$. Attach $R$ by its conditional law given $S$. Freeze this joint distribution once, without reference to sender 1. For **any coupling** of uniform product words $V,V'$, generate $(S,R)$ and $(S',R')$ from the respective conditional kernels given $V,V'$, independently given those words. The coupling of the two ideal words may be chosen separately for each label vector. Both selector marginals still have the original law for every $\lambda$.

Changing the two positive words in (7) to their ideal versions costs at most $2N(m+w)\sqrt\epsilon$ in expectation. Consequently
$$
\mathbb E\sum_i d_{\ell_i}(V_i,V'_i)
\le\mathbb E\sum_j d_{\ell'_j}(R_j,R'_j)+N e_\lambda,\qquad
\mathbb E_\Lambda e_\Lambda\le 2\alpha, \tag{8}
$$
where $e_\lambda=2(m+w)\sqrt\epsilon+(a_\lambda+2\mathbb E_{S,R}b_\lambda(S,R))/(JN)$. The mean bound follows from (6), $n\le N$, and the choice of $J,\epsilon$. The distribution of $R$ given $V$ is a single kernel independent of the labels. Crucially, (8) compares two trials analytically; it does **not** ask a physical decoder to see both trials.

## 6. Why the choices must nearly be a permutation

First take $V$ uniform and change each symbol independently to a uniformly random *different* symbol to obtain $V'$. Each ideal coordinate changes. Using (8), the lower bound $m$ on the positive distances and the upper bound $m\,1_{R_j\ne R'_j}+w$ on negative distances, and averaging over labels, gives
$$
\frac1N\sum_j p_j\le\frac{w+2\alpha}{m}\le\rho,\qquad
p_j=\Pr(R_j=R'_j). \tag{9}
$$

**Four-color lemma.** Under this coupling, for any one randomized output symbol $C$ obtained by a kernel from $V$, with $C'$ generated independently given $V'$ by the same kernel, put $p=\Pr(C=C')$. There is an input position $i$ and a permutation $\sigma$ of four symbols with
$$
\Pr(C\ne\sigma(V_i))\le 2^{32}\sqrt p. \tag{10}
$$

**Proof.** The case $p\ge 2^{-64}$ is trivial. Otherwise write $F_a=1_{C=a}$, $f_a(V)=\mathbb E[F_a\mid V]$, $\mu_a=\mathbb E f_a$. Expand $f_a$ in the orthogonal product basis (constant and three mean-zero basis functions per coordinate), grouping by the set of nonconstant coordinates. The one-coordinate transition has eigenvalue $-1/3$ on mean-zero functions, hence each degree-$l$ component has multiplier $(-1/3)^l$. Independence of the kernel draws gives
$$
p=\frac43\sum_a(\mu_a-1/4)^2
+\frac13\sum_a\mathbb E\operatorname{Var}(F_a\mid V)
+\sum_a\sum_{l\ge2}\big(1/3+(-1/3)^l\big)\|f_a^{=l}\|_2^2.
$$
This follows by replacing the degree-one mass by the total mass minus the constant and higher levels and using $\sum_a\mathbb E F_a^2=1$. Every higher coefficient is at least $1/4$. Thus for one color, writing $F=F_a$, its degree-at-most-one projection $G=\mu_a+\sum_i G_i(V_i)$ satisfies
$$
\mathbb E(F-G)^2\le4p,\quad |\mu_a-1/4|\le\sqrt p,\quad
v=\sum_i v_i\ge1/8,\qquad v_i=\mathbb E G_i^2.
$$
Here the $G_i=\mathbb E[F\mid V_i]-\mu_a$ are independent, centered, bounded by one, and $v\le1$. The sixth moment of their sum is at most $6^6$: group terms by partitions of the six factors into equal indices; singleton blocks vanish, and for a partition with $r$ blocks of size at least two the absolute contribution is at most $(\sum_i v_i)^r\le1$. Thus $\mathbb E(1+|G|)^6\le 2^5(2^6+6^6)<2^{24}$. Using $F^2=F$ and Cauchy-Schwarz,
$$
\mathbb E(G^2-G)^2
\le \sqrt{\mathbb E(G-F)^2}\sqrt{\mathbb E(1+|G|)^6}
\le 2^{13}\sqrt p .
$$
The degree-two portion of $G^2-G$ is $2\sum_{i<j}G_iG_j$, of squared norm $4\sum_{i<j}v_iv_j\ge2v(v-\max_i v_i)$. Hence at a maximizing $i$, $\mathbb E(F-\mathbb E[F\mid V_i])^2\le 2^{16}\sqrt p$. Rounding that conditional expectation at $1/2$ errs with probability at most twice this, since $\min(t,1-t)\le2t(1-t)$.

Each rounded color class must be a singleton event in its coordinate: its probability is a multiple of $1/4$ within $2^{17}\sqrt p+\sqrt p$ of $1/4$. Different colors must use the same coordinate, since two singleton events on different coordinates intersect with probability $1/16$, larger than the sum of their errors. On that coordinate the singletons must be distinct for the same reason. The four errors sum to at most $2^{19}\sqrt p$. This proves (10). $\square$

Applying (10) to each negative position and using (9) and Jensen gives choices $\widehat R_j=\sigma_j(V_{i(j)})$ with total expected errors at most $2^{32}\sqrt{\rho}\,N\le\tau N$. These functions depend only on the selector law. They work for every subsequent coupling because each one-copy marginal stays fixed.

**No missing coordinates.** Let $I$ be the positive coordinates unused by $i(j)$. Change exactly those coordinates of $V$ by fixed derangements and leave the rest unchanged. The resulting $V'$ is uniform. Every predicted output remains the same, so $\mathbb E d_H(R,R')\le2\tau N$. By (8),
$$
m|I|\le[2\tau(m+w)+2\alpha]N,\qquad |I|\le5\tau N.
$$
Here $m\ge w$ and $2\alpha/m\le\tau$. Keep one representative for each used coordinate and reassign duplicates bijectively to the missing positions. Now $j\mapsto i(j)$ is a bijection and total prediction error is at most $6\tau N$. **This matching is fixed before looking at the first encoder's word.**

## 7. Why the matching preserves the labels

Fix $\lambda$. For each positive $i$ and its now unique paired negative $j$, the symbol permutation $\sigma_j$ induces a permutation of the three pair matchings. Choose a matching maximizing
$$
t_{\ell_i}(a,a')-t_{\ell'_j}(\sigma_j(a),\sigma_j(a'))
$$
where $a,a'$ are paired by that matching. The expression is constant across its two pairs. By Section 3 its maximum is at least $1_{\ell_i\ne\ell'_j}$. Obtain $V'$ by sending each $V_i$ to its partner in this chosen matching. This is a product of fixed derangements for the conditioned label vector, so both ideal marginals are uniform.

Every positive distance includes $m$. Every actual negative distance includes **at most** $m$ from the large private chunks, even on prediction errors. Only the small $t$ term can hurt, and it changes by at most $w$ per position on which either prediction is wrong. Hence (8) implies
$$
\#\{j:\ell_{i(j)}\ne\ell'_j\}
\le N e_\lambda+12w\tau N.
$$
Taking the label average bounds the expected mismatch by $(2\alpha+12w\tau)N<3\alpha N$. On the other hand (5) implies $H(Z)\ge nb-n\epsilon$, so (2) gives at least $16\alpha N$ for this same fixed matching. Contradiction. This proves the NO bound for every block length. The use of derangements at every position in this last comparison is why a large factor $m$ never multiplies the final label error.

## 8. Computational consequences and limits

For an alleged uniform algorithm of fixed error $E$ bits/use, choose an integer $t$ with $t\epsilon>2E$ and group $t$ uses of this same channel into one larger deterministic channel use. The capacity is exactly multiplied by $t$: flatten grouped codes in one direction and pad to a multiple of $t$ in the other. This applies to zero-error codes as well. Compare the algorithm's answer to $t(B-\epsilon/2)$. By (1) this would distinguish the two cases of the input theorem. No test for equality of real numbers, uncomputable choice of blocklength, or additivity assertion about unrelated channels is needed.

The same gap gives undecidability of the strict sum-rate threshold with a supplied rational threshold, of membership of the printed pair $(B_1,B_2)$, and of whether the two users can achieve that pair with a finite zero-error code (using finite attainment in YES). It also gives uncomputability of the whole capacity region in any effective Hausdorff approximation sense, since maximizing the sum is Lipschitz in that metric.

The construction is outside the [El Gamal-Costa injective-interference class](https://ieeexplore.ieee.org/document/1056466): two first-sender inputs differing only in one private table chunk can be indistinguishable for one second-sender input but distinguishable for another. If the interference were a fixed function of the first input recoverable given the second input and its output, that equivalence relation could not depend on the second input.

### Review priorities

The main points to challenge are the entropy comparison under data-dependent labels in (6)-(8), the dimension-independent rounding for a randomized selector in (10), and the order of quantifiers in the final label-dependent coupling. The matching must be independent of the labels; only the two-copy **test** may depend on them. The reduction does not require a bound on the size of a halting witness. This draft does not constitute peer review, a Lean proof, or a priority claim.

The four-color argument is related to the stability of colorings of weak powers of complete graphs; see [Alon, Dinur, Friedgut and Sudakov, *Graph products, Fourier analysis and spectral techniques*](https://people.math.ethz.ch/~sudakovb/tenzor-coloring.pdf). The explicit randomized-kernel estimate used here is proved above.
