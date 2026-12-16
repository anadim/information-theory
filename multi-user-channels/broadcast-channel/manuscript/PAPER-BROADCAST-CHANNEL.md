# Uncomputability of the capacity region and sum capacity of the two-receiver discrete memoryless broadcast channel

**Abstract.** Consider one encoder sending two independent private messages through a finite memoryless channel with rational transition probabilities. For every fixed finite additive error, no algorithm approximates the sum capacity on all such inputs. The same holds for the closed capacity region in the two-sided distance induced by the maximum norm. Even a computably generated family of algorithms indexed by the three alphabet sizes is impossible. The obstruction is not the optimization at a given block length. Every finite level of the cloud-and-binning sum bound is computable, but deciding whether the first level is optimal is $\Pi^0_1$-complete. The reduction can keep any prescribed finite prefix exactly flat. With strictly positive dyadic transition probabilities the eventual increase can exceed a universal positive fraction of the initial value. We also give two fixed-alphabet results, on tables with respectively $4\,359\,484\,699\,140\,161\,536$ and $34\,177\,130\,752$ entries. Here the probabilities and the requested accuracy vary. The second construction needs only 17 outputs at each receiver. Neither construction identifies an individual rational channel with noncomputable capacity.

## 1. The problem and the scope of the results

A channel is a stochastic matrix

$$
 W(y,z\mid x),\qquad
 x\in\mathcal X,\quad y\in\mathcal Y,\quad z\in\mathcal Z .
$$

The alphabets are finite and nonempty. An algorithm receives the entire table, with exact rational entries. One encoder knows both independent uniform messages. The receivers observe only their respective output words. The channel is stationary and memoryless, with no feedback, cost constraint, side information or assistance. Error is averaged over the messages and channel randomness and must vanish. Requiring vanishing error at each receiver or vanishing probability that either errs gives the same region.

Write $C(W)$ for the closure of the achievable nonnegative rate pairs and

$$
 C_\Sigma(W)=\max_{(r_1,r_2)\in C(W)}(r_1+r_2).
$$

All logarithms are to base two. Rates are in bits per use. A region approximation is a finite rational set or rational polytope within the specified two-sided distance

$$
 d_{\rm H}(A,B)=\max\left\{
 \sup_{a\in A}\inf_{b\in B}\|a-b\|_\infty,\,
 \sup_{b\in B}\inf_{a\in A}\|a-b\|_\infty\right\}.
$$

The negative result also applies to any representation from which the maximum of the sum of coordinates is effectively approximable. A numerical algorithm at requested precision must halt for every table and every positive integer $t$ and return a rational answer within $2^{-t}$ of the target. This is stronger than enumerating lower bounds. We write $\mathbf 0'$ for the oracle degree of the halting problem.

The construction uses a finite test in which two players answer independent questions. A channel input can specify any winning transcript, so the encoder need not behave like two separate players. The channel gives each receiver its local question and a payload masked by the corresponding answer. Recovering both payloads at high total rate then forces the existence of two good *local* answer functions. A long block lets those functions represent a large finite permutation action. It is the unbounded size of this witness, not memory in the channel law, that permits the reduction.

The central distinction is between **a finite witness to improvement** and **a bound on how long one has to wait for it**. Given a machine $e$, write $e\downarrow$ if it halts on empty input and $e\uparrow$ otherwise. In a reduction with horizon $T\ge1$, a length is called *protected* if it is at most $T$ on either branch, or is arbitrary on the branch $e\uparrow$. The channel is produced without knowing the branch. Write $M_n$ for the full $n$-use sum bound defined in (1), in bits per block.

| Lengths | Comparison | Quantity | Channel class | Proof input and scope |
|---|---|---|---|---|
| All lengths versus one finite witness | At most $R-k$ versus at least $R$, with $k$ arbitrarily large | $C_\Sigma$, hence $C$ | Varying finite rational tables | Weighted repetition and masking; numerical approximation, not an equality test |
| Protected lengths versus a later witness | $M_j/j=R_0$ versus $M_n/n>R_0+A$ | Full one-letter optimality $C_\Sigma=M_1$ | Varying finite rational tables | Finite actions, binary subspace covering and a hidden switch; many-one completeness |
| Protected lengths versus a later witness | $R$ versus more than $(1+2^{-2092})R$ | Full block sums and $C_\Sigma$ | Positive dyadic product rows, growing alphabets | Signed source and short masks; uniform relative separation |
| One use and the supremum | $M_1=12$; equality versus a resolvable excess on a mesh | Exact decision or requested precision | $(68\,719\,480\,832,5632,11264)$ | History and four-bit repetition estimates; finite batches of queries |
| Protected lengths versus the supremum | $M_j/j=b$; $b$ versus at least $b+\epsilon_*$ | Exact decision or requested precision | $(118\,259\,968,17,17)$ | Selected finite-action test and three-bit repetition estimates; one query, varying gap |

Sections 3 through 5 prove the growing-alphabet results. Sections 6 through 8 give the two fixed-shape reductions. Section 9 states the unresolved questions. The appendices derive the classical repetition estimates used in the first three theorems. No theorem about the capacity of a channel with more receivers is needed.

## 2. The operational sum and its finite levels

### 2.1. A cloud is counted once

Let $O_1=Y^n$, $O_2=Z^n$. Choose any finite random variables $K,U,V$ and any joint law of $(K,U,V,X^n)$, followed by $W^{\otimes n}$. The encoder law need not be deterministic. In a cell $K=k$ put

$$
 J=I(U;O_1)+I(V;O_2)-I(U;V),
$$

with all three terms evaluated in that cell. The full sum bound is

$$
 M_n(W)=\max\left\{\min_{i=1,2} I(K;O_i)+\mathbb E_K J\right\}.
 \tag{1}
$$

The common auxiliary $K$ is called the cloud; $U,V$ are the satellites. At $n=1$ this is the full private-message sum inner bound [C], not its constant-cloud restriction. The minimum in (1) is outside the cell average. A decoder may recover part of the other receiver's private message, but there is no additional common-message demand.

**Proposition 1.** If $J_n^*$ denotes the supremum with constant cloud, then

$$
 C_\Sigma(W)=\sup_{n\ge1}\frac{J_n^*}{n}
            =\sup_{n\ge1}\frac{M_n(W)}n
            =\lim_{n\to\infty}\frac{M_n(W)}n .
 \tag{2}
$$

**Proof.** Apply the two-satellite coding theorem [C] to the channel with one $n$-letter input as a single symbol. Allocate the common rate to private data decoded by both receivers. If the conditional binning cost $I(U;V\mid K)$ exceeds the smaller conditional satellite information, dropping that satellite while preserving the other marginal gives at least the stated sum. Otherwise the cost can be allocated within the two private rates. This proves achievability in closure of the optimized sum divided by $n$.

Conversely, take the actual messages of a code as satellites and the cloud constant. They are independent. If the larger marginal error is $p$, the error-indicator entropy bound gives

$$
 (1-p)\big(\log|\mathcal M_1|+\log|\mathcal M_2|\big)
 \le I(U;Y^n)+I(V;Z^n)+2\le J_n^*+2.
$$

This proves the first two equalities. Concatenating independent trials makes $M_n$ superadditive: the minimum of two sums is at least the sum of the two minima. The rates are bounded by $\log|\mathcal Y|+\log|\mathcal Z|$, so the normalized sequence converges to its supremum. $\square$

### 2.2. What is computable

**Proposition 2.** The real $M_n(W)$ is uniformly computable from $n$ and a rational table. The set

$$
 \mathsf{OPT}_1=\{W:C_\Sigma(W)=M_1(W)\}
$$

is co-computably enumerable.

**Proof.** Write $d=|\mathcal X|^n$. In a cloud cell fix the input marginal and all conditional laws of $(V,X^n)$ given a row $U=u$. Vary the row masses subject to the fixed marginal. The first information in $J$ is affine, and

$$
 I(V;O_2)-I(U;V)=H(V\mid U)-H(V\mid O_2)
$$

is convex in these masses. Some vertex of the feasible polytope is no worse and has at most $d$ positive rows. Apply the same argument to columns. Finally preserve the mean input law, mean $J$ and the two mean cell output entropies. These are $d+2$ real coordinates, so convex combinations of at most $d+3$ cells suffice. They preserve both cloud informations. Thus the maximum in (1) exists on a finite simplex with effective size bounds. Rational nets and the effective continuity modulus of finite entropy compute it, including on faces with zero probabilities.

By (2), failure of optimality is precisely

$$
 \exists n\ge1:\quad M_n(W)/n>M_1(W).
 \tag{3}
$$

Interleave the computations of certified intervals at all lengths and precisions. A strict inequality eventually separates two intervals; a zero difference never needs to be recognized. This is precisely membership of $\mathsf{OPT}_1$ in $\Pi^0_1$. The same argument enumerates the strict rational lower cut of $C_\Sigma$. Consequently a halting oracle suffices both for exact optimality and, by bisection, for numerical evaluation. $\square$

### 2.3. A common upper bound for all cloud cells

Write $U_1=U,U_2=V$. For strictly positive product reference laws $\pi_i$ on the two output words define

$$
 \begin{aligned}
 \mathcal D_{\pi}(O\mid U)&=\mathbb E_U D(P_{O\mid U}\Vert\pi),\\
 \Phi_{\lambda}
 &=J+\sum_i\lambda_i D(P_{O_i}\Vert\pi_i)\\
 &=\sum_i\left[\mathcal D_{\pi_i}(O_i\mid U_i)
       -(1-\lambda_i)D(P_{O_i}\Vert\pi_i)\right]-I(U;V).
 \end{aligned} \tag{4}
$$

When $\lambda_i\ge0$ and $\lambda_1+\lambda_2=1$, the objective in (1) is at most the cell average of $\Phi_\lambda$. Indeed, replace the minimum by the weighted mean and use

$$
 I(K;O_i)=\mathbb E_K D(P_{O_i\mid K}\Vert\pi_i)-D(P_{O_i}\Vert\pi_i).
 \tag{5}
$$

We use $\Phi$ without a subscript for equal weights. With both weights zero the expression is just $J$; this choice is used **only** for a constant cloud. Formula (4) is useful because it charges the dependence of the satellites just once, even for a random choice of active coordinates.

## 3. No algorithm at any fixed additive accuracy

**Theorem 1.** For every fixed finite $E>0$, no total algorithm, on input a rational two-receiver broadcast channel $W$, always returns a rational number within $E$ of $C_\Sigma(W)$. The same holds for approximation of $C(W)$ within $E$ in $d_{\rm H}$. For neither task is there a computable map from $(|\mathcal X|,|\mathcal Y|,|\mathcal Z|)$ to programs solving the task on every rational table of the indicated shape.

### 3.1. The classical comparison problem

Two independent uniform questions take values in $\mathcal Q_1,\mathcal Q_2$. The answers take values in $\mathcal B_1,\mathcal B_2$. A test $G$ assigns a nonnegative weight to each transcript $(q_1,b_1,q_2,b_2)$. At length $n$ each player applies an arbitrary function to its **entire** local question word. Denote the product of the $n$ resulting weights by $G^{[n]}$. For $0\le\lambda_i\le1$ let

$$
 \nu_{\lambda,n}(G)=\max\mathbb E\big[f_1(Q_1)f_2(Q_2)G^{[n]}\big],
 \qquad f_i\ge0,\quad \|f_i\|_{1/\lambda_i}=1,
 \tag{6}
$$

where $Q_i$ now denotes the question word, the norms are under uniform measure, and the maximum also ranges over both answer functions. At $\lambda_i=0$ take $f_i=1$. Write $v_n$ for the unweighted maximum and $\nu_n$ for the two unit second-moment weights. For Boolean tests $v_n$ is the probability of winning every coordinate. Randomization does not improve the maximum: fix the random tables by averaging. Define $\rho(G)=\sup_n v_n^{1/n}$, which is the limit by concatenation, with the all-zero case interpreted separately. There is no assumption that $v_n=v_1^n$.

We use the following form of the weighted repetition theorem [D1]. From $e$ one can compute a rational test with dyadic uniform question spaces, a common power-of-two denominator for its weights in $[0,1]$, and a power of two $u\in(0,1]$ such that

$$
 e\downarrow:\ \exists n,\ v_n\ge u^n;
 \qquad e\uparrow:\ \forall n,\ v_n\le(u/4)^n .
 \tag{7}
$$

Here $u$ is part of the output, not a universal absolute gap. In the weighted construction of [D1], each of $g$ permutation generators contributes two ports per use. A private index chooses one of $t$ quadratic changes of coordinates at each port, followed by a scalar test over a field with $p$ elements. The two ends of an honest edge duplicate the same completed data, so coincident indices require only one successful test. With $c=(pt)^{-1/2}$, the benchmark is $u=c^{2g}2^{-g-1}$. The converse recovers a routing independently of the private vertex labels and bounds the nonhalting root by $c^{2g}2^{-g-3}$.

For an independent derivation of the precise interface (7), the Boolean construction in Appendix A suffices: take its loss $\Delta\ge2$, $T=1$ and $u=2^{-2k}$. Thus the proof below does not require an assumption about the computability of game values.

### 3.2. Converting weights to a Boolean test

If $a$ is the number of distinct weights, choose an integer $k\ge4$ as large as desired with

$$
 B_k^2\le2^k,\qquad B_k=1+(k+1)^a .
$$

This is an effective search. Group $k$ copies into one question, and give only the first player a uniform integer threshold between 1 and the $k$th power of the common denominator. Accept if it is at most the numerator of the product on that denominator. The resulting Boolean test $G'$ still has independent uniform questions. All threshold comparisons are constant on at most $B_k$ intervals, since a product depends only on the multiplicities of its factors. For every $j$,

$$
 v_{kj}(G)\le v_j(G')\le B_k^j v_{kj}(G).
 \tag{8}
$$

Ignoring the thresholds proves the first inequality. For the other, implement the original product by hidden thresholds. For each grouped coordinate the first player guesses a uniformly chosen interval from the actual partition and draws a fictitious threshold uniformly in that interval. Conditional on every vector of true thresholds, the probability of guessing every interval is the same and at least $B_k^{-j}$. On success the fictitious thresholds have the correct joint law and every comparison agrees, even for answers chosen using the entire fictitious word. Averaging proves (8). Merely revealing private coins without the interval bound would not justify this step.

The finite witness in (7) can be repeated $k$ times before grouping. Hence

$$
 e\downarrow:\ \rho(G')\ge u^k,\qquad
 e\uparrow:\ \rho(G')\le 2^{-3k/2}u^k .
 \tag{9}
$$

### 3.3. Two entropy inequalities

We record the calculation that turns word strategies into a converse for an arbitrary joint encoder. Let $N_i=|\mathcal Q_i|^n$, $N=N_1N_2$, and let $\mathsf u_i$ be uniform on the $i$th question space of words. In the following inequalities the actual questions need **not** be uniform or independent. Put $D_i=(Q_i,B_i)$ for the two question-answer records. For a nonnegative transcript weight $L$ on words, write $\nu_\lambda(L)$ for (6) with that weight in place of the product. Then

$$
 \begin{aligned}
 &H(D_1,D_2)-\sum_i H(B_i\mid Q_i)
   +\sum_i\lambda_i D(P_{Q_i}\Vert\mathsf u_i)+\mathbb E\log L\\
 &\hspace{35mm}\le \log N+\log\nu_\lambda(L).
 \end{aligned} \tag{10}
$$

Indeed, apply the log-sum inequality against the measure with mass

$$
 L\prod_i P(B_i\mid Q_i)\big(N_iP_{Q_i}(Q_i)\big)^{\lambda_i}.
$$

The factors in parentheses to their indicated powers are admissible local weights. Each conditional answer kernel is a mixture of deterministic whole-word tables. Divide the total mass by $N$ and use (6). Null questions can be assigned arbitrary answers.

For a second version, suppose the two answers are **guesses** drawn independently from local kernels given $(Q_i,U_i)$. Write $\overline L$ for their conditional mean weight given all questions and satellites. Then

$$
 \sum_i I(U_i;Q_i)-I(U;V)
 +\sum_i\lambda_i D(P_{Q_i}\Vert\mathsf u_i)+\mathbb E\log\overline L
 \le\log N+\log\nu_\lambda(L).
 \tag{11}
$$

To see why the local kernels may be separated, put $Q=(Q_1,Q_2)$ and expand

$$
 \sum_i I(U_i;Q_i)-I(U;V)
 =H(Q)-H(Q\mid U,V)
 -\mathbb E_Q D(P_{UV\mid Q}\Vert P_{U\mid Q_1}P_{V\mid Q_2}).
$$

Drop the negative entropy. The conditional divergence and $\mathbb E\log\overline L$ combine by log-sum, replacing the satellite law inside the logarithm by the two independent local conditionals. A second log-sum over $Q$ gives (11). Neither inequality conditions the independent questions in (6) on winning.

### 3.4. A channel with a gap in bits

For a Boolean test $G$ with at least one legal transcript, let $w=\log(|\mathcal Q_1||\mathcal Q_2|)$, $p_i=\lceil\log|\mathcal B_i|\rceil+3$, $P=p_1+p_2$. A channel input consists of a legal transcript and two freely chosen payloads $C_i$ of $p_i$ bits. Receiver $i$ sees

$$
 (Q_i,F_i,C_i\oplus F_i(B_i)).
$$

Here the notation describes one use. The independent fresh functions $F_i$ can be uniform binary matrices acting on fixed-length injective answer encodings. Distinct answers collide after any prescribed difference of payloads with probability $2^{-p_i}$. Put

$$
 \kappa_i=\log\big(1+(|\mathcal B_i|-1)2^{-p_i}\big),\qquad
 \kappa=\kappa_1+\kappa_2\le2\log(9/8)<1 .
$$

With uniform output references, every length satisfies

$$
 J_n^*\ge n(P+w)+\log v_n(G),\qquad
 \Phi_\lambda\le n(P+w+\kappa)+\log\nu_{\lambda,n}(G).
 \tag{12}
$$

For the lower bound choose uniformly a won question-word pair for maximizing tables, and independently choose uniform payloads. Each satellite consists of its own question and payload words and is recovered exactly. Their joint entropy is the claimed score. They are correlated **auxiliaries**, not private messages drawn from a nonrectangular constraint set.

For the upper bound, given $U_i,Q_i$, realize the conditional payload law by an independent random dictionary indexed by answer words. Condition also on the dictionary. For a fixed true answer word a rival differing at $l$ sites has collision probability at most $2^{-lp_i}$. Thus the expected number of consistent answers is at most $2^{n\kappa_i}$. Entropy is bounded by the mean log list size, and the dictionary can be removed from the conditioning. Consequently the masked word given the flags, question and satellite has entropy at least $H(B_i\mid U_i,Q_i)-n\kappa_i$. The flags are fresh jointly with all upstream data.

Expanding (4), bounding the positive carrier entropies by their widths, and using

$$
 I(D_1;D_2)\le I(U,D_1;V,D_2)
 \le I(U;V)+H(D_1\mid U)+H(D_2\mid V)
$$

leaves at most $n(P+\kappa)$ plus the left side of (10) with $L=G^{[n]}$. Its log is zero on the actual legal records. This proves (12) for stochastic encoders as well.

Apply (12) with zero weights to $G'$ and use (2). We obtain

$$
 0\le C_\Sigma-P-w-\log\rho(G')\le\kappa<1 .
 \tag{13}
$$

Here $w$ counts **all** question pairs, even those admitting no legal answers. If there is no legal transcript at all, this is a finite check certifying the nonhalting branch; use a constant channel with benchmark $R=k$. Otherwise $R=P+w+k\log u$ is a computable integer. Equations (9) and (13) yield

$$
 e\uparrow:\ C_\Sigma\le R-k,\qquad
 e\downarrow:\ C_\Sigma\ge R .
 \tag{14}
$$

Choosing $k>2E$ separates the possible answers of an $E$-accurate evaluator. Such an evaluator would decide halting. For compact sets the difference of the maxima of $r_1+r_2$ is at most $2d_{\rm H}$, so a region algorithm would give a sum algorithm with a fixed finite error. Finally, computing the shape from a table, generating the program for that shape and running it would be a single uniform algorithm. This proves Theorem 1. $\square$

## 4. Exact one-letter optimality is $\Pi^0_1$-complete

**Theorem 2.** For any machine $e$ and integers $T,A\ge1$, one can compute a finite rational channel and an integer $R_0$ such that

$$
 \begin{array}{ll}
 M_j=jR_0 & (1\le j\le T),\\
 C_\Sigma=R_0 & (e\uparrow),\\
 M_n/n>R_0+A\ \text{for some }n>T & (e\downarrow).
 \end{array} \tag{15}
$$

In particular $\mathsf{OPT}_1$ is $\Pi^0_1$-complete under computable many-one reductions. This conclusion does not follow merely from (14): neither side of a separated numerical comparison need be equal to a computable lower bound.

**Proof.** Use the four-port Boolean test of Appendix A [D2]. For a computable integer $s\ge256$ fixed before $k$ is chosen, it satisfies

$$
 \nu_j(G)\le 2^{-(2k+\Delta)j}\quad\text{at protected lengths},
 \qquad
 e\downarrow\ \Longrightarrow\ \exists n,\ v_n(G)>2^{-2kn},
 \qquad \Delta=\frac{k}{128s^{10}} .
 \tag{16}
$$

Choose $k\ge3$ with $\Delta\ge A+2$. The width $w$ is an integer and large enough that $r_0=P+w-2k-A\ge0$. Set $R_0=r_0+2$. On an active use employ the channel of Section 3.4. On idle emit independent uniform reference outputs instead. The choice is a binary channel input $S$, not an output. Add the following observations:

* On each arm the encoder chooses a bit $C'_i$. The receiver gets a fresh fair flag $F'_i$ and $C'_i\oplus F'_i S$.
* Receiver 1 also gets an $r_0$-bit string, chosen by the encoder on idle and replaced by independent fair bits on active uses.

To check the upper bound, fix a cloud cell and let $S$ now denote the entire switch word. For the two original outputs $O_i$, the difference between $\Phi_\lambda$ and its average evaluated conditionally on $S$ is exactly

$$
 \sum_i\big[H(S\mid U_i,O_i)-(1-\lambda_i)H(S\mid O_i)\big]
        -H(S\mid U,V).
 \tag{17}
$$

This follows by expanding (4); reference cross-entropies are linear. At a fixed schedule with $m$ active sites the original idle outputs can be deleted. Equations (12) and (16) bound the remaining $\Phi$ by $mr_0$; at $m=0$ only the nonpositive satellite penalty remains.

Adding the two flag-and-bit observations increases $\Phi$ by at most

$$
 2n-\tfrac12\sum_i H(S\mid U_i,O_i).
$$

Indeed, applying a flag word and its bitwise complement to the same input yields two masked words whose exclusive-or is $S$. Conditional subadditivity, averaged over the identically distributed flag choices, proves the entropy charge. In (17) with $\lambda_i=1/2$ the remainder after this charge is nonpositive. The extra string costs at most $r_0$ times the expected number of idle sites, since it is fresh noise on every active site. Thus the complete $\Phi$ is at most $nR_0$. Equations (4) and (5) give the same upper bound for (1); a decoder was never given the schedule.

Independent uniform idle data attain $nR_0$. On the halting branch use the finite all-active witness from (16) and transmit two additional independent bits per use through the flag observations. The first bound in (12) gives $M_n/n>R_0+A$. This proves (15). Taking $T=1$ reduces nonhalting to $\mathsf{OPT}_1$; Proposition 2 gives membership. $\square$

The same argument with $T\ge j$ proves completeness for equality to any prescribed level $M_j/j$. In particular even a long *exact* initial plateau is not an optimality certificate.

## 5. A uniform relative gap with strictly positive dyadic rows

**Theorem 3.** Given $e,T$ and any lower bound on the desired additive separation, one can compute a channel with dyadic probabilities and integers $R,A>0$, with $A$ larger than the prescribed bound, such that

$$
 \begin{aligned}
 W(y,z\mid x)&=W_1(y\mid x)W_2(z\mid x)
       \ \ge\ \frac{2^{-88}}{|\mathcal Y||\mathcal Z|},\\
 M_j/j&=R\quad\text{at every protected length},\\
 e\downarrow&\ \Longrightarrow\
 \exists n>T:\quad M_n/n>R+A>(1+2^{-2092})R .
 \end{aligned} \tag{18}
$$

In particular there is no uniform sum evaluator satisfying
$|\widehat C-C_\Sigma|\le2^{-2095}C_\Sigma$ on this class. The density bound in (18) is relative to the uniform joint output law; it is not a fixed lower bound on the probability of each atom independently of alphabet size.

### 5.1. Keeping the gap proportional to the rate

The proof uses the second, width-controlled test of [D3], derived in Appendix B. For sufficiently large powers of 16, $k\ge2^{48}$, set

$$
 b_0=2^{50}k,\quad d=2^{2048}k,\quad
 w_1=8d+b_0,\quad w_2=8d+4b_0,\quad a=2^{-36}k .
$$

The two question widths are $w_i$ bits. Each answer has a fixed injective encoding of length at most $2^k$ bits. The test is Boolean, with

$$
 \nu_j(G)\le2^{-(2k+a)j}\quad\text{at protected lengths},
 \qquad e\downarrow\ \Longrightarrow\ \exists n,\ v_n(G)>2^{-2kn}.
 \tag{19}
$$

Paying the full answer width as in (12) could destroy a relative gap. We use a $p=4k$ bit payload and a $p$ bit seed on each arm. Write

$$
 L_0=w_1+w_2+2p,\qquad L_{\max}=\max_i w_i+2p.
$$

An active input specifies a legal transcript and the two payloads. Arm $i$ receives $(Q_i,F_i,C_i+f_{B_i}(F_i))$, with an independent uniform seed in the field of $2^p$ elements. The answer bits are the coefficients of the positive powers of the variable, starting at degree **one**. For distinct answers even a prescribed constant shift leaves a nonzero difference polynomial, so the probability of collision is at most $c=2^{-3k}$. Idle inputs produce independent uniform outputs of the same widths. We call these the native outputs; they do not include an activity flag.

### 5.2. A bound that survives selection

We first allow an arbitrary law on $j$ active records, still legal and obeying the output formulas, but possibly selected using the observations. The seeds need no longer be uniform. Let $\Delta_i$ be their mean divergence from uniform conditional on $(Q_i,U_i,B_i,C_i)$ in that law. With $G_c=c+(1-c)G$,

$$
 \Phi\le jL_0+\log\nu_j(G_c)+2\Delta_1+2\Delta_2 .
 \tag{20}
$$

To prove this, fix one arm and suppress its index. At fixed $Q,U$ keep the actual conditional law of $B,C$ and draw a new uniform seed word. Denote the resulting law of the masked word given seed $F$ by $R_F$. For each true $B,C$ the fresh-seed expectation of $R_F(C+f_B(F))$ is at most

$$
 Z_B=\sum_{\tilde b}P(\tilde b\mid Q,U)c^{d_{\rm site}(B,\tilde b)},
$$

where $d_{\rm site}$ counts sites with unequal records, not differing bits within a record. This follows coordinatewise from the shifted collision bound. The divergence of the actual seed-and-mask pair from the comparison law is at most $\Delta$ by projection. Also, by log-sum at fixed $Q,U,B,C$, the mean log likelihood under $R_F$ is at most $\mathbb E\log Z_B+\Delta$ in the actual law. The two charges give

$$
 H(F,C+f_B(F)\mid Q,U)\ge jp-\mathbb E\log Z_B-2\Delta .
$$

For two independent local answer guesses, every failed site requires at least one wrong guess because the actual transcript was legal. Thus $Z_{B_1}Z_{B_2}$ is at most the conditional mean product of $G_c$ for these guesses. Project the negative marginal divergences in (4) onto the questions and use (11). This proves (20) with no answer-cardinality term.

Expanding the product of $G_c$ over subsets of tested sites gives, for $j$ protected,

$$
 \nu_j(G_c)\le\big(2^{-(2k+a)}+c\big)^j
              \le2^{-(2k+a-1)j}.
 \tag{21}
$$

For each subset freeze the unused questions, not the wins. Apply (19) to the remaining word with the two conditional second-moment norms, then average those norms using their unit mean squares. This works because every shorter length is also protected.

### 5.3. An unobserved schedule

Let $S\subseteq\{1,\ldots,n\}$ be the random active set in a cell, $m=\mathbb E|S|$. A bound costing $H(S)$ would be insufficient: its ratio to $m$ can diverge at low activity. We give the needed projection argument.

For one arm, some subset $A\subseteq S$, chosen from $U,S,O_S$, satisfies

$$
 \mathcal D_\pi(O\mid U)
 \le 2m+\mathcal D_\pi(O_A\mid U,A)-H(A\mid U).
 \tag{22}
$$

On a subword the reference means the corresponding product marginal. Fix $U=u$. Put $p(s,v)=P(S=s,O_s=v\mid u)$. Since the complement is filled with independent reference letters, the full density and an attenuated density are

$$
 L(o)=\sum_t\frac{p(t,o_t)}{\pi_t(o_t)},\qquad
 L_-(o)=\sum_t2^{-|t|}\frac{p(t,o_t)}{\pi_t(o_t)} .
$$

The ratio $L_-/L$ is the posterior mean of $2^{-|S|}$, so replacing $\log L$ by $\log L_-$ in an upper bound costs at most the conditional mean of $|S|$. Define a probability law on subrecords by

$$
 \gamma(a,v)=\sum_{t\supseteq a}2^{-|t|}
                   P(S=t,O_a=v\mid u).
$$

Each $t$ contributes through its $2^{|t|}$ subsets. Average $L_-$ over the unused letters first, conditional on $s,o_s$. A term indexed by $t$ then tests only $t\cap s$, so the result is bounded by
$\sum_{a\subseteq s}\gamma(a,o_a)/\pi_a(o_a)$.
Choose $A$ maximizing this summand, with deterministic tie breaking. Concavity of the logarithm and the number of terms cost at most another $|s|$. The expected log of $\gamma(A,O_A)$ can only increase on replacement by the actual conditional subrecord law. This gives (22) on averaging. The choice is existential; (22) need not hold for an arbitrary subset.

Make the two choices $A_1,A_2$, put $I=A_1\cap A_2$, $U'_i=(U_i,A_i)$. Condition the positive projected divergences further on $I$ and expand first on $I$. For the marginal terms use
$D(P_{O_i}\Vert\pi_i)\ge\mathcal D_{\pi_i}(O_{i,I}\mid I)-H(I)$.
The identities

$$
 \begin{aligned}
 I(U;V)+\sum_i H(A_i\mid U_i)
   &= I(U'_1;U'_2)+H(A_1,A_2\mid U,V),\\
 H(I)-I(U'_1;U'_2)
   &=-I(U'_1;U'_2\mid I)+\sum_i H(I\mid U'_i)
 \end{aligned}
$$

and $I\subseteq A_i$ bound the total charge from (22) and the locations by $6m$. What remains is the mean $\Phi$ on the common sites conditional on $I$, with satellites $U'_i$, plus the conditional divergences on the two exclusive subsets. The latter cost at most $L_{\max}(m-\mathbb E|I|)$ in total.

Let $\mathcal L$ contain all input data and the original satellites. Before selection, both full seed words are independent uniform given $\mathcal L$. Project their conditional divergence at the realized sets and then drop excess conditioning. The mean sum of the two seed divergences in (20) is at most

$$
 I(F_1^n,F_2^n;A_1,A_2\mid\mathcal L)
 \le H(A_1,A_2\mid\mathcal L)\le2m .
$$

This step does not assume that selected seeds stay uniform. By (20), (21) and $L_{\max}\le L_0-2k-a+1$, including the empty intersection, the native score satisfies

$$
 \Phi_{\rm native}\le m(L_0-2k-a+11).
 \tag{23}
$$

### 5.4. Positivity without changing the exact floor

Choose

$$
 \varepsilon=2^{-44},\qquad A=2^{-39}k,\qquad
 R=(1-\varepsilon)L_0-2k-A-2 .
 \tag{24}
$$

These rates are integers, $A\ge512$, $R\ge6$, and

$$
 (1-\varepsilon)(L_0-2k-a+11)\le R-1,\qquad
 R<L_0=(16\cdot2^{2048}+5\cdot2^{50}+8)k<2^{2053}k .
$$

For the first inequality the large width cancels: it suffices that
$(1-\varepsilon)a-2k\varepsilon-A\ge14$, already true at $k=2^{48}$.

Independently on each arm replace the whole native symbol by a uniform reference symbol with probability $\varepsilon$, without marking the replacement. For the converse only, couple the replacement masks identically across arms. This preserves the marginals on which (1) depends. Revealing this independent mask, also included with its true law in the references, can only increase each information and divergence. On a fixed retained set apply (23) to the projected upstream law; the dependence charge is counted once. The expected retained activity is $(1-\varepsilon)m$, giving the upper bound $(R-1)m$.

Add a separate output on each arm of size $N=2^{R+2}$. On active sites it is uniform. On idle sites the encoder chooses a cyclic shift of a fixed noise law. To specify that law write $2^R-1=9l+v$ with $0\le v<9$, $t=2l$. Two atoms have probability $1/4$ each. The **densities relative to uniform** of all remaining atoms are as follows:

* $t$ groups, each with one density $4$ and sixteen densities $1/4$;
* $v$ groups, each with one density $2$ and four densities $1/4$;
* $2+t-v$ atoms with density $1$.

There are $N-2$ such atoms and their densities sum to $N/2$. Each group contributes zero to the sum of density times log density. The two heavy atoms therefore give row divergence exactly $R/2$, attained as mutual information by uniform shifts. By the divergence chain rule and further conditioning on the input, each new output adds at most $(n-m)R/2$ to (4). The complete score is at most $nR-m$ at protected lengths. All-idle independent uniform shifts attain $nR$.

Use independent noises in the physical channel. Active joint density is at least $\varepsilon^2$ and idle joint density at least $1/16$. All probabilities are dyadic. On the halting witness in (19), use the won-pair law and payloads of Section 3.4. With the replacement pattern supplied, it suffices to supply the missing local questions and payloads to recover the entire satellite: first reconstruct the question word, then compute all answers and unmask the surviving sites. The expected missing width on both arms is $\varepsilon n L_0$. Hiding the two patterns costs at most $2nh_2(\varepsilon)$, where $h_2$ denotes binary entropy. Hence

$$
 M_n/n>(1-\varepsilon)L_0-2k-2h_2(\varepsilon)\ge R+A.
$$

Since $2^{2092}A=2^{2053}k>R$, the separation in (18) is strict. For $\eta=2^{-2095}$ we have $(1-\eta)(1+2^{-2092})>1+\eta$, so the two relative-error intervals are disjoint. This proves Theorem 3. The protected first level also proves $\Pi^0_1$-completeness of optimality within this positive dyadic class. $\square$

## 6. Fixed alphabets: where the information can reside

The preceding proofs let the alphabet grow. We next fix **all three** alphabet sizes. The number of entries of the table is then constant, but the bit lengths of their numerators and denominators are not. The two constructions use different non-channel inputs: one estimates a single source value by a mesh of queries, whereas the other tests a chosen machine with one query. We state the required estimates for classical word functions explicitly in Sections 7 and 8; they do not concern channel capacity.

### 6.1. Why the precision must vary

For fixed output sizes the sum capacity has a uniform continuity modulus. Suppose corresponding marginal rows are within total variation $\alpha\le1/2$. Couple the outputs conditionally on the input at each site with disagreement probability at most $\alpha$. For any upstream variable $D$,

$$
 |H(O_i^n\mid D)-H(\widetilde O_i^n\mid D)|
 \le n\big[h_2(\alpha)+\alpha\log|\mathcal O_i|\big].
$$

Indeed, bound each conditional entropy of one output word given the other by the error indicators and the lost letters. Apply this twice to each satellite information in $J$ and use (2); the satellite penalty does not change. For any **one** fixed accuracy and shape, a finite rational net of tables therefore admits a finite list of sufficiently good approximate answers, which could be hardwired. This existence argument does not compute the lists as the accuracy changes. It explains why the fixed-shape results below have different quantifiers from Theorem 1.

### 6.2. Recovering a divergence as cloud information

Both constructions use a rare binary observation that is visible at each receiver. We give the conversion once. Suppose an idle cell of length $l$ has private score $lb$ and on each arm its binary word has law $\pi^{\otimes l}$, $\pi(1)=\xi\le1/2$, $\xi>0$. An active cell of the same length has private score $J_{\rm a}$ and the same marginal binary word law $P$ on both arms, not necessarily a product. If

$$
 J_{\rm a}+D(P\Vert\pi^{\otimes l})\ge l(b+a),
$$

then for $0<\tau<1$,

$$
 C_\Sigma\ge b+\tau a-2\tau^2/\xi .
 \tag{25}
$$

Choose the active cell with probability $\tau$. Repeat independently over many blocks, permute all sites uniformly in common, and include the cell choices and permutation in the cloud. Conditional private scores add. On either arm, (5) applied just to the binary observations gives the same cloud credit: the mean conditional divergence less the aggregate divergence. After permutation the aggregate word is uniform given its count of ones. The count fraction converges to $(1-\tau)\xi+\tau\bar p$, with $\bar p$ the mean one-site active probability, by independence of the blocks. Count entropy is sublinear, and the log size of a binary type class divided by the length differs from its binary entropy by at most $\log(n+1)/n$. Writing $\pi_{\bar p}=(1-\bar p,\bar p)$, the limiting aggregate divergence per use is

$$
 D\big((1-\tau)\pi+\tau\pi_{\bar p}\,\Vert\,\pi\big)
 \le\frac{\tau^2}{\ln2}\sum_z\frac{(\pi_{\bar p}(z)-\pi(z))^2}{\pi(z)}
 \le 2\tau^2/\xi .
$$

The last sum is maximized at a point mass. This proves (25). Independence of the two arms' binary observations is not needed. In particular, no bound on the size of the active witness enters the gain in (25).

## 7. A fixed shape with a known one-letter optimum of 12

**Theorem 4.** On the single alphabet shape

$$
 (|\mathcal X|,|\mathcal Y|,|\mathcal Z|)
   =(68\,719\,480\,832,\ 5632,\ 11264),
 \tag{26}
$$

there is no algorithm for $C_\Sigma$ to arbitrary requested precision and no decision algorithm for $\mathsf{OPT}_1$. The hard family has $M_1=12$ exactly. Each of the two uniform problems has degree $\mathbf 0'$ under oracle reductions. The lower bound here uses finite batches of queries, not a many-one reduction.

### 7.1. The four-bit comparison theorem

The non-channel input is the finite-history and four-bit word-function estimate [H]. We specify its normalization because a bound for unweighted functions alone, or just a first-order expansion of the supremum, would not suffice. There is a real $S_*\in[0,1]$ of degree $\mathbf 0'$ from the finite-action history construction [F]. Its value is not an input to the channel algorithm. Let

$$
 \beta=2^{-k},\quad H_0=4096,\quad R_{\rm h}=37584,\quad
 u=\beta^{4H_0},\quad \delta=u^2,\quad
 \omega=\frac{\beta\log(1+u)}{R_{\rm h}}S_* .
$$

For all sufficiently large $k$ there are uniformly computable positive site weights $W_{\beta,m}$, indexed by 17-bit modes $m$. Questions $q_i$ and answers $a_i$ are four bits each. The weights depend, besides $m$, only on

$$
 E=(a_1\oplus q_2,\ q_1\oplus a_2),
 \qquad 1023/1024<W_{\beta,m}(E)<1025/1024.
$$

In the comparison, each local answer function reports both an answer and a mode. The reports may differ. Use

$$
 \widetilde W=(167/168)^{\mathbf1_{\{m_1\ne m_2\}}} W_{\beta,m_1}(E),
 \qquad \lambda=(1/4,3/4).
$$

Let $P_+$ be the supremum of $n^{-1}\log\nu_{\lambda,n}(\widetilde W)$. In $P_-$ take only unweighted trials with a prescribed common mode word and answers $a_1=Pq_1,\ a_2=P^{\mathsf t}q_2$, for the bit permutations $P$ of the finite history diagrams. The inputs needed from [H] are

$$
 \omega-O(u^2)\le P_-\le P_+\le\omega+O(u^2),\qquad
 \nu_{\lambda,1}(\widetilde W)\le1-c_0\beta^2
 \tag{27}
$$

with fixed $c_0>0$. The estimates are for arbitrary nonlinear word maps and the dual norms $4,4/3$ in the upper bound.

The history theorem bounds the accepting fraction on a finite decorated permutation action by $S_*$ plus a constant times its fraction of defects; defect-free finite histories approach $S_*$. The diagram represents a history site by $464\cdot81=R_{\rm h}$ roles. A mode specifies the role and its local label. The number of valid choices is bounded by $39686+460\cdot110+464\cdot80+4\cdot109=127842<2^{17}$; unused indices repeat valid choices. In the comparison theorem the zeroth-order product is formed from one-bit factors

$$
 K_t(e,l)=\frac{1+t(-1)^e+s(-1)^l-ts(-1)^{e+l}}{1+ts},
 \qquad s=\frac{3t+t^3}{1+3t^2},\quad t=2^{-16}.
 \tag{28}
$$

The upper estimate uses a fourth-moment bound, binary subspace covering [P] to recover nearly affine pieces, and a comparison of the perturbed and unperturbed masses of rectangles. The signed contributions of closed walks test both returns and required movements. Their first-order contribution after the defect penalties is the factor $\beta\log(1+u)/R_{\rm h}$ in (27). The one-site bound is separate: equality at zero perturbation forces a common mode, uniform weights and an affine bit permutation with compatible shifts. At a single role no prescribed edge returns to that role. Fixed ports and wrongly paired ports then lose at least order $\beta^2$, larger than the remaining perturbations. The other one-site maps have strict slack by finiteness. This last isolation is what permits an exact decision reduction.

### 7.2. The rational channel

Take a rational parameter $r\in[0,1/2]$. Active inputs consist of both questions, both answers, **one** common mode, and carriers $C_i$ in cyclic groups of orders $q'_1=2,q'_2=4$. Idle inputs specify the two questions, the two carriers and one extra bit. Each receiver sees its question, a binary marker, and the following randomized read. The local active record $B_i=(a_i,m)$ has $l=21$ bits; set it to a dummy on idle.

Draw a uniform index $I\in\{1,\ldots,l\}$, a fair bit $J'$ and a uniform offset $D$ in the local cyclic group. Output flags $(D,J'I)$ and a symbol equal to $C_i$ on idle, or $C_i+D+J'B_i[I]$ on active uses. The index discarded at $J'=0$ can be restored by an independent local draw. Receiver 1 additionally sees the idle bit, or a fresh fair bit on active uses.

Choose $j\ge2$, $L=2^{j+1}$ so large that
$2(j+2)2^{-j}+4/L^2\le\delta/2$, and put $\xi=2^{-L}$. Both markers have probability $\xi$ of being one on idle. On active uses their probability is $\widehat h/L$, where

$$
 h=1-r+\log W_{\beta,m}(E),\qquad
 0\le\widehat h\le2,\qquad |\widehat h-h|\le\delta/4 .
$$

Use rational interval refinement, with the same lookup on $(m,E)$ for both arms. No real-valued probability or equality test on a logarithm is needed. Conditional on the input take the noises independent. The references have uniform questions, the idle marker law, the actual flags, uniform read symbols and a fair extra bit where present. Uniform independent idle data attain $8+3+1=12$ bits per use.

Counting the disjoint input alternatives and the actual output symbols gives

$$
 \begin{aligned}
 |\mathcal X|&=8(2^{16+17}+2^{8+1})=2^{36}+2^{12}=68\,719\,480\,832,\\
 |\mathcal Y|&=16\cdot2\cdot22\cdot2^2\cdot2=5632,\\
 |\mathcal Z|&=16\cdot2\cdot22\cdot4^2=11264,\\
 |\mathcal X||\mathcal Y||\mathcal Z|&=4\,359\,484\,699\,140\,161\,536<10^{19}<10^{80}.
 \end{aligned} \tag{29}
$$

### 7.3. The same read controls the schedule and the answer

Let $S$ be the activity word and let $G_i,F_i$ denote the read symbols and flags. For an upstream context $D'$ jointly independent of the fresh flags with the records, the following inequality holds on a whole word, suppressing the arm index and writing $q=q'_i$:

$$
 H(G\mid F,D')\ge
  \frac{q-1}{q}H(S\mid D')+
  \mathbb E_{\mathcal I}H(B_{\mathcal I}\mid S,D').
 \tag{30}
$$

The restriction $\mathcal I$ independently samples each site with probability $(q-1)/(2q)$ and reads a uniform bit there; the sampled indices are known.

For the one-site proof fix the index. Conditional on the context, draw a dictionary of carrier representatives, one from each conditional law for idle, active-zero and active-one. The dictionary is independent of the category, and revealing it can only reduce entropy. For at least one of the two values of $J'$ the adjusted active representatives differ. If they coincide, averaging the shift gives $(q-1)H(S)/q$. If different, $q-2$ shifts distinguish all three categories and two shifts each merge idle with one active category. With category probabilities $p_0,p_1,p_2$, the inequality $h_2(p_1)+h_2(p_2)\ge H(p_0,p_1,p_2)$ gives at least $(q-1)H(p_0,p_1,p_2)/q$. Thus the actual read dominates in conditional entropy a synthetic read showing the schedule with probability $(q-1)/q$ and also the bit on a subevent of half that probability. Replace sites successively, conditioning on the other reads and their flags. The current flags remain fresh. At the synthetic end the chain rule bounds the entropy of the sampled schedule from below by its sampling fraction times the full entropy; condition the sampled answers further on the entire schedule. This proves (30) without a product assumption on the records.

Given the schedule and other side information $\mathcal A$, the sampled-answer term is at least $-\mathbb E\log Z_B$, where

$$
 Z_B=\sum_{\tilde b}P(\tilde b\mid\mathcal A)\chi^{d_{\rm site}(B,\tilde b)},
 \qquad \chi=1-\frac1{4l}=\frac{83}{84}.
 \tag{31}
$$

Indeed each changed record is detected with probability at least $1/(4l)$, independently across sites. Apply convexity of minus log to the conditional probability that the sampled answers agree. A fixed fraction of the *total* answer entropy would not give (31).

### 7.4. An upper bound uniform over all schedules

Use (4) with $\lambda=(1/4,3/4)$. In a cell first keep only the questions and markers as $O_i$. The schedule contribution is (17). Adding the two reads costs at most $\sum_i[n\log q'_i-H(G_i\mid F_i,U_i,O_i)]$. In (30) the schedule coefficients $1/2,3/4$ dominate $\lambda_1,\lambda_2$, respectively. Since conditioning reduces entropy, the remaining schedule contribution is nonpositive. The extra bit costs at most the expected number of idle sites. Keep the sampled-answer terms.

Fix the schedule with $m_0$ active sites; both full question words include the idle data. Idle markers may be discarded. For the active marker word $D_i$ the increment in (4) on arm $i$ is

$$
 \lambda_i\mathbb E[-\log\pi_{\rm mark}^{\otimes m_0}(D_i)]
 +(1-\lambda_i)H(D_i\mid Q_i)-H(D_i\mid U_i,Q_i).
$$

Dropping the marker from the conditioning of the subtracted sampled-answer entropy costs at most the last entropy, so it cancels. The two weighted click cross-entropies together supply $\mathbb E\sum\widehat h$. The nonclick contribution is at most $4/L^2$ per active site and each marginal marker entropy at most $(j+2)2^{-j}$. Including rounding, the error is bounded by $m_0\delta$, not $n\delta$.

Apply (31) with the contexts $(U_i,Q_i)$ at this schedule. On an unchanged site the two guesses have the correct common mode. On a changed site

$$
 (83/84)(1025/1023)<167/168.
$$

Thus the true product of active weights times the two conditional collision masses is at most the conditional mean of the guessed product of $\widetilde W$. Use (11) with $4,4/3$ weights. Freeze the idle question words, apply the active-word estimate to the two weight slices and average their norms, each of mean at most one. This gives a bound of $8n+m_0P_+$ for the question and guessed-weight terms. The carriers cost $3n$, the extra bit costs $n-m_0$, and the remaining marker contribution is $m_0(1-r+\delta)$. We obtain

$$
 M_n\le12n+\max_{0\le m_0\le n}m_0(P_+-r+\delta).
 \tag{32}
$$

At $n=1$ replace $P_+$ in the active term by the log of the one-site maximum in (27). Since $\delta=o(\beta^2)$ and $r\ge0$, all-idle is optimal: **$M_1=12$ throughout the queried mesh**, including at $r=0$.

### 7.5. Lower bound and reduction

Take an unweighted trial contributing to $P_-$ at length $n$. Reweight the independent uniform question law proportionally to its product of site weights $\mathcal W$, with normalizer $Z=\mathbb E_{\rm unif}\mathcal W$. Then

$$
 H(Q_1,Q_2)+\mathbb E\log\mathcal W=8n+\log Z.
$$

Since the answers are $P Q_1,P^{\mathsf t}Q_2$, the second exclusive-or word is $P^{\mathsf t}$ applied to the first. The first is a bijective function of either question word with the other fixed. Thus each question word remains uniform and independent of the pair of exclusive-or words. With independent uniform carriers, each satellite (its own question and carrier) is recoverable. The private score is $H(Q_1,Q_2)+3n$. The marker word has the same marginal on the two arms, and its divergence from the idle reference is at least $\mathbb E\sum h-n\delta$ by the preceding entropy bounds. The private score plus this divergence, per use, is therefore at least $12-r+n^{-1}\log Z-\delta$.

Set $\tau_0=\delta\xi/16$. Equation (32) and (25) give the two implications

$$
 \begin{aligned}
 r\ge P_++\delta&\ \Longrightarrow\ C_\Sigma=M_1=12,\\
 r\le P_--2\delta&\ \Longrightarrow\ C_\Sigma\ge12+\tau_0\delta/2 .
 \end{aligned} \tag{33}
$$

For the second implication choose a finite trial giving more than $12+3\delta/4$ before mixing. The loss $2\tau_0^2/\xi=\tau_0\delta/8$ is small enough, independently of its length.

Query all multiples of $\delta$ in $[0,1/2]$. With a numerical oracle request error $\tau_0\delta/8$ and mark the points whose answer exceeds $12+\tau_0\delta/4$. With an equality oracle instead, mark precisely the negative answers to $\mathsf{OPT}_1$. In either case the greatest marked point, or zero if none, equals $\omega+O(u^2)$ by (27) and (33). No behavior in the undecided interval is required. Dividing by $\beta\log(1+u)/R_{\rm h}$ recovers $S_*$ within $O(u/\beta)$, which tends effectively to zero given fixed integer bounds on the onset and the error constant. These two integers are independent of the requested precision and can be built into a single program. Either putative algorithm would therefore compute $S_*$. Proposition 2 supplies the reverse oracle bounds, proving Theorem 4. $\square$

## 8. A single query with two 17-symbol outputs

**Theorem 5.** For every $e$ and $T\ge1$ there is a computable rational table of shape $(118\,259\,968,17,17)$ and computable rationals $b,\epsilon_*>0$ such that

$$
 M_j=jb\ (1\le j\le T),\qquad
 e\uparrow:\ C_\Sigma=b,\qquad
 e\downarrow:\ C_\Sigma\ge b+\epsilon_* .
 \tag{34}
$$

Thus $\mathsf{OPT}_1$ is $\Pi^0_1$-complete even at this shape, and a single evaluation at an instance-dependent precision would decide halting. The construction does not certify a uniform positive gap or exact equality after smoothing the table.

### 8.1. The three-bit comparison theorem

The classical input [T] uses the restricted finite-action test [F], not the real $S_*$ from Section 7. Both questions and answers are three-bit strings. There are $M=7218$ modes. A local report is either a dummy $*$ or an answer and mode. For two active reports let $W_{m_1}(E)$ be the computable site weight for the first reported mode, with the two exclusive-or strings $E$ defined as in Section 7. Set $g=2^{-56}$, $e_0=2^{-64}$. The weights lie in $[1-e_0,1+e_0]$. Define

$$
 D_{s,g}=
 \begin{cases}
 1 & \text{two dummies},\\
 1-g & \text{one dummy},\\
 2^{-s}W_{m_1}(E)(1-g)^{\mathbf1_{\{m_1\ne m_2\}}}
        & \text{two active reports}.
 \end{cases}
$$

The comparison theorem supplies $k$, a dyadic $0<r<g/16$, and the site weights. With $\beta=2^{-k}$, $H_0=8192$, $u=\beta^{4H_0}$, $\delta=u^{3/2}=2^{-49152k}$, it gives

$$
 \begin{aligned}
 &\nu_j(D_{r-\delta,g})\le1
       &&\text{at protected lengths},\\
 &e\downarrow:\quad l^{-1}\log\mathbb E_{\rm unif}\mathcal W\ge r+4\delta
       &&\text{for some finite all-active trial}.
 \end{aligned} \tag{35}
$$

Here $\mathcal W$ is the **unpriced** product of the $W_m$ for fixed common modes and local word functions. The two maps in the upper bound can choose their activity patterns separately, using their entire respective words. Neither the actual schedule nor a correct guess of it is furnished to them.

We describe the precision and uniformity of this input. The finite-action test is encoded as a positive integer $m>T$ in a fixed history interpreter. A positive reward at stage $j$ is paired with a later negative reward. With $s_1=0$ the positive tick and separation are

$$
 t_j=s_j+1+\sum_{v=j,\lfloor j/8\rfloor,\ldots>0}(v+3),
 \qquad d_j=j+1,\qquad s_{j+1}=t_j+d_j+1 .
$$

Writing $x_j=2^{-t_j-1}$, $y_j=2^{-d_j}x_j$, the increment from selecting a successful stage is $(2^{-m}x_j-y_j)/2$. Earlier coefficients are nonpositive, the target increment is $y_m/2$, and later positive increments together are below $y_m/8$. The mean success bound $1/2$ on nonhalting inputs applies at an unconditional uniform root, not just on surviving histories. The resulting upper is $1/2+3y_m/8$, against an approachable $1/2+y_m/2$ on halting inputs and a short-history upper of $1/2$. The diagram has $2914$ roles and
$8\cdot192+2\cdot1592+2\cdot1249=7218$ mode labels. The comparison uses the geometric mean of the two orientations of (28) with $t=2^{-86}$. Put $\alpha=\beta\log(1+u)/2914$. Choose $r$ within $\delta$ of $\alpha(1/2+7y_m/16)$. Increasing $k$ past a fixed onset plus $-\log y_m$ makes $\alpha y_m$ dominate $\delta$.

Two features of (35) are important. First, an upper bound with a small additive error per *ambient* site would not work. In the proof of [T] the weaker comparison at $(r-2\delta,g/2)$ has log norm at most $Cnu^6$. For the stronger test, let $Z$ be a trial value and $A$ the expected size of the union of the two active sets under the law tilted by its integrand. Packing $N$ independent copies into bins gives

$$
 N\log Z+(\delta-2u^3)NA\le Cu^6(2NA/u^3+n).
$$

Indeed a position with tilted activity $p>0$ is grouped in batches of $\max(1,\lfloor u^3/p\rfloor)$ copies. The expected number of colliding active pairs is at most $u^3NA/2$. Independent translations of the two questions reproduce the copy laws; adjusting a reported answer by the opposite translation preserves the two exclusive-or strings for a single occupied copy. Each singly occupied bin gains at least $\delta$ in log weight, and collisions cost at most four bits per pair. This is the origin of the displayed comparison. Sending $N$ to infinity gives $\log Z\le0$, since $u^3=o(\delta)$. A double dummy attains one.

Second, the specified prefix can be protected without deciding an equality of computable reals. At each length through $T$, exclude all **semantically** all-dummy pairs of maps. For every remaining pair seek a strict spectral bound below one, interleaving the finite tests over successively larger $k$. In the zero-perturbation equality cases the common report word is fixed; on its active sites the affine permutation description reduces the bound to the short-history upper. Its priced log is at most $\alpha/2+O(u^2)-r+\delta<0$. All other pairs retain their strict slack by continuity at fixed length. This proves termination using the equality characterization in [T]. Neither the onset for a particular prefix nor an eventual witness length is supplied as advice.

### 8.2. The channel and the exact count

Idle inputs specify two three-bit questions and two carrier bits $c_i$. Active inputs specify the same data, both three-bit answers and **one shared mode**. Let $T_i$ be the local record, dummy on idle and otherwise indexed by $j'=0,\ldots,8M-1$. Before erasure each arm receives its question and

$$
 G_i=c_i\oplus N_i,\qquad
 P(N_i=1\mid T_i)=p_{T_i},\quad p_*=0,\quad p_{T_i}=1/4+j'/(64M)
$$

on the active records. Put $h_T=h_2(p_T)$. Set

$$
 D_0=49152k,\qquad j_0=2D_0+16,\qquad
 L=2^{j_0},\qquad \xi=2^{-L},\qquad
 b=8(1-\xi),\qquad \epsilon_*=\delta^2\xi/32 .
 \tag{36}
$$

A common erasure replaces both native outputs by a single additional symbol on each arm. Its probability is $\xi$ on idle and $q=\widehat h/L$ on active, where

$$
 h=h_{T_1}+h_{T_2}+\log W_m(E)-r,\qquad
 \widehat h\in[1/2,3]\ \text{dyadic},\quad |\widehat h-h|\le\delta/16 .
$$

The bounds on $p_T,W_m,r$ place $h$ strictly inside this interval. The erasure and both native noises are drawn independently given the input. We have $\xi<q\le4/L$ and $(4j_0+100)/L<\delta/16$. The rows are rational; only a finite approximation of $h$ is used. The counts are

$$
 \begin{aligned}
 |\mathcal X|&=4\cdot8^2+4\cdot8^4\cdot7218=118\,259\,968,\\
 |\mathcal Y|=|\mathcal Z|&=8\cdot2+1=17,\\
 |\mathcal X||\mathcal Y||\mathcal Z|&=34\,177\,130\,752<10^{11}<10^{80}.
 \end{aligned} \tag{37}
$$

The erasure symbol does not reveal the activity. The observed outputs contain neither the mode nor the uncorrupted bit alongside the noisy bit.

### 8.3. Charging incorrect guesses by posterior resampling

Condition on a cloud cell and on the entire erasure pattern, retaining $l$ sites. The upstream distribution changes, but the native bit law conditional on a complete local record remains the product of its original rows. This follows from conditional independence given the input, not from pairwise independence of individual bits and a selection event.

On one arm work conditionally on its satellite and question word. Let $R'$ be its retained record including carriers and $G$ its noisy bit word. Draw $\widehat R$ independently from the posterior given $G$ and write $\widehat T$ for the report part. The two records are exchangeable, and

$$
 I(R';G)=I(R';\widehat R)+I(R';G\mid\widehat R).
$$

For the last term average, by exchangeability, the divergences of $P_{G\mid R',\widehat R}$ to the two original rows $P,Q$. For any law $D'$ on their common support their mean is

$$
 D\left(D'\,\middle\Vert\,\frac{\sqrt{PQ}}{\rho}\right)-\log\rho,
 \qquad \rho=\sum_z\sqrt{P(z)Q(z)}.
$$

Zero-overlap pairs have posterior probability zero. The affinity $\rho$ factors for the original product rows. Distinct reports have total variation at least $2^{-25}$ even if the carrier changes: the active grid spacing is $1/(64M)$ and reflection puts it on the other side of $1/2$. Since ${\rm TV}^2\le2(1-\rho)$, a changed site has affinity at most $\chi=1-2^{-51}=1-32g$. We obtain, in each context,

$$
 H(G)\ge\mathbb E\sum h_T+I(R';\widehat T)
             -\log\chi\,\mathbb E d_{\rm site}(T,\widehat T).
 \tag{38}
$$

Realize the two induced posterior report kernels with independent randomness given their actual records and local contexts. This preserves the charges in (38). The true factor at a site is $1$ on idle and $2^{-(r-\delta)}W_m$ on active. Multiplied by $\chi$ for each changed report, it is at most the guessed factor $D_{r-\delta,g}$. For no change this is equality; for one or more changes use

$$
 (1+e_0)(1+g/8)(1-32g)<(1-e_0)(1-g/16)(1-g).
$$

This includes inconsistent guesses of the schedule.

For $A_i=(Q_i,\widehat T_i)$ and $B_i=I(R'_i;\widehat T_i\mid U_i,Q_i)$,

$$
 I(A_1;A_2)\le I(U;V)+\sum_i[H(Q_i\mid U_i)+B_i].
$$

Enlarge the two records by their satellites, expand the resulting mutual information, and condition the subtracted joint entropy further on the actual inputs. The remaining two kernel entropies add by the independent generation just described. Now expand (4) with uniform references on the retained native symbols. The positive bit entropies are bounded by their widths, and (38) provides the negative ones. Adding back $h+\delta$ at retained active sites cancels the row entropies. What remains is bounded by

$$
 5l+\tfrac12\sum_iH(Q_i)-I(A_1;A_2)
       +\mathbb E\log D_{r-\delta,g}^{[l]}
$$

on the guessed records. This is $2l$ plus the left side of (10) with equal weights and $N_i=8^l$. Therefore

$$
 \Phi+\mathbb E\sum_{\text{retained active}}(h+\delta)
       \le 8l+\log\nu_l(D_{r-\delta,g}).
 \tag{39}
$$

### 8.4. Restoring the erasures and the cloud

Let $C$ denote the common erasure word in this paragraph. The private informations attributable to $C$, together with the change in the satellite penalty, equal $I(U,V;C\mid K)$:

$$
 \sum_i I(U_i;C\mid K)-I(U;V\mid K)+I(U;V\mid K,C)=I(U,V;C\mid K).
$$

The cloud contributes $I(K;C)$ plus at most the mean residual cloud information. Use (5) with the same retained reference for all cells at a given $C$. The full objective is at most

$$
 I(K,U,V;C)+\mathbb E_{K,C}\Phi .
$$

The first term is bounded by the expected sum of erasure-row divergences to the idle law, zero on idle and at most $\widehat h+2\xi$ on active. Thus the common observation is counted once, not twice. At protected lengths (35) applies to every retained sublength in (39), with the empty case trivial. Expected retained length is at most $n(1-\xi)$. The net excess per active site is bounded above by

$$
 \delta/16+2\xi+12/L-(1-4/L)\delta<0 .
$$

This is uniform even for arbitrarily rare activity. Consequently $M_n\le nb$. Independent uniform idle questions and carriers lose exactly four bits on each erased arm and attain $nb$.

### 8.5. A computable positive excess

On the witness in (35) reweight uniform question pairs by $\mathcal W/Z$, where $Z=\mathbb E_{\rm unif}\mathcal W$. Take the questions and independent fair carriers for the two satellites. Before erasure their private score is

$$
 H(Q_1,Q_2)+2l-\mathbb E\sum(h_{T_1}+h_{T_2}),\qquad
 H(Q_1,Q_2)+\mathbb E\log\mathcal W=6l+\log Z .
$$

The dependence charge is $I(Q_1;Q_2)$, not zero. Supplying the erased native letters costs at most eight bits per erased site, since their locations are observed. The active erasure-word divergence from the idle law is at least $\mathbb E\sum\widehat h-lh_2(4/L)$ by the cross-entropy identity. With (36) the private score plus that divergence, per use, is at least

$$
 8+l^{-1}\log Z-r-\delta\ge b+2\delta .
$$

Apply (25) with $\tau=\delta\xi/16$. The gain exceeds $\tau\delta/2=\epsilon_*$, irrespective of the length of the witness. Thus (34) holds. A single numerical query with error $\epsilon_*/8$ separates the branches, and equality to $M_1=b$ is equivalent to nonhalting. Proposition 2 gives the matching upper classification. $\square$

The fixed-shape numerical conclusions in Theorems 4 and 5 also exclude a uniform region evaluator to requested accuracy on the respective shape, by the same sum-of-coordinates argument as in Theorem 1. The volumes in (29) and (37) count Cartesian table entries, **not** bits of a rational description.

## 9. Two unresolved questions

**Binary input.** For rational channels with $|\mathcal X|=2$ and arbitrary finite outputs, the sum problem has three mutually exclusive possibilities:

1. Every such channel has $C_\Sigma=M_1$.
2. Some such channel has $C_\Sigma>M_1$, and equality is decidable on the entire binary-input class.
3. Equality is undecidable on that class.

The results here do not determine which holds. In the second alternative both a strict example and a total decision procedure are required. Proposition 2 gives only a procedure that stops on strict improvement. A numerical evaluator alone would not decide a zero gap. Two generators of a permutation action, a binary switch, or a binary component of an output do not make the channel input alphabet binary. Nor would equality of sum rates determine all supporting directions of the capacity region.

**One fixed table.** Does there exist a single finite rational two-receiver channel $W_*$ for which $C_\Sigma(W_*)$ is a noncomputable real? Such a channel would also have a noncomputable region in the representation of Section 1. Our reductions do not supply it. In (33) a sequence of different tables recovers one noncomputable source value. In (34) the machine and prefix enter the probabilities of the table itself. Failure of a uniform evaluation procedure is logically compatible with every individual value having its own approximation program.

## Appendix A. A Boolean repetition test with an arbitrary protected prefix

We prove (16). The difficulty is that an answer at one position can depend on every local question. We first describe what two permutations of the positions would have to accomplish. A character expansion then forces any sufficiently large contribution to predict such a routing **before** seeing the other player's private challenge.

### A.1. The finite-action input and the challenge

The restricted finite-action theorem [F] supplies, effectively from $e$, a finite list of words on $g\ge1$ generators and their inverses and a rational distribution of Boolean tests of the bits

$$
 \mathbf1_{\{w(v)=v\}}
$$

at **one common root** $v$. On halting, one nonempty finite permutation action passes all supported tests at every root. On nonhalting, every nonempty finite action fails with probability at least a supplied rational $\eta>0$ under a uniform root and the test distribution. The restricted construction supplies $\eta=1/2$; the weaker effective bound suffices here. Mere absence of a perfect action would not suffice.

Read paths in traversal order. Put $h=\max(2,g,T+1)$. Use permutations $a,b$ and vertex types in $\mathbb Z/h$: $a$ should advance type by one and $b$ preserve it. At type zero replace generator $j$, numbered from zero, by $a^jba^{-j}$, and inverse letters by inverse paths. Denote the substituted words by $\widehat w$. On halting use $h$ layers over the perfect action, cyclic transport for $a$, and the corresponding generator on each assigned layer for $b$. Choose a power of two

$$
 s\ge\max\left(256,h,\lceil1/\eta\rceil,\,
                   10+\sum_w(1+|w|+|\widehat w|)\right).
$$

On nonhalting more than $n/s^8$ vertices of any $n$-point typed model must fail a type requirement or a true fixation test. Otherwise write $E\le n/s^8$ for the number of bad vertices. Type sizes differ by at most $E$: the total of the positive drops around the cycle is bounded by the number of wrong $a$-steps. The zero layer has at least $n/(2h)$ points. Each generator path leaves it on at most $(2h+1)E$ starting points by pulling failed steps back along permutation prefixes. Complete its restriction to a permutation of that layer and use the inverse of the same completion. At most $[1+s^2(2h+1)]E\le4s^3E<n/(2s^2)$ roots there can fail a supported test. This contradicts the lower bound $\eta$.

In each use the first player alone gets a fresh uniform challenge of $b_z=256ks^{10}$ bits. The player's answer is a registry of triples (type, challenge, color) for each suffix of the paths $\widehat w,a,b$, including the empty path. The empty challenge is the given one. Check the two type steps. At type zero require a proposed fixation vector passing all supported tests. A declared return must have the root challenge; a declared movement must have a color different from the root color. A palette of $2s+1$ colors suffices in an honest model: the inequality graph joining a root to its distinct tested endpoints has degree at most $2s$.

Each use has four ports $+a,-a,+b,-b$. A routing pairs the positive and negative ports of each letter bijectively, hence specifies two permutations. To check an arrow from $i,+c$ to $j,-c$, include $c$ and the following entries in the labels. For each suffix $cv$ compare $R_i(cv)$ with $R_j(v)$; for each suffix $c^{-1}v$ compare $R_i(v)$ with $R_j(c^{-1}v)$. Here $R$ is the registry. Failed local checks get reserved labels that never match at opposite signs. The verifier forms these labels at each separate use; it never sees the routing.

If $B$ routed edges mismatch, at most $2sB$ roots reach a mismatched endpoint by a required prefix. Elsewhere the registry entries are the true endpoint triples by induction. For $n\le T$, $B\le n/s^{10}$ would force $B=0$, impossible since every $a$-cycle would have length divisible by $h>n$. On nonhalting, at least $n/(2s^8)$ unaffected roots would have to report a false bit. A true return cannot be painted as a movement. Hence some moving word must create at least $n/(2s^9)$ challenge collisions. On any specified $l$ moved tails of a permutation the equalities cost at least $b_z l/2$ independent bits: components are paths or cycles of length at least two. For **each fixed routing** the probability that *any* answers achieve $B\le n/s^{10}$ is therefore at most

$$
 s\,2^n 2^{-b_z n/(4s^9)}\le2^{-32ksn}.
 \tag{A1}
$$

There is no sum over routings. On halting the layered model gives a single routing matching every label for every challenge word.

### A.2. A port equation with a different coordinate system at each frequency

Let $p=2^k$, $E=\mathbb F_p^{d/k}$ with binary dimension $d$ chosen below. At a port each player completes a vector
$x=(U,W)=(u_0,u_1,w_0,w_1)\in E^4$.
The first player is given the two entries with subscript zero at positive ports and with subscript one at negative ports. The second gets the opposite slots of its **own** vector $x'$. These given entries, called anchors, are independent uniform across ports and players and independent of the challenges. The other entries are answers.

For each label $\ell$ use two binary squarefree quadratic maps $Q_{\ell,j}:E\to E$, $j=0,1$. Define

$$
 \begin{aligned}
 B_0(x,x')&=U\cdot W'+W\cdot U',\\
 C_\ell(x,x')&=B_0(x,x')+
 \sqrt{\sum_{j=0}^1
  \big[Q_{\ell,j}(u_j)\cdot u'_{1-j}
       +Q_{\ell,j}(u'_j)\cdot u_{1-j}\big]} .
 \end{aligned} \tag{A2}
$$

All operations are over the field, including its unique square root. Accept if $C_\ell=0$ at all four ports. For an honest routing, copy the missing entries from the opposite port of each edge. Each edge now has two independent uniform completed vectors duplicated at its ends. The labels are equal and in honest play independent of these anchors. The equation is uniform unless $U=U'=0$, when it holds surely. Distinct edges use disjoint anchors. At the action size this gives

$$
 v_n\ge[p^{-1}+(1-p^{-1})2^{-4d}]^{2n}>2^{-2kn}.
 \tag{A3}
$$

Let $\chi(z)=(-1)^{\mathrm{Tr}(z)}$ for the absolute trace. For a frequency $\lambda\ne0$ let $H_{\ell,\lambda}$ add $\lambda Q_{\ell,j}(u_j)$ to $w_{1-j}$ on each vector. It fixes $U$ and is invertible. The trace identity $\mathrm{Tr}(\lambda\sqrt z)=\mathrm{Tr}(\lambda^2 z)$ gives

$$
 \chi(\lambda C_\ell(x,x'))=
 \chi\big(\lambda B_0(H_{\ell,\lambda}x,H_{\ell,\lambda}x')\big).
 \tag{A4}
$$

Thus the expansion of the indicator in (A2) is the uniform average of the $p$ characters. A zero frequency deletes the port; two distinct nonzero frequencies compare two different quadratic changes of coordinates.

### A.3. The finite catalogue

Write $\mathcal L$ for the label alphabet. Use parameters

$$
 \begin{gathered}
 H=s+k+\lceil\log|\mathcal L|\rceil+10,\quad K=2^{28}H,\quad D=16K,\\
 t=s^{-24},\quad \tau=t/p^2,\quad \epsilon=\tau^2s^{-20},\quad
 \omega=2^{-20}\epsilon^2,\qquad
 \rho=2^{14}K/d,\quad \alpha=\rho+d^{-1/4}.
 \end{gathered}
$$

Take a fourth power of an even multiple of $k$ large enough that $d\ge2^{16}K$ and $2^{32}\sqrt\alpha\le\omega$. In particular $D/d\le\omega$. For a binary dual vector $v$, let $D_Q(v)$ be the alternating matrix polarizing $v\cdot Q$. We require:

1. For $v\ne0$, its rank is at least $d-d^{3/4}$.
2. For two different types $(\ell,j)$ with maps $Q,Q'$ and any invertible binary $T_0$, at most $2^{d/2}$ vectors $v$ admit any $w$ with
   $\mathrm{rank}(D_Q(v)+T_0^{\mathsf t}D_{Q'}(w)T_0)\le d/10$.

Choose independent fair squarefree quadratic coefficients in every output coordinate and type. Each nonzero contraction is a uniform alternating matrix. A radical of dimension at least $l$ has probability at most $2^{-l(l-3)/2}$: there are at most $2^{l(d-l)+l}$ candidate subspaces and each imposes $ld-l(l+1)/2$ zero entries in adapted coordinates. For the second requirement a failure provides $d/2$ independent $v$'s. Given $Q'$ and the prescribed transformations and witnesses, their contracted matrices remain independent uniform after the shifts. The large radicals cost at least $d^2/16$ bits per matrix, against at most $2d^2$ bits for the transformation and lists. The two failure bounds are

$$
 2^{H+d-d^{3/2}/4},\qquad 2^{2H+2d^2-d^3/32},
$$

each below $1/4$. Finite search constructs the catalogue and the field. Neither search involves an action size.

### A.4. Extracting affine pieces without restricting the strategies

Fix arbitrary word tables. Put $m=4n$. For every frequency pattern and label word, restrict to the corresponding rectangle of question words. In this construction only the first player's word determines the labels. More generally the argument works with at most $2^{Hm}$ pattern-rectangle pairs, provided each actual pair has just one applicable label rectangle per pattern and the labels at the pair do not depend on the pattern. This extension is used in Appendix B.

On a frequency support $S$ put $w_S=2d|S|$, $N=2^{w_S}$. The ambient space on each side has size $N^2$. The image of any question subset in the coordinates (A4) has atoms of mass at most $1/N$, since all anchors on $S$ can be recovered. Masses here are measured under the **original** question law, not normalized within a rectangle.

We need the following extraction fact. If two such subprobabilities have absolute sign correlation at least $2^{-v}$, $v\ge1$ an integer, for a nondegenerate binary pairing, then each has mass at least $2^{-2^{14}v}$ on an affine subspace of size at most $N$. The only additive-combinatorial input is [P]: a nonempty binary set of doubling $K'$ is covered by at most $2(K')^{12}$ cosets of a subspace no larger than the set.

To prove the fact, multiply the masses by $N$. The resulting functions are bounded by one with sums at most $N$. Deleting values below $2^{-2v}/16$ costs at most half the correlation: each deleted part has $\ell_2$ norm at most $2^{-v}\sqrt N/4$ and the sign matrix has norm $N$. Integrate the remaining level sets. Some two sets of size at most $N'=2^{6v}N$ have absolute sign sum at least $2^{-14v}(N')^2$. Summing fourth powers of the unnormalized character sums of a set gives $N^2$ times its additive energy (the number of ordered quadruples with sum zero). By the fourth-moment inequality each set has energy at least $2^{-4z}(N')^3$, $z=14v$.

Here is the energy-to-cover step. Put $b=2^{-4z}/2$. On two copies of one of the sets join pairs whose sum has at least $bN'$ representations. The other sums contribute at most $b(N')^3$ energy, so there are at least $b(N')^2$ edges with at most $N'/b$ distinct sums. Call a pair on the first side bad if it has fewer than $cN'$ common neighbors, $c=b^2/128$. In the neighborhood of a uniform vertex opposite, the expected bad-pair count is at most $c(N')^2$, and the expected squared degree is at least $b^2(N')^2$. Choose a neighborhood of size $D'$ with $(D')^2-64\#\mathrm{bad}\ge b^2(N')^2/2$. Remove vertices having more than $D'/4$ bad partners there. At least $bN'/4$ vertices remain. Any two have at least $(bN'/4)(cN')^2$ four-edge walks between them through a middle vertex good with both. Starting at a fixed endpoint, the four edge sums determine the walk; their sum is the endpoint sum. Counting one endpoint pair per sum bounds the doubling of the retained set by $2^{18}b^{-10}$. The cover in [P] gives a coset meeting it in at least $N'2^{-340-484z}$ points. Slice into at most $2^{6v}$ cosets of size at most $N$ and restore the minimum original mass $2^{-2v}/(16N)$ per point. This proves the extraction fact.

In each partition on each side, successively remove and save preimages of affine spaces of dimension at most $w_S$ and mass at least $2^{-Km}$. There are at most $2^{Km}$ saved cells. Any subset of the remainder against any opposite subset has correlation at most $2^{-256Hm}$ by the extraction fact. Retain a pair of saved cells only if the pairing on their affine direction spaces has rank at most $8Km$. At rank $r$ the normalized operator between the uniform affine spaces has norm $2^{-r/2}$ by character orthogonality; translations only change signs on rows and columns. The atom cap bounds both densities by one there. Thus every discarded cell pair, even restricted further, costs at most $2^{-4Km}$.

Call a question good when any two saved cells containing it, possibly from different partitions, intersect in original mass at least $2^{-Dm}$. The bad mass on either side is at most $2^{(2H+2K-D)m}\le2^{-12Km}$. For good $x,y$ let $\mathcal F(x,y)$ be the retained patterns in their actual rectangles and $Z(x,y)=p^{-m}|\mathcal F(x,y)|$. For any weights of unit second moment the expected weighted payoff is at most

$$
 2^{-10Hm}+\mathbb E\left[f_1(x)f_2(y)\mathbf1_{\{\text{both good}\}}Z(x,y)\right].
 \tag{A5}
$$

Indeed truncate the weights at $2^{32Hm}$, costing at most $2\cdot2^{-32Hm}$ on the original payoff. Integrate their level sets, discarding the two remainders one side at a time. The remainder and high-rank costs are at most $2^{65Hm}\cdot2\cdot2^{-256Hm}$ and $2^{65Hm+2Km-4Km}$ respectively. On retained pairs take absolute values and undo truncation. Uniqueness of the actual label rectangle and total frequency mass one bound the cost of bad questions by $2\cdot2^{-6Km}$. These errors sum to less than the first term of (A5). This is an **averaged** cancellation estimate, not a pointwise upper bound by the number of retained patterns.

### A.5. Rigidity of diagonal families of alternating forms

The following linear-algebra step [D1] explains why the two predictions used later have the **same** matching. Write $a,o$ for the anchored and other $U$-slot on each side. Let $X,Y$ be binary direction spaces on $m$ pairs of $d$-blocks, with anchored projections of codimension at most $\rho dm$. On a set of ports $J$, consider the following alternating form restricted to $X$, with parameter $y\in Y$:

$$
 \sum_{i\in J}\Big(
 D_{F_i}(L_i y_{i,a})[x_{i,a},\widetilde x_{i,a}]
 +D_{G_i}(L_i y_{i,o})[x_{i,o},\widetilde x_{i,o}]\Big).
 \tag{A6}
$$

Here the $L_i$ are invertible maps into dual coordinates, and $F_i,G_i$ are catalogue types. Suppose (A6) has rank at most $\rho dm$ for a fraction at least $2^{-\rho dm}$ of $Y$. Then there is a permutation $\sigma$ of $J$ with $F_i=G_{\sigma(i)}$ except at most $2^{30}\sqrt\alpha\,m$ times. On **each** of the two spaces, with possibly different invertible $d$-bit maps $T_i$, the discrepancy map

$$
 x\longmapsto (x_{\sigma(i),o}+T_i x_{i,a})_{i\in J}
 \tag{A7}
$$

has rank at most $2^{30}\sqrt\alpha\,dm$. A small rank alone would not imply that most rows of a matrix are zero.

**Two block estimates.** For a coordinate set $I$ write $E_I$ for its block space. Suppose a square matrix $A$ on at most $m$ blocks has deficiency at most $r$, and for each $I$ some $K(I)$ satisfies

$$
 \big||K(I)|-|I|\big|\le r/d,\qquad
 \mathrm{rank} A_{K(I),I^c}\le r .
$$

There is a permutation $\sigma$ with $\mathrm{rank} A_{\sigma(I),I^c}\le2^{14}r$ for all $I$. To prove this, repair $A$ to an invertible matrix at rank cost $r$. Its transpose takes $E_{K(I)}$ within $5r$ of $E_I$ in the distance $\dim V+\dim W-2\dim(V\cap W)$. Intersections and sums are nonexpanding in each argument, as seen first on a codimension-one inclusion and then along a shortest chain. In units $r/d$ of symmetric difference, $K$ therefore respects intersections and unions to within 15, complements to within 32, and symmetric differences to within 80.

For two uniform independent input subsets, sum the probabilities that an output bit fails additivity. The sum is at most $80r/d$. A sign function $f$ with failure probability $a$ agrees with a parity character except on mass at most $a$: in normalized binary character coefficients, $1-2a=\sum\widehat f^3\le\max\widehat f$. The vector of parities differs from $K(I)$ by at most $240r/d$ coordinates **uniformly** in $I$, by averaging at a random $L$ and $I\mathbin{\triangle}L$ and using additivity. Its complement and intersection defects are at most $512r/d$ and $735r/d$. A zero parity fails complementation; a parity of size at least two fails intersection with probability at least $1/4$, since the error is a nonzero bilinear form. Thus at most $2^{12}r/d$ output bits are not singletons. Testing the set of unused inputs shows that at most $(2^{12}+241)r/d$ inputs are unused by the singleton outputs. Keep one copy of each used input and complete to a permutation. The resulting row changes give the claimed cut bound for the original matrix.

Second, suppose all disjoint cuts of a square block matrix have rank at most $r$. It differs from a block diagonal matrix by rank at most $4\sqrt{rdm}$ for $r\le dm$. Indeed include blocks independently in $I$ with probability $v$ and put

$$
 Z_I=E_I+AE_I,\qquad R_I=\dim Z_I-d|I|\in[0,r].
$$

For $i\notin I$ let $a_i$ be the dimension added by $AE_i$ modulo $Z_I+E_i$. The increment of $R_I$ on inclusion of $i$ is $a_i-\dim(E_i\cap Z_I)$. Differentiating the finite product average gives

$$
 \mathbb E\sum_{i\notin I}a_i
 \le(1-v)\frac{d}{dv}\mathbb E R_I+r ,
$$

since the intersections sum to at most $r$. For some $v\in[0,\theta]$ the derivative is at most $r/\theta$. Hence some $I$ satisfies
$\dim Z_I+\sum_{i\notin I}a_i\le\theta dm+2r+r/\theta$.
Subtract maps to each block's own coordinate space to put the residual image into $Z_I$ plus the counted extra directions. Take $\theta=\sqrt{r/(dm)}$; the case $r=0$ is immediate. If the original deficiency is at most $r$, repairing the diagonal blocks to invertibles gives total rank cost at most $9\sqrt{rdm}$, also valid trivially when $r>dm$.

**Proof of (A7).** Put $R'=\alpha dm\ge m$. Extend the two anchored projections to full projections by adding at most $\rho dm$ directions on each side. Parametrize the enlarged spaces injectively by
$(u,A(u,h))$ and $(v,B(v,k'))$, where $u,v$ are free anchors and $h,k'$ the remaining parameters. The good parameter density is at least $2^{-2\rho dm}$. On a difference of good parameters the rank is at most $6R'$: extension costs twice the added dimension and the pencil is linear in the parameter.

For such a difference let $J'$ be the block support of $v_J$, and $K'$ that of $B(v,k')_J$. For any $I\subseteq J$ there is a difference with $v$ supported in $I$, $k'=0$, missing at most $3R'/d$ blocks of $I$. Freeze the other parameters at a densest fiber and subtract one good point. Vectors missing at least $l$ blocks number at most $2^m2^{d(|I|-l)}$, proving the assertion by the density bound.

Take $I=J$ and restrict (A6) to the inputs $u_J$. The first diagonal has deficiency at most $4R'$ by the first catalogue property; hence $A_{J,J}$ has deficiency at most $10R'$. For **every** good difference the rank of the second pulled-back diagonal is now at least $d|K'|-21R'$: restricting both arguments to an image of codimension $10R'$ loses at most $20R'$. Comparing ranks gives $d\big||K'|-|J'|\big|\le27R'$. Further,

$$
 \mathrm{rank} A_{K',\,\text{all columns except }u_{J'}}\le17R'.
 \tag{A8}
$$

Keep all rows of the form against these columns. The first diagonal vanishes there. Multiplication by the second diagonal and the transpose of the output projection loses at most $R'+10R'$ ranks, in addition to the $6R'$ allowance. In particular (A8) controls the vertical parameters.

For the chosen differences on all $I$, the first block estimate applies to $A_{J,J}$ with $r=32R'$. It gives aligned cut ranks at most $2^{19}R'$ for a permutation $\sigma$. The extra input columns into $J$ cost at most $47R'$ by (A8) with $I=J$. For the other space, if $v_I=0$ then

$$
 d|K'\cap\sigma(I)|\le (17+10+2^{19})R'\le2^{20}R'.
$$

Indeed the indicated rows of $A$ have almost full rank on $u_I$ by the aligned cut and deficiency bounds, whereas (A8) bounds that restriction by $17R'$. Freeze $v_I$ at a densest fiber and subtract a point. The image on $\sigma(I)$ of this dense subset of the remaining inputs has size at most $2^{m+2^{20}R'}$. The rank of those columns of $B$ is therefore at most $2^{21}R'$, including the extra columns at $I=J$. To bound the square deficiency of $B_{J,J}$, freeze everything but $v_J$ and group good points by their image on $J$. Differences within a group have $K'=\varnothing$, hence support size at most $27R'/d$. Each group contains at most $2^{m+27R'}$ points, giving deficiency at most $30R'$.

Apply the second block estimate after aligning both matrices by this same $\sigma$. Including extra columns, the rank errors are at most $2^{22}\sqrt\alpha\,dm$ on each side. Substitute the first approximation in (A6) on a densest fiber of differences varying $v_J$. Now the discrepancies are block diagonal, so their ranks add to at most $2^{24}\sqrt\alpha\,dm$. At most $2^{28}\sqrt\alpha\,m$ blocks per vector can have rank above $d/10$. If $l$ types mismatch, the second catalogue property and a count of the exceptional subsets give

$$
 2^{-2\rho dm}\le 2^{m-(l-2^{28}\sqrt\alpha\,m)d/2}.
$$

This proves both claimed bounds with coefficient $2^{30}$. $\square$

### A.6. Comparing patterns on different supports

Take two retained patterns $\lambda,\mu$ at a good pair with supports $S,T'$. Set $I=S\cap T'$, $J=\{i\in I:\lambda_i\ne\mu_i\}$, $e'=Dm$ and $r'=8Km$. In particular a transition between zero and nonzero is **not** a change in $J$.

On either side the affine witnesses project to $I$ with dimensions between $w_I-e'$ and $w_I+e'$. In fact the intersection of the cells has mass at least $2^{-e'}$. The pair of charted points determines the anchors on the union, so at least $2^{w_{S\cup T'}-e'}$ compatible pairs occur. On $I$ the two descriptions determine one another. If a projection has dimension $l$, its fibers have size at most $2^{w_S-l}$, or the corresponding bound for $T'$. Multiplying by the other witness size proves the upper bound. Recovering the overlap anchors proves the lower bound.

The pairing in the $\lambda$ coordinates on the two projected direction spaces has rank at most $6e'$. To see the needed localization, let $A,B$ be the original directions on $S$. The annihilator $A^\perp$ contains an $I$-supported subspace of dimension at least $w_I-e'$. Since both directions have dimension at least $w_S-e'$ and the paired rank is at most $r'$, the codimension of $A^\perp\cap B$ in $A^\perp$ is at most $2e'+r'$. Thus $B$ has at least $w_I-3e'-r'$ directions supported on $I$ pairing at rank at most $r'$ with the projection of $A$. Extending to the whole projection costs at most $4e'+r'$, as required. Merely deleting terms from a low-rank sum would not justify this inference.

Let $X,Y$ now be the two projected $U$-direction spaces in the first chart, taking the second player's space first. Their anchored deficiencies are at most $e'$. On that player's side let $V,\widehat V$ be the two spaces of vertical $W$-directions, $\widehat X$ the other $U$-projection. The number of common points, at least $2^{w_I-e'}$, is at most
$2^{\dim(X\cap\widehat X)+\dim(V\cap\widehat V)}$
because the coordinate change translates vertical fibers. Each own pair of dimensions sums to at most $w_I+e'$, so $\widehat V$ adds at most $2e'$ directions to $V$. The localized pairing bound gives a subspace $Y_0\le Y$ of codimension at most $8e'$ annihilating $V+\widehat V$.

On at least a $2^{-2e'}$ fraction of the affine base of $X$ the difference of the two shears, modulo these vertical directions, agrees with an affine map. This follows by projecting the common points, losing at most $2^{\dim V}$ in each fiber, and subtracting affine lifts. Pair this difference minus the affine map with uniform $y_0\in Y_0$. The sign averaged in $y_0$ is an indicator, equal to one on the preceding fraction. At least a $2^{-2e'-1}$ fraction of $Y_0$ therefore gives absolute quadratic bias at least $2^{-2e'-1}$. Squaring the bias and differencing bounds its square by the relative size of the polar radical. On a fraction at least $2^{-11e'}$ of $Y$ the polar rank is thus at most $4e'+2$.

This is (A6). If $j_i$ is the second player's anchored slot at port $i$, the two types are $(\ell_i,j_i)$ and $(\ell_i,1-j_i)$. The maps $L_i$ are multiplication by $\lambda_i(\lambda_i+\mu_i)$ followed by trace duality, invertible on $J$. The slot order follows from the opposite anchors and the cross-slot shift in (A4). Outside $I$ adjoin free anchors and zero other slots. All rank, deficiency and log-density costs are at most $\rho dm$. By Section A.5 a permutation of $J$ matches opposite signs, the same letter and equal labels except at most $\omega m$ times. On each first saved cell the entire discrepancy vector (A7) takes at most $2^{\omega dm}$ values, since the $U$ coordinates are unchanged by the charts.

### A.7. Predicting a routing before the private challenge

Fix a good second question word $y$. Collect the permutations just obtained over **all** good first words and all retained comparisons. For any two members, intersect their first saved cells on the second side. At $l$ common targets with different predecessors, subtracting the discrepancy vectors cancels the other-slot entries. The remaining map on free anchors has rank at least $dl/2$. Indeed the predecessor graph has degree at most two and no loops; a forest retains at least half the edges and each leaf elimination gives $d$ independent equations. The intersection has original mass at least $2^{-Dm}$ and the difference takes at most $2^{2\omega dm}$ values. Thus $dl/2\le2\omega dm+Dm$, or $l\le6\omega m$. Common sources with different successors are equally numerous: the permutations have their entire changed sets as both domains and ranges, and the same coincident arrows are subtracted from the intersection size.

Keep the type-correct positive-to-negative arrows, obtaining partial injections. Whenever one injection has at least $\sqrt\omega\,m$ arrows with both endpoints unused, add all of them. At most $1/\sqrt\omega$ rounds are possible. Each injection then has fewer than $\sqrt\omega\,m$ free arrows and at most $12\sqrt\omega\,m$ conflicts with the chosen batches. Complete within each letter. Deterministic choices give a routing $P_y$ fixed before the first word is drawn. Applying the same argument on the other side when needed gives $P_x$, using the **same** original permutation for each comparison.

In particular, for each good $y$ there is one $P_y$ such that for every good $x$ and every pair of retained patterns, apart from at most $2(\omega+13\sqrt\omega)m\le\epsilon m$ edges $(i,j=P_y(i))$,

$$
 i\in J\ \Longleftrightarrow\ j\in J,\qquad
 i\in J\ \Longrightarrow\ \ell_i=\ell_j .
 \tag{A9}
$$

The exceptional set **may depend on the comparison**. No simultaneous exceptional set and no pointwise identity for the actual payoff are asserted.

### A.8. Counting with comparison-dependent exceptions

Assume $Z(x,y)>0$ and sample a uniform retained pattern. On each routed edge consider the distribution of its two symbols. Two independent draws violate compatibility in (A9) on at most $\epsilon m$ edges in expectation. Call an atom heavy if its probability is at least $\tau$. At most $\epsilon m/\tau^2$ edges can have two incompatible heavy atoms.

On any remaining edge either each coordinate has at most one nonzero option among the heavy atoms, or the nonzero pairs form a partial bijection and the only possible additional pair is $(0,0)$. Indeed, if two atoms exhibit a change of distinct nonzero symbols, they must change on both sides and a one-zero pair cannot be compatible with both. In this second case the labels must agree. Under the uniform product reference the compatible mass is therefore at most $1/p$ on a matched edge and $4/p^2$ on a mismatch. The light mass is at most $p^2\tau=t$. Subadditivity of the pattern entropy, splitting off the light atoms at cost $h_2(t)+2kt$ per edge and using the trivial bound on the exceptional edges, gives

$$
 \begin{aligned}
 \log Z
 &\le -2kn-(k-2)B+
      (m/2)\big[h_2(t)+2kt\big]+2k\epsilon m/\tau^2\\
 &\le -2kn-(k/32)B+\Delta n .
 \end{aligned} \tag{A10}
$$

Here $B$ counts label mismatches under $P_y$, $k\ge3$, and
$h_2(t)\le t(24\log s+2)$; the two errors sum to at most $10kns^{-20}\le\Delta n$. If $B>n/s^{10}$ this gives $Z\le2^{-(2k+3\Delta)n}$. Otherwise (A1) applies at fixed $y$. The unit second moment of the first weight bounds the contribution of this event by $2^{-16ksn}$, and the second weight has mean at most one. By (A5),

$$
 \nu_n\le2^{-(2k+3\Delta)n}+2^{-10Hm}+2^{-16ksn}
       \le2^{-(2k+\Delta)n}.
$$

For the last step the errors together are at most $2^{-8(s+k)n}$, while $1-2^{-2\Delta n}\ge\min(\Delta,1)/2\ge1/(256s^{10})$. This proves the protected upper bound also at length one. Together with (A3) it proves (16).

## Appendix B. A repetition gap proportional to question width

The parameter $s$ in (16) depends on the instance. To obtain (19) one needs a uniform tolerance for wrong edges and a short representation of long labels. We give the signed construction [D3]. Its matrix-valued source is used only in proving a classical combinatorial statement; the players in (6) and both broadcast receivers are ordinary classical systems.

### B.1. A signed four-step test

Use the intermediate signed theorem of [F], before the conversion to finite actions. It gives a finite rational distribution $\mu$ on ordered edges $(x,y)$. An answer at $x$ consists of a readable string $r$ and a vector $h\in\mathbb F_2^{u_x}$. At given readables the acceptance conditions are binary linear equations $\alpha\cdot h+\beta\cdot h'=c$. A loop uses both positions and its constant once. On halting there is a perfect finite-dimensional projective family with signed permutation bit observables in a common basis, diagonal readable observables, and commuting observables at opposite ends of supported edges. On nonhalting every finite-dimensional single projective family has score at most $1/4$, using normalized traces of products of the two outcome projections as joint probabilities. In this last assertion no edge commutation is assumed.

Write $p_x=(\mu_L(x)+\mu_R(x))/2$, omitting zero-mass questions. For each $(x,a)$ with $a\in\mathbb F_2^{u_x}$ use a signed permutation $T_{x,a}$, and store the readables at the vertices. Require the permutation to preserve the readables of $x$ and all its neighbors in either direction. Test the following returns at a root $v$:

$$
 \begin{aligned}
 T_{x,a}^*T_{x,a+d'}T_{x,b}^*T_{x,b+d'}e_v&=e_v,\\
 T_{x,a}^*T_{x,a+\alpha}T_{y,b}^*T_{y,b+\beta}e_v&=(-1)^c e_v .
 \end{aligned} \tag{B1}
$$

The first test ranges over all masks, the second over all binary combinations of the selected equations and all masks. On halting take the products of the corresponding bit observables. On each readable block the rejecting joint projections have trace zero and vanish. This gives the required signs and returns at every vertex.

For the converse allow partial signed injections and complete them within the classes of the readables they must preserve. Let $\bar d$ be the missing fraction averaged over $x\sim p$ and uniform masks. Suppose all fully retained tests hold except at a fraction $\gamma$ of roots. Sample the first test with $x\sim p$ and uniform masks, or the second with edge law $\mu$, uniform row combinations and uniform masks. Each fails with probability at most $\gamma+4\bar d$. Indeed condition first on the needed readable class. The root is uniform there and all intermediate positions under the completed permutations remain uniform there. Inverse missing heads have the same fraction as missing tails, and shifted masks remain marginally uniform. This argument does not condition on a root passing.

Let $\tau$ denote normalized trace. Put

$$
 R_{x,h}=\mathbb E_a(-1)^{a\cdot h}T_{x,a},\qquad
 P_{x,h}=R_{x,h}^*R_{x,h},\qquad
 A_x(d')=\sum_h(-1)^{d'\cdot h}P_{x,h}
        =\mathbb E_a T_{x,a}^*T_{x,a+d'} .
$$

The last identity follows by orthogonality, so $A_x(0)=1$. For the readable projections $D^x_r$ the operators $P^x_{r,h}=D^x_r P_{x,h}$ form a positive measurement. Its purity $\sum_{r,h}\tau((P^x_{r,h})^2)$ equals $\mathbb E_{d'}\tau(A_x(d')^2)$. Expanding the indicator of all equations over uniform row combinations gives the score as the mean signed diagonal term in the second test. The relevant readable projections commute through these terms. Since an incorrect signed return can lose at most two, both the mean purity deficit and the score deficit are bounded by

$$
 e_*=2(\gamma+4\bar d).
 \tag{B2}
$$

Here is the rounding argument, with no factor for the number of outcomes. For one measurement $(P_i)$ in dimension $N$, stack the $\sqrt{P_i}$ to form an isometry $V$ with coordinate projections $\Pi_i$. Put $E=VV^*$ and $B=\sum_i\Pi_i E\Pi_i$. A rank-$N$ top spectral projection $K$ of $B$ respecting its blocks has

$$
 \mathrm{Tr}(KE)=\mathrm{Tr}(KB)\ge
 \mathrm{Tr}(EB)=\mathrm{Tr}(B^2)=\sum_i\mathrm{Tr}(P_i^2).
$$

Aligning the principal directions gives an isometry $W$ onto $K$ with $\|V-W\|_2^2\le2e_x$ for the local purity deficit $e_x$; squared norms are divided by $N$ and $1-t\le1-t^2$ for singular values in $[0,1]$. The projections $Q_i=W^*\Pi_i W$ satisfy

$$
 1-\sum_i\tau(P_iQ_i)=\sum_i\|(1-\Pi_i)VQ_i\|_2^2
 \le\|V-W\|_2^2,\qquad
 \sum_i\|\sqrt{P_i}-Q_i\|_2^2\le4e_x .
$$

For the last inequality use $\sqrt{P_i}\ge P_i$. Compare the arrays of rejecting products $\sqrt{P_i^x}\sqrt{P_j^y}$ and $Q_i^xQ_j^y$ by inserting $Q_i^x\sqrt{P_j^y}$. Extend each error sum to all opposite outcomes and resolve the identity. The square root of the rounded loss is at most
$\sqrt{e_*}+2\sqrt{\mathbb E_{\mu_L} e_x}+2\sqrt{\mathbb E_{\mu_R} e_x}\le5\sqrt{e_*}$.
Consequently $25e_*<3/4$ contradicts nonhalting.

### B.2. Encoding the tests with two permutations

Put $\delta_0=2^{-32}$. Represent the generator probabilities $p_x2^{-u_x}$ by multiplicities on $N_0$ indices, repeated so that $S=33N_0>2T$. Write $g(t)$ for the generator at index $t$. Choose 32 permutations of the indices giving every set of $f\le N_0/2$ indices at least $4f$ outgoing edges in total. A finite search works: the union bound for independent permutations at size $f\ge1$ is at most

$$
 {N_0\choose f}{32f\choose4f}(f/N_0)^{28f}
 \le[3\cdot24^4(f/N_0)^{27}]^f<(1/128)^f .
$$

Each intended cluster has slots $(t,j)$ for $0\le j\le32$. One letter cycles the 33 slots at fixed $t$; the other acts by the chosen permutations at $j>0$ and at $j=0$ goes to the same slot in another cluster according to $g(t)$. The internal directed boundary of any set $A$ of slots is at least $\min(|A|,S-|A|)/297$. For the smaller side with $F$ full and $P$ partial fibers, at least $P+\max(0,4F-32P)$ arrows leave. This is at least both $P$ and $F/8$; multiply $F+P$ by 33. The graph is balanced, giving the complement bound.

Let $\mathcal G$ be the formal generator set and $Q=(1+2|\mathcal G|)^4$. Take the power of 16 called $k$ in Section 5 large enough that $\log S,\log(1+Q)\le k$. The first player gets a private uniform $b_0$-bit string at each use. Its report consists of a slot and a descriptor indexed by formal paths of length at most four, including inverses and the empty path. An entry contains a key of $S$ strings, the readables and a cumulative sign. The root sign must be positive and its key at the reported slot must equal the challenge. Check the required one-step readable invariances and, for every prescribed test, equality of the terminal and initial keys and the required terminal sign.

Internal labels compare destination with current slot and require identical descriptors. External labels include $t$ and the directed sign. More precisely, let $D[g]$ list the entries at $gv$ for suffixes $v$ of length at most three, dividing each sign by the sign at $g$; write $D[\,]$ for the direct restriction. On an external positive port put $(\epsilon_g,D[g],D[\,])$ and on the negative port $(\epsilon_{g^{-1}},D[\,],D[g^{-1}])$. Include letter and internal/external status, and make failed checks unmatchable as before. On halting one cluster per signed basis vector with the actual path data and the vector of its challenges as key matches for every challenge word.

For any fixed routing at a protected length, we claim

$$
 \Pr\{\text{some reports have at most }\delta_0 n
                \text{ mismatched edges}\}\le2^{-512kn}.
 \tag{B3}
$$

Enumerate only the slot assignments and the masks of retained arrows, at most $S^n4^n$ choices. Keep matched internal arrows and take undirected connected components. Each component has one descriptor on all its vertices. Choose a representative per occupied slot in each component. If the number $L'$ of duplicates is at least $\delta_0n$, their challenges cost at least $b_0\delta_0 n$ independent bits.

Otherwise, for component slot sets $A_C$ and $B$ mismatches, the boundary estimate gives
$\sum_C\min(|A_C|,S-|A_C|)\le297B$: each outgoing projected internal arrow forces a distinct missing physical arrow from a representative. Call a component large if it occupies more than $3S/4$ slots. Holes in large components plus occupied slots of the others total at most $891B$. Thus the number $m'$ of large components satisfies $m'S\ge n-L'-891B\ge n/2$. Even one such component is impossible through $T$.

At each $(t,0)$ keep only external arrows between representatives in large components. They give partial injections there. There are at most $L'+892B$ missing tails in total: count holes, mismatches and discarded heads, each head at most once. For each generator choose its index with fewest missing tails, using only slots and masks. By the multiplicities

$$
 \bar d\le893\delta_0 n/(m'N_0)\le2^{16}\delta_0 .
$$

The suffix comparisons give the true keys, readables and signs along wholly retained paths. A false return needs different large components with equal keys. If at least $\delta_0m'$ roots have such a collision, choose one path at each, allowing omission at other roots. The unsigned paths are fixed by the slots and masks. The resulting loopless graph has outdegree at most one, so a forest retains at least half the arrows. At least $S/2$ occupied slots are common to the ends of each forest edge. Removing leaves costs at least $b_0 S/2$ independent challenge bits per edge. The probability of the two exceptional events together is at most

$$
 S^n4^n\left(2^{-b_0\delta_0n}+(1+Q)^n2^{-b_0\delta_0n/8}\right)
       \le2^{-512kn}.
$$

Off these events use (B2) with $\gamma\le\delta_0$. Then $e_*\le2^{20}\delta_0$ and $25e_*<3/4$. This proves (B3) without counting arbitrary signs, key strings or routings chosen after seeing the challenges.

### B.3. Short labels and simultaneous predictions

Use (A2) with $d=2^{2048}k$, $b_0=2^{50}k$. Increase $k$ in the stated progression until the literal labels above and each player's full answer admit fixed-length encodings of at most $2^k$ bits. At fixed machine and slots the list of paths is finite; all these bit lengths grow at most linearly in $k$. The catalogue is not part of an answer. In addition to the ordinary anchors, the second player receives a uniform $b_0$-bit field element in the anchored slot of each port and supplies the missing one. If the two seeds in slot order are $s_0,s_1$, replace a literal label $\ell$ by

$$
 (\text{letter},s_0,s_1,L_\ell(s_0),L_\ell(s_1)),
$$

where the bits encoding $\ell$ are coefficients of $L_\ell$ over the $2^{b_0}$-element field. Two distinct labels agree at a uniform seed with probability at most $2^{k-b_0}\le2^{-b_0/2}$. The honest routing copies the seeds and preserves (A3). These choices give exactly the widths $8d+b_0$ and $8d+4b_0$.

For fixed completed seeds, effective labels and pattern, restrict the first table to literal reports evaluating to those labels and the second to those completed seeds. This is a rectangle. The effective labels already include the seeds, and for each pattern every actual pair is in just one such rectangle. Thus Appendix A applies with $H=16b_0$, since $4b_0+1+k\le H$ bits per port suffice. Use $K,D,\rho,\alpha$ as in Section A.3 and $\omega=2^{-160}$. Here $k$ divides $d$, the fourth root of $d$ is an even integer, $D/d\le\omega$, and
$\alpha\le2^{-1952}+2^{-524}<2^{-384}$.
These are sufficient for the catalogue bounds and $2^{32}\sqrt\alpha\le\omega$.

Set $\xi_0=2^{-60}$. The simultaneous predictions of Section A.7 give, for each retained comparison, outside at most $2(\omega+26\sqrt\omega)m\le\xi_0m$ edges $(i,j=P_y(i))$,

$$
 i\in J\ \Longleftrightarrow\ j\in J,\qquad
 i\in J\ \Longrightarrow\ P_x(i)=P_y(i)
             \text{ and the effective labels agree}.
 \tag{B4}
$$

The permutation in Section A.5 is common to the two applications, and the exceptional edges can depend on the compared patterns.

Fix $y$ first. By (B3), except on first-word mass $2^{-512kn}$, more than $\delta_0 n$ edges of $P_y$ have unequal literal labels. Now fix $x$ instead. On the edges of $P_x$ with unequal literal labels, the probability of at least $\delta_0n/2$ effective matches is at most $2^{2n-b_0\delta_0 n/4}\le2^{-512kn}$. Every such match requires a collision at the **given** seed on its positive port; these seeds are independent, regardless of how the other seeds are supplied. Bound the two exceptional events separately by the unit second moments. Else at least $\delta_0 n/2$ positive edges of $P_y$ either disagree with $P_x$ or have unequal effective labels.

Count patterns first by support, at cost $2^m$. Inside a support every symbol change is between nonzeros. Compare to one representative. On the bad positive edges the symbols are fixed apart from $\xi_0 m$ exceptions. For each fixed positive string compare now to a representative with **that** positive string. All negatives are then fixed apart from $\xi_0m$ exceptions. Paying for the two exception masks gives

$$
 Z\le2^{8n}p^{-2n-\delta_0 n/2+2\xi_0m}.
$$

Since $k(\delta_0/2-8\xi_0)-8\ge 2^{-36}k+1=a+1$, (A5) yields

$$
 \nu_n\le2^{-(2k+a+1)n}+2\cdot2^{-256kn}+2^{-10Hm}
        \le 2^{-(2k+a)n}.
$$

This and (A3) prove (19). The two permutation letters used here describe a routing, not a two-symbol channel input.

## Proof dependencies and verification scope

The information-theoretic input is the achievable bound [C], not a single-letter capacity formula. The machine-to-test results used in Sections A.1 and B.1 are the restricted versions in [F]. The binary covering theorem [P] enters the affine extraction. The fixed-shape proofs take the classical estimates (27) and (35) from [H] and [T], respectively. These estimates include their all-length and effectiveness assertions; they cannot be replaced by finite tests of word functions.

**Formalization scope.** The numerical result of [D1] (Theorem 1) is reported as fully formalized in Lean 4: 46 source files, 0 `sorry` placeholders, and only `[propext, Classical.choice, Quot.sound]` in the axiom list. These are reported build details, not an independent kernel check of this exposition. The report does not extend to Theorems 2 through 5.

**Cross-model certification.** Two independent audits of [H], Part I, certify the numerical and exact reductions at (26) on their stated mathematical inputs. The independent audit of [T], assertions (A) and (B), certifies the one-query reduction at (37) on the restricted source theorem and the stated combinatorial inputs. The reviews check the full cloud bounds, including sparse activity. Finite arithmetic checks address the counts and scalar inequalities; neither those checks nor the reviews constitute a formal verification of the recursive source construction.

## References

Source identifiers for the technical manuscripts are accompanied by 12-digit SHA-256 prefixes to distinguish editions.

**[C]** A. A. Gohari, A. El Gamal, and V. Anantharam, *On Marton's inner bound for the general broadcast channel* (private-message specialization, eqs. (1)–(4)). [arXiv:0904.4541](https://arxiv.org/abs/0904.4541).

**[P]** W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of Marton* (polynomial covering by cosets in binary vector spaces, Theorem 1.2). *Annals of Mathematics* **201** (2025). [doi:10.4007/annals.2025.201.2.5](https://doi.org/10.4007/annals.2025.201.2.5).

**[F]** *From a machine to a rational finite-action test*, revised edition, Sections 1 through 8 (`e6b26d9b15ce`). For the discounted history theorem, *Three receivers: a single capacity, an equality problem, and a positive-slab lower bound*, version 6, Section 2, equation (3), and Appendices A and G (`cc36e7d79f8e`). Only the source theorems are used.

**[D1]** companion manuscript, *A two-player repetition reduction by privately labelled quadratic charts*, Sections 1 through 6 (`8291305b9558`).

**[D2]** companion manuscript, corrected edition, Boolean test and exact broadcast plateaux, Sections 2 through 6 and 8 (`1f5e0720c9f4`). The comparison-dependent quantifiers in (A9) are those of the corrected edition.

**[D3]** companion manuscript, *A constant absolute gap for two classical provers, and a constant relative gap for two receivers*, Sections 2 through 6 (`196d29d5e0a3`). Independent derivation of the projection inequality and strict ratio: companion manuscript, Sections 3 and 4 (`909ad9387868`).

**[H]** companion manuscript, fixed-shape numerical hardness, Part I, Sections I.A through I.H, especially (I.10), (I.11) and (I.21) (`85ebb812cb6d`). Independent reviews of Part I: `3c5d340a73f6`, `78f1c6ff7849`.

**[T]** companion manuscript, one-query protected-prefix construction, Sections 1.1 and 2 through 5 (`34fce0ce69c1`). Independent review of the compact construction: `f8b9126c7ced`.
