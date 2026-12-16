# From a repeated game to broadcast, interference, and relay capacity

**Research manuscript | Conditional reductions, not a certification of the game theorem**

The common quantity is the exponential growth rate of the largest set of question pairs on which two local answer tables win. It has an exact realization as the sum capacity of a deterministic three-user interference channel and an arbitrarily accurate realization, up to a known offset, as the private sum capacity of a two-receiver broadcast channel. A separate saturation argument transfers broadcast hardness to a single-message, two-relay diamond network.

**Update:** [A four-choice construction for two-user interference capacity](../../interference-channel/manuscript/PAPER-INTERFERENCE-CHANNEL.md) gives a separate candidate **numerical** reduction for ordinary deterministic two-user interference directly from finite actions. It does not rely on Sections 8-9 below. Those sections retain the earlier exact-threshold approach for comparison; its rare switch does not give an effective numerical gap. [The single-relay draft](../../relay-channel/manuscript/DRAFT-single-relay-gap.md) adapts the four-choice method to a strictly causal relay using fresh correlated channel noise and a layered code, not the diamond shortcut.

| Model | Consequence if the stated input holds | Required input |
|---|---|---|
| Two-receiver broadcast | No uniform fixed-additive-error sum algorithm | Strict-cut game |
| Three-user deterministic interference | Same, even for zero-error sum | Strict-cut game |
| Two-user, two-state compound interference | Same for support with weights $(1,2)$ | Strict-cut game |
| Two-relay primitive diamond, one message | Same for capacity; saturation undecidable | Broadcast numerical hardness alone |
| Ordinary deterministic two-user interference | Candidate fixed-additive-error hardness, also for zero error | Finite-action gap, separate four-choice draft |
| Ordinary single relay with correlated outputs | Candidate fixed-additive-error hardness, also for zero error | Finite-action gap, separate single-relay draft |

## 1. One input hypothesis and one counting lemma

All alphabets are finite but may vary with the instance. All logarithms are base two. Use vanishing average error, independent uniform messages where there is more than one, no feedback, and no assistance. Randomized codes can be fixed by averaging. All transition probabilities in the reductions are rational.

Let a Boolean game have two independent uniform questions in $\mathcal Q_1,\mathcal Q_2$, answer sets $\mathcal A_1,\mathcal A_2$, and a nonempty relation of winning records
$$
E\subseteq\mathcal Q_1\times\mathcal A_1\times\mathcal Q_2\times\mathcal A_2.
$$
Write $L_n$ for the largest number of question-word pairs won in every coordinate by some two tables $a_i^n=f_i(q_i^n)$. Each table may read the entire local word. Put
$$
\Gamma=\sup_n \frac{\log L_n}{n}
       =\log(|\mathcal Q_1||\mathcal Q_2|)+\log r,
\qquad r=\sup_n v_n^{1/n},
$$
where $v_n$ is the maximum all-win probability. Concatenation gives $L_{n+m}\ge L_nL_m$, so the supremum is the limit. Finite $L_n$ are computable by enumeration.

**Only hardness hypothesis.** In the proposed broadcast reduction strict-cut construction, a machine can be mapped effectively to such a game with $r>1/64$ on halting and $r<1/64$ on nonhalting. If this holds, no algorithm can approximate $\Gamma$ uniformly to requested precision: refine the error interval until it lies on one side of the known threshold $\log(|\mathcal Q_1||\mathcal Q_2|)-6$. This argument does not require a uniform distance from the threshold. None of the reductions below assumes that this hypothesis has passed external review.

**Counting lemma.** In this paragraph all variables are words of length $n$. For *any* distribution on $T=(Q_1,A_1,Q_2,A_2)\in E^n$,
$$
H(T)-H(A_1\mid Q_1)-H(A_2\mid Q_2)\le \log L_n. \tag{1}
$$
Equality holds for the uniform distribution over the records of a maximizing pair of tables on its won set.

**Proof.** Give each legal record weight $w(t)=P(a_1\mid q_1)P(a_2\mid q_2)$, with arbitrary conditional laws off the marginal support. Independently draw the two local tables using these kernels, one answer word per question word. The sum of weights over $E^n$ is their expected winning count, at most $L_n$. Jensen's inequality applied to $\log(w(T)/P(T))$ proves (1). In the equality case each answer is determined by its own question and the record entropy is $\log L_n$. No independence of the two questions in the trial law is assumed. $\square$

## 2. Ordinary deterministic three-user interference: an exact identity

One transmitter has alphabet $E$ and its receiver observes its input $T$ noiselessly. Two further transmitters have independent inputs $U_i$ in cyclic groups of size $m_i\ge|\mathcal A_i|$. Identify answers injectively with group elements. Their respective receivers see
$$
Y_i=(Q_i,U_i+A_i),\qquad i=1,2.
$$
There is one fixed deterministic channel law, three separate encoders, three separate receivers, and no shared messages. Only the first transmitter interferes. The two projections of its input need not be the same.

**Theorem 1.** Its ordinary sum capacity and its zero-error sum capacity are both
$$
C_{\rm IC,3}=\log(m_1m_2)+\Gamma. \tag{2}
$$

**Converse.** Suppress word superscripts. Fano bounds the first message's information by $H(T)$. For each other message $M_i$, independence from the first transmitter and the deterministic encoder give
$$
I(M_i;Y_i)
=H(U_i+A_i\mid Q_i)-H(A_i\mid Q_i)
\le n\log m_i-H(A_i\mid Q_i).
$$
Sum, apply (1), divide by $n$, and let the error vanish.

**Achievability.** Fix maximizing tables. The first transmitter indexes the $L_n$ winning records. Independently the other two send arbitrary group words. Receiver $i$ sees $Q_i$, computes $f_i(Q_i)$ and subtracts it. Every message tuple decodes exactly. Concatenating such blocks gives (2). In particular, the postselection on won records happens *inside one encoder's codebook*, not by coordinating the three messages.

## 3. Two independent transmitters, but two possible fixed states

Use one clean transmitter with alphabet $E$ as above. One other transmitter sends a symbol $U$ in a cyclic group of size $m\ge\max_i|\mathcal A_i|$. Its output in state $i$ is $(Q_i,U+A_i)$. The state stays fixed for the entire transmission; the encoders do not know it, the second decoder does, and the same codes must work in both states.

**Theorem 2.** The support value $\sup(R_0+2R_1)$ equals $2\log m+\Gamma$. Indeed the second message must obey **both** Fano bounds in Section 2. Add them to the clean bound. The same winning-set code achieves equality, with the second receiver subtracting the answer in its actual state.

This is a weighted support result, not an unweighted sum claim. The same proof applies to two independent transmitters with three receivers when the second message must be decoded at both of the last two receivers.

**Why merging the two receivers fails.** For bits $x,y$, require $a_1=y,a_2=x$. Then $L_n=2^n$: for each $x^n$ at most one $y^n$ works, and equality is attained by identity tables. With binary payloads, (2) gives 3 bits/use. A merged receiver seeing both questions and both masked payloads can undo both masks, so a two-user channel with both payloads at the second transmitter achieves 4 bits/use. Pooling destroys the two conditional-entropy charges.

**Why drawing a fresh state each use also fails.** Let $x,y$ be bits and require $a_1=y,a_2=0$. Again $L_n=2^n$, so the compound support with $m=2$ is 3. Instead draw a fresh independent fair state each use and reveal it to the second decoder. Across two uses the clean transmitter sends two free $x$ bits and a single $y$ bit repeated twice, achieving $R_0=3/2$. If state 2 occurs anywhere, the second decoder sees $y$ and can remove every mask. If both states are 1, it sees its two payload bits flipped by the same fair bit. For independent uniform payloads the two-use mutual information is $2-1/4$ bits. Thus $R_1=7/8$ is achievable in closure by coding across pairs under this additive noise with receiver side information. The repeated $y$ bits are independent across pairs under the uniform clean message, and are independent of the second message. The support is at least $3/2+2(7/8)=13/4>3$. A memoryless switch is not a substitute for the fixed unknown state.

## 4. Ordinary two-receiver broadcast: an arbitrarily tight identity

This is the active mask transfer in the broadcast draft, stated without the extra machinery for exact Marton equality. Encode answer $i$ injectively in $d_i=\lceil\log|\mathcal A_i|\rceil$ bits. The sole transmitter chooses $T\in E$ and two payloads $B_i$ of $p_i$ bits. Receiver $i$ sees
$$
O_i=(Q_i,S_i,B_i\mathbin{\oplus} S_i A_i)
$$
where $S_i$ is a fresh independent uniform binary $p_i$ by $d_i$ matrix. Write $\kappa_i=\log(1+(|\mathcal A_i|-1)2^{-p_i})$.

**Theorem 3.** The private sum capacity satisfies
$$
0\le C_{\rm BC}-p_1-p_2-\Gamma\le\kappa_1+\kappa_2. \tag{3}
$$

**Lower bound.** At blocklength $n$ draw a uniform winning record of maximizing tables and independent uniform payloads. Each local pair $(Q_i,B_i)$ is recovered exactly from its output word. Use the pairs as Marton auxiliaries on the $n$-letter channel. The private sum achieved per block is their joint entropy $n(p_1+p_2)+\log L_n$. Marton's binning step matters: the won set need not be a rectangle.

**Upper bound.** Again all variables below are length-$n$ words. Let $M_i$ be the private messages, $D_i=(Q_i,A_i)$, and $Z_i$ the masked payload. We claim
$$
H(Z_i\mid S_i,M_i,Q_i)\ge H(A_i\mid M_i,Q_i)-n\kappa_i.
$$
Conditional on the message and question, sample a random dictionary assigning a payload word to each possible answer word according to its conditional law, independently of the actual answer and seeds. Use its entry for the actual answer. This preserves the marginal trial law. Given the dictionary and actual answer, a rival answer word at distance $l$ collides with probability at most $2^{-p_i l}$ over the fresh seeds. Summing over rivals bounds the expected list size, including the true word, by $(1+(|\mathcal A_i|-1)2^{-p_i})^n$. The conditional entropy of the answer after seeing the masked word, dictionary and seeds is at most the log of this expectation. Removing the dictionary from the conditioning of the masked-word entropy proves the claim.

Consequently
$$
I(M_i;O_i)\le n(p_i+\kappa_i)+H(Q_i)-H(D_i\mid M_i).
$$
Independence of the messages gives $I(D_1;D_2)\le H(D_1\mid M_1)+H(D_2\mid M_2)$ by adjoining $M_i$ to side $i$ and using the chain rule. The residual sum is at most $H(Q_1)+H(Q_2)-I(D_1;D_2)$, exactly the left side of (1). Fano proves (3). Increasing the payload widths makes the two errors effectively arbitrarily small.

## 5. A single message through two relays: a broadcast test

Let $W$ be any finite memoryless broadcast law with marginal channels $W_i$. Use the product $W_1W_2$ as the first hop to two separate relays. This replacement preserves the broadcast region: vanishing joint error is equivalent to the two marginal errors vanishing. Each relay sends an index $J_i=f_i(Y_i^n)$ on its own noiseless link with at most $2^{nc_i}$ possible indices. One destination recovers one source message from both indices; there is no direct link. Denote this primitive diamond capacity by $D_W(c_1,c_2)$. The block model also permits strictly causal implementation by forwarding the previous block while receiving the next one, with vanishing startup/flush overhead.

**Theorem 4 (saturation).** For the closed private-message broadcast region,
$$
D_W(c_1,c_2)=c_1+c_2
\quad\Longleftrightarrow\quad
(c_1,c_2)\in\mathcal C_{\rm BC}(W). \tag{4}
$$

**From broadcast to diamond.** Split a uniform source message into two independent parts. Use the broadcast code, then forward the local decisions. Approach boundary rates from below. The noiseless links bound the sum from above.

**From diamond to broadcast.** Take a reliable sequence approaching $c_1+c_2$. Fano and the two link limits give
$$
H(J_1,J_2)\ge n(c_1+c_2)-o(n),\qquad
H(J_1,J_2\mid X^n)=o(n).
$$
Indeed the information from $X^n$ to the pair is at least that from the source message to the pair. Hence $H(J_i)\ge nc_i-o(n)$ and $I(J_1;J_2)=o(n)$.

Generate **fresh** broadcast outputs $\widetilde Y_i^n$ with the actual channel $W^n$ given $X^n$, independent of the indices conditional on the input. Then
$$
H(J_i\mid \widetilde Y_i^n)=o(n). \tag{5}
$$
To see this, fix the input $x$ and index $j$ on one arm. The relative entropy in bits of the original output law conditioned on $(x,j)$ from the product law given $x$ is $-\log P(j\mid x)$. Couple the two laws coordinate by coordinate: at each step maximally couple the first law's next-symbol conditional distribution with the corresponding product marginal. Pinsker's inequality, the relative-entropy chain rule and Cauchy-Schwarz bound the expected Hamming distance by $\sqrt{n(\ln 2)(-\log P(j\mid x))/2}$. Averaging gives relative distance $t\le\sqrt{(\ln 2)H(J_i\mid X^n)/(2n)}=o(1)$. The second word has the fresh marginal given $(x,j)$, while the first determines $j$. Describing the mismatch positions and their symbols therefore bounds $H(J_i\mid\widetilde Y_i^n)$ by $n[h_2(t)+t\log|\mathcal Y_i|]$, using the actual average mismatch fraction. Only the pair marginal is needed, so this coupling is justified separately on each arm. This proves (5); it does not assert a small probability of guessing the entire old index incorrectly.

Use the joint law of $(J_1,J_2,X^n)$ as Marton auxiliaries and input on the $n$-letter broadcast channel. The fresh outputs ensure the required Markov chain. The individual bounds are $I(J_i;\widetilde Y_i^n)\ge nc_i-o(n)$ and the sum bound is
$$
H(J_1,J_2)-\sum_i H(J_i\mid \widetilde Y_i^n)
\ge n(c_1+c_2)-o(n).
$$
The closed region contains $(c_1,c_2)$. If a link has zero rate just use the nonzero arm. This proves (4).

## 6. Numerical hardness, without an oracle for equality

**Diamond to broadcast algorithm.** Suppose a diamond capacity oracle returns certified approximations to arbitrary precision. Choose a rational grid of mesh $h$ in the nonnegative rate square bounded by $\lceil\log|\mathcal X|\rceil$ per axis. Run the following two searches in parallel:

1. Enumerate increasing lower bounds on broadcast sum capacity. For example, enumerate rational Marton trials on every blocklength and certified lower estimates of their sum rates. Completeness follows from Fano applied with the two independent messages as the auxiliaries of a good code, continuity, and Marton achievability.
2. For every grid point, discard it once an oracle upper estimate on its diamond capacity is strictly below $c_1+c_2$. By (4) precisely the infeasible grid points are eventually discarded. A valid upper bound on broadcast sum is the largest surviving grid sum plus $2h$, by downward closure and rounding down both coordinates.

The grid is finite, so the bounds eventually differ by less than $3h$. No equality test on a supplied real is needed. For rational link budgets, group a common denominator of channel uses to obtain integer link budgets.

**Fixed additive error is enough for the contradiction.** For any of these memoryless models, grouping $b$ uses of the *same* channel into one use multiplies capacity (or the stated support) by $b$; scale the diamond bit budgets by $b$ too. This follows by flattening grouped codes in one direction and padding to multiples of $b$ in the other. The compound state stays fixed throughout. This is not an additivity assumption about different channels. Thus a uniform algorithm with any fixed finite additive error would give arbitrary precision by dividing the grouped result by $b$. The alphabet sizes grow.

Together, (1)-(4) show that the strict-cut game hypothesis rules out uniform fixed-additive-error algorithms for the three-user interference sum, the two-state compound support, the two-receiver broadcast sum and the two-relay diamond capacity. An algorithm deciding diamond saturation would also suffice by the grid argument. The diamond implication can take broadcast noncomputability alone as its premise. An ordinary cognitive interference channel also contains broadcast directly: let the encoder that knows both messages control the entire input and ignore the other input.

**Scope.** These are implications for families of growing finite alphabets. No claim is made about any particular table's value as a real number. Relays are separate nodes. Fusing them into one relay would allow pooling before compression; turning one into a destination removes its rate constraint. Neither operation preserves the converse in (4).

## 7. A counterexample to the single-relay shortcut

The distinction is real even with conditionally independent observations. Take a two-bit input $X=(A,B)$. One observer receives $X$ noiselessly. The other sees $Y=(K,L_K(X))$, where $K$ is independent uniform on three possibilities and the three linear forms are $A,B,A\oplus B$. In the **single-relay** model the noiseless observer can send one bit per use to the other, who is the destination. The direct capacity is one bit, and the relay-assisted capacity is two. Indeed the relay knows the entire input; with uniform input $H(X\mid Y)=1$, so random binning approaches two bits. More explicitly, send a codebook of $2^{n(2-\epsilon)}$ distinct words chosen uniformly without replacement, assign random $n$-bit bins, and forward the bin of the previous block. Each output word is compatible with $2^n$ inputs, so the expected competing count in the true bin is at most $2^{n(2-\epsilon)}(2^n-1)/(2^{2n}-1)\cdot 2^{-n}\le 2^{-n\epsilon}$. Pipeline blocks and take closure.

The corresponding **broadcast** point $(1,1)$ is impossible. For any conditioning variable $V$ upstream of the channel, any two of the three forms determine $X$, so summing the three pairwise entropy bounds gives
$$
I(X;Y\mid V)=\tfrac13\sum_k H(L_k(X)\mid V)\ge\tfrac12 H(X\mid V).
$$
With $M$ the weak message, expand $H(Y^n\mid M)$ by the chain rule and condition additionally on $X^{i-1}$ at time $i$. Memorylessness gives $H(Y^n\mid M)\ge n\log 3+\tfrac12 H(X^n\mid M)$. The strong message is decoded from $X^n$, hence Fano gives $R_{\rm weak}+\tfrac12 R_{\rm strong}\le1$. The destination of the relay code uses its own side information to interpret the bin; a separate broadcast receiver cannot do so. This refutes just the proposed shortcut, not a different reduction to a single relay.

## 8. A rare switch for an ordinary two-user interference channel

This section is a separate candidate theorem. The switch is part of a user's input, **not** a compound state. It needs the following stronger hypotheses, not merely the one-orientation strict cut in Section 1.

Let the game questions be $x,y$ of $u,v$ bits, answers $a,b$, with a legal answer pair for every question pair. Write $m=u+v$. Fix an integer $k$ with $v>2k+1$.

- **NO:** For every length $l$ and every fixed pattern of ordinary and transposed copies, arbitrary two local word tables win at most a fraction $2^{-Kl}$ of the mixed question pairs, with $K=2k+4$. A transposed copy gives the $y$ question to the first player and the $x$ question to the second, with the corresponding answer roles reversed.
- **YES:** At some finite length $n_*$ two fixed local tables win on at least $2^{(v-2k)n_*}$ Bob words for **each** Alice word. No bound on $n_*$ is assumed.

**Construction.** Sender 1 chooses a legal record $(x,a,y,b)$, extra strings $V,W$ of $u,v$ bits, respectively, and a bit $T$. Sender 2 chooses a switch bit $C$, a pad $P$ in a group of size $2^p$ large enough to injectively represent either $(V,a)$ or $(W,b)$, and $c$ bonus bits. Put $c=K$ and $d=c+2k+2$.

1. Receiver 1 observes $(V,W,T\oplus C,Z)$, with $P(Z=1\mid C=1)=1$ and $P(Z=1\mid C=0)=2^{-d}$. Draw this noise freshly each use.
2. Receiver 2 sees $C$. At zero it also sees $(x,P+(V,a))$ and the bonus bits. At one it sees $(y,P+(W,b))$ and a constant instead of the bonus bits. The additions use the fixed injections above.

Let $B=m+1+p+c$. The all-zero switch achieves $B$: use free independent $V,W,T$, set $x=V$, and fix a legal record as a function of $x$ so the second receiver can subtract the mask and recover its pad and bonus. The first receiver simply ignores $Z$.

**Block identity.** For an arbitrary distribution of the first sender's legal records and strings, independent of the second user's switch word $S=C^n$, put
$$
\delta=nm-H(V^n,W^n),\qquad h_s=H(M_s\mid Q_s).
$$
Here $Q_s$ selects $x$ at zero and $y$ at one, and $M_s$ selects $(V,a)$ at zero and $(W,b)$ at one, position by position. The sum of the two input/output mutual informations, less $nB$, is at most
$$
I(S;Z^n)-c\,\mathbb E|S|-\delta-\mathbb E h_S. \tag{6}
$$
Indeed receiver 1 contributes at most $H(V^n,W^n)+n-H(S\mid Z^n)$; receiver 2 contributes at most $H(S)+np+c(n-\mathbb E|S|)-\mathbb E h_S$. Equality is attained for fixed record, string and switch laws by taking $T^n$, pads and bonuses independent and uniform. Fano upper-bounds achievable sum rates using these block informations. Conversely independent codebooks on repeated superletters achieve both informations divided by $n$, treating the other user's random codeword as noise. In the random-coding average the competing user's transmitted superletters are iid; a union bound fixes a common good pair of codebooks.

**NO converse.** For any two switch patterns $s,t$,
$$
\delta+h_s+h_t\ \ge\ K\,|s\mathbin{\triangle}t|. \tag{7}
$$
To prove it let $D$ be the differing positions and $F$ the others. On $F$ write $Q_F$ for the common selected questions, $V_F^*$ for the common selected extra strings and $L_F$ for their total bit width. The unselected strings on $F$ cost at most $m|F|-L_F$ bits. Let $E_D$ be the full game record on $D$. By conditioning on $Q_F$,
$$
H(V^n,W^n)
\le m|F|-L_F+H(Q_F)+H(E_D\mid Q_F)
 +H(V_F^*,V_D,W_D\mid Q_F,E_D).
$$
Use $H(Q_F)\le L_F$. Apply (1) conditionally on $Q_F$ to the mixed game on $D$, taking the $s$-selected answers on one side and $t$-selected on the other. The resulting bound on $H(E_D\mid Q_F)$ is $(m-K)|D|$ plus the two selected answer entropies on $D$ given their selected questions and $Q_F$. The last entropy in the display is bounded by the sum of the two selected string entropies given those respective questions and answers. This follows by subadditivity and dropping conditioning; counting the common strings twice only enlarges the bound. Together these four entropy terms are at most $h_s+h_t$, proving (7).

Take independent draws $S,S'$ with the switch-word law and put $p_i=P(S_i=1)$. Then $\delta+\mathbb E h_S\ge K\sum_i p_i(1-p_i)$. By memorylessness,
$$
I(S;Z^n)\le\sum_i\min\{d p_i,h_2(p_i)\}.
$$
The first bound uses divergence to the zero-input row, the second the input entropy. For $p_i\le 1/K$, $K(1-p_i)\ge K-1>d-c$; otherwise $cp_i\ge 1$. Thus (6) is nonpositive for every blocklength. The NO sum capacity equals $B$.

**YES construction.** Repeat the witness to make $n$ an arbitrarily large multiple of $n_*$. Partition all $y$ words into $2^{n(v-2k-1)}$ bins so every $x$ word has a winning neighbor in each bin. Assign each word an independent uniform bin: the probability of any missed pair of an $x$ word and a bin is bounded by $2^{n(u+v-2k-1)}\exp(-2^n)<1$ for large $n$.

Draw $V^n,W^n$ independently uniform. Set $x^n=V^n$ and choose a winning $y^n$ in the bin specified by the first $n(v-2k-1)$ bits of $W^n$. Use the two witness tables for the answers. Then $\delta=h_{0^n}=0$, and $h_{1^n}\le n(2k+1)$ since $y^n$ identifies its bin and its local answer. Independently choose $S=1^n$ with probability $\theta$, $0^n$ otherwise. At fixed $n$,
$$
\lim_{\theta\downarrow0} I(S;Z^n)/\theta
=D(P_{Z^n\mid 1^n}\Vert P_{Z^n\mid 0^n})=nd.
$$
This follows by subtracting the output mixture's divergence to the all-zero row, which is $O_n(\theta^2)$ since the reference has full support. Hence (6), attained with the uniform extra bits, is strictly positive for sufficiently small $\theta$. This proves **$C_{\rm IC,2}=B$ versus $C_{\rm IC,2}>B$**, not a fixed additive approximation gap. In particular, under the stated game reduction, equality to the printed integer is undecidable. Strict excess is semidecidable by enumerating rational product input laws on all blocks and certified lower estimates of the two mutual informations.

**Quantitative obstruction.** For switches constant across an entire $n$-word the excess per use is bounded above by
$$
\frac1n\max_{0\le\theta\le1}\{h_2(\theta)-cn\theta\}
=\frac1n\log(1+2^{-cn}).
$$
Thus the supremum restricted to this synchronized family is computable to requested precision by effective truncation and finite optimization, even though the proposed decision test for strict improvement uses precisely this family. This is not an upper bound on the gain from arbitrary switch patterns. A numerical hardness argument would need a different lower bound.

## 9. Candidate mixed-orientation extension of the game proof

This section specifies exactly what has to be imported and checked beyond the numerical broadcast claim. It uses the finite-action promise and the structural proof of broadcast reduction, Sections 2-6 (including R1's two auxiliary lemmas), not a general multiplicativity conjecture for games. The new issue is that routing can now cross between ordinary and transposed coordinates.

**Parameters and modification.** Use the Boolean test with horizon at least one. Let $s$ be the Section 2 source size parameter large enough also to include the four single-letter paths $a,a^{-1},b,b^{-1}$ in the suffix lists. Use $s'=2s$ in the challenge width $b_z=256k(s')^{10}$ and all structural padding (R2 (7)), with $k=512(s')^{10}$. Keep the original source estimate with $s$, since increasing the challenge width only helps. Each ordinary positive port label now contains its own root challenge in the column for the inverse path with empty suffix, and each negative label in the forward column with empty suffix. Require the root challenge to be the actual supplied one. On a failed local check, include the true root challenge in the special sign- and generator-specific failure label too. Enlarge the label catalogue before choosing the structural dimension. Thus equality between labels of the **same original sign** forces equality of the two root challenges, even in failure cases. The supplied anchors give power-of-two question sizes with $v=8d_{\rm field}>2k+1$, where $d_{\rm field}$ is the binary vector dimension in R2.

**YES.** In the honest duplication strategy, fix every Alice question, including all challenges. Each of the $2n$ paired edges uses an independent uniform completed Bob vector $(U',W')$. In R2 (3), if Alice's $U\ne0$, the term $U\cdot W'$ makes the test uniform given $U'$. If $U=0$, the quadratic terms vanish and $W\cdot U'$ is uniform or identically zero. The two endpoints have identical tests. Each paired edge therefore passes with conditional probability at least $2^{-k}$. This gives the uniform-in-Alice hypothesis, not merely a large average.

**NO: structural step.** Fix an arbitrary transpose pattern on $n$ coordinates. Name the players so at least $n/2$ coordinates have their challenge on the first side. Call these the majority coordinates. Use the physical positive sign for a port when the first player has slot 0 and the second has slot 1. Thus both signs reverse on a transposed coordinate, still leaving exactly one positive and negative per generator per vertex. The port equation is symmetric in the two completed vectors; the quadratic catalogue uses the label and the slot, not the player name.

For clarity the structural import needed here is the following. For fixed arbitrary word tables, write $M=4n$, $H=s'+k+\lceil\log|\mathcal L|\rceil+10$, and $\Delta=k/(128(s')^{10})=4$. R2 (9)-(13), at unit weights, give a routing from physical positive to physical negative ports, respecting generators, determined by the **second player's question alone**. If $B'$ counts its unequal labels, the all-win probability is at most
$$
2^{-10HM}+2^{-2kn-3\Delta n}+\Pr\{ B'\le n/(s')^{10}\}. \tag{8}
$$
Here is why the two-sided source of labels should not change that import. For each fixed full label word and frequency pattern the label class is now a rectangle: its first-side condition fixes the labels on the majority coordinates, and its second-side condition fixes the rest. There are still at most $2^{HM}$ partitions. The projected atom cap on each shore is unconditional and follows from recoverability of its independent anchors; restricting either shore cannot increase it. Save cells on both restricted sets, and take the good-point intersection bound over all partitions on each shore. The overlap calculation, polar rank argument, and type matching use only opposite anchored slots and the *same actual labels* for both patterns. In the prediction step, at a fixed good second question collect all first-side possibilities before choosing the routing. The discrepancy-vector subtraction uses the unchanged second-side anchor and the unconditional intersection mass, not independence of labels from this question. The per-comparison exceptional edges in (12) may vary. The heavy-pair entropy count (13) is unchanged: it uses the fixed physical matching and charges every unequal label. These are the places where a one-sided label assumption could otherwise enter. Complete the routing arbitrarily on bad second questions; (8) already pays for discarded mass.

**NO: cross links.** Fix the second question, hence the physical routing and every minority challenge. A link crossing the two orientations joins ports of the same original sign. A matching cross link therefore forces its majority vertex's independent root challenge to equal a prescribed value. If at least $n/(s')^{10}$ cross links match, at least $n/(4(s')^{10})$ distinct majority challenges are prescribed. A union bound over subsets of the $2n$ routed links costs at most
$$
2^{2n-b_z n/(4(s')^{10})}=2^{-(64k-2)n}.
$$
Otherwise, on the event in (8) fewer than or equal to $2n/(s')^{10}$ links cross in total. Delete them, restrict to the majority vertices, and complete each generator's partial bijection deterministically using only the fixed routing. There are at most $3n/(s')^{10}\le n_{\rm maj}/s^{10}$ unequal labels after completion. By R2 Section 2's fixed-routing challenge estimate, even existence of such answers has probability at most $2^{-32ks n_{\rm maj}}\le2^{-16ksn}$. This bound allows the majority answers to depend on all the first player's other data. No union bound over routings is taken.

Substituting in (8) gives at most $2^{-(2k+4)n}$ for every $n\ge1$. This would establish the mixed hypothesis of Section 8. The principal point for independent review is (8) with two-sided label rectangles; the original one-orientation game theorem by itself does not assert it.

For a prescribed finite horizon $T$, the same estimate holds on both branches through $T$: the completed majority routing with so few mismatches is then impossible by the type cycle of length greater than $T$ in R2 Section 2. Thus all independent-input block sum optimizations through $T$ would equal the explicit baseline on both branches. This is **not** an assertion about the one-letter Han-Kobayashi region.

### Background for the standard ingredients

- [Gohari, El Gamal and Anantharam, *On Marton's Inner Bound for the General Broadcast Channel*](https://arxiv.org/abs/1006.5166): the private-message, constant-cloud bounds used on superletters.
- [Liu and Ozgur, *Capacity Upper Bounds for the Relay Channel via Reverse Hypercontractivity*](https://arxiv.org/abs/1811.11303): related conditional-entropy bounds for fresh observations. Section 5 above gives the elementary finite-alphabet coupling directly.
- [Gunduz, Liu and Liu, *An Improved Upper Bound on the Capacity of the Primitive Diamond Relay Channel*](https://arxiv.org/abs/2610.12034): definition of the diamond model. The reductions here are not attributed to that paper.
- [El Gamal, Gohari and Nair, *A Strengthened Cutset Upper Bound on the Capacity of the Relay Channel and Applications*](https://arxiv.org/abs/2101.11139): for product-form primitive relay channels, saturation of the direct-capacity-plus-link bound is characterized by partial decode-forward, not by broadcast feasibility.
