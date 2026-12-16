# A proposed capacity gap for a single strictly causal relay

**Research draft, 14 December 2026.** This is a proposed reduction, not an independently checked theorem. It takes the finite-action gap statement in Section 1 as input. It does not assume either the broadcast or the interference capacity claim. It uses the four-choice idea from the interference draft, with a different information bound and a clock to enforce strict causality.

**Claim.** Under the stated input theorem there is no uniform algorithm approximating capacity to within any fixed finite additive error for all finite rational discrete memoryless relay channels. The construction has one source, one strictly causal relay, one destination, one message and no feedback to the source. It also separates zero-error capacity in the supremum-over-blocks sense. Alphabet sizes are finite and grow.

**Model boundary.** The relay gets fresh random bits independent of the message. The destination's observation depends on those same bits, the source input and the relay input. This is one joint memoryless transition law. It does not have conditionally independent outputs or an orthogonal relay-to-destination bit pipe. No extra helper, side channel, pre-shared randomness or pre-shared message is present.

**Short version.** Each payload is masked by certain parts of a fresh random table. The relay gets that table but does not know which parts were used. In a good finite model it can forward whole tables in the right order, so that later channel outputs expose exactly the earlier masks. In the other direction the proof must rule out *every* relay mapping, including ones that never forward a single table intact. It compares the entropies of the outputs for two possible source messages under the same random tape. Sections 6-8 use three different ways of pairing hypothetical messages to recover a single matching that would violate the NO promise.

## 1. Starting point and the desired separation

Use the following finite-action gap theorem (FA). Given a machine, effectively produce finitely many words in permutation generators and their inverses, a Boolean predicate on the indicators that those words fix a common vertex, and a rational $0<\eta\le1$, with:

- **YES (halting):** some finite nonempty permutation model passes at every vertex;
- **NO (nonhalting):** every finite nonempty permutation model fails at at least an $\eta$ fraction of vertices.

This is the interface suggested by [Bowen, Chapman, Lubotzky and Vidick, Part I, Sections 1.1, 1.3 and 7, especially Theorem 7.3 and the proof of Corollary 7.5](https://arxiv.org/html/2408.00110v1#S7) and [Bowen, Chapman and Vidick, Part II, Theorem 1.1](https://arxiv.org/html/2501.00173v1#S1.Thmtheorem1). A finitely described subgroup strategy samples a uniform vertex and tests membership in its stabilizer, exactly the word-fixation bits. Unroll the finite questions and conjoin their supported tests. Perfect success is preserved; the fraction failing the conjunction is at least the average test loss. Section 7 of Part I gives the gap dependence. We do not re-prove those results here. Merely assuming undecidability of exact finite satisfiability would **not** suffice.

Write words in traversal order. Add a generator $c$ and replace each original positive letter $a$ by $a c^{-1}$, each inverse by $c a^{-1}$. Call the resulting word list $\mathcal W$ and the new generator count $g$. The NO promise is unchanged: in any new model use the composite $c^{-1}\circ a$ as the original permutation. In YES choose any number $q\ge2$ of layers of the original model; every generator advances one layer modulo $q$, with $c$ leaving the original vertex unchanged and each $a$ applying its original permutation. Every substituted letter returns to its starting layer and acts correctly there. **All positive edges go forward by one layer except for the wrap from the last layer to the first.**

All entropies and rates below are in bits. We construct a channel, an integer $B$ and an explicit rational $\epsilon>0$ such that

$$
\begin{array}{ll}
\text{YES:}& C_0=C=B,\\
\text{NO:}& C_0\le C\le B-\epsilon .
\end{array} \tag{1}
$$

Here $C$ denotes vanishing-average-error capacity and $C_0$ the supremum of rates of finite zero-error codes. The gap is independent of the unknown model size.

## 2. A local registry and a fixed-matching obstruction

Set
$$
s=1+|\mathcal W|+\sum_{w\in\mathcal W}|w|,\qquad
\alpha=\frac{\eta}{32gs},\qquad
\epsilon=\left(\frac{\eta}{16s}\right)^2 .
$$
Choose a positive integer $b$ with $s2^{-b}\le\eta/8$. A channel use represents a vertex. It has one positive and one negative port for each generator. A bijection from the positive ports to the negative ones respecting generators describes $g$ permutations: a positive tail is sent to its negative head.

The source supplies a $b$-bit challenge $z$, a registry $\mathcal R$ of pairs (challenge, paint) indexed by every suffix of every tested word, including the empty word, and a proposed fixation bit for each word. There are $2|\mathcal W|+1$ paints. Check locally that the empty challenge equals $z$, the bits pass the predicate, claimed fixed words have the root challenge at the endpoint, and claimed moving words have paint different from the root's at the endpoint.

On success the labels include the generator name and the following lists, ordered identically on both ends of a prospective edge:

| Suffix | Positive port of $a$ at $i$ | Negative port of $a$ at $j$ |
|---|---|---|
| $av$ | $\mathcal R_i(av)$ | $\mathcal R_j(v)$ |
| $a^{-1}v$ | $\mathcal R_i(v)$ | $\mathcal R_j(a^{-1}v)$ |

On failure use special labels distinguishing generator and sign, never equal to a normal label or to one on the opposite sign. Number the possible labels $1,\ldots,L$, padding to $L\ge2$. These are all local computations. This registry adapts the finite-action test in broadcast reduction, Section 2.

**YES.** In the layered model, color the undirected graph joining each vertex to every distinct tested endpoint. Its degree is at most $2|\mathcal W|$ since words act by permutations. Greedy coloring suffices. Fill the registry by following actual paths. For *every* vector of challenges, matched labels agree, including across the cyclic wrap.

**NO.** Consider $n$ vertices and any fixed bijection of their $gn$ positive and $gn$ negative ports. It may depend on the code but not on the realized message. With challenge word $Z$, assume $H(Z)\ge nb-n\epsilon$. Even if registries are arbitrary functions of the entire message, the expected number $D_{\rm bad}$ of mismatched links obeys
$$
\mathbb E D_{\rm bad}\ \ge\ \frac{\eta n}{2s}=16\alpha gn . \tag{2}
$$

Indeed, retain all same-generator links and complete the rest within each generator before observing the message. This cannot increase mismatches. At most $sD_{\rm bad}$ roots fail their local checks or traverse a mismatched edge along one of the words: a failed vertex has a mismatched outgoing port and the prefix at each specified step acts by a permutation. Otherwise the label comparisons propagate each claimed endpoint pair to the actual endpoint's empty entry. A truly fixed word cannot be reported as moving. A moving word reported as fixed forces equal challenges at different vertices. Since the true model fails at least $\eta n$ roots, these roots are covered by the $sD_{\rm bad}$ exceptions and the moved-endpoint challenge collisions.

We use this elementary coupling bound: if a length-$l$ word on $k$ symbols has entropy at least $l\log k-a$, it can be coupled to a uniform product word with expected Hamming distance at most $\sqrt{la}$. Sequentially maximally couple each next symbol, given the original past, with a uniform symbol having uniform conditional law given both pasts. Pinsker in bits, the relative-entropy chain rule and Cauchy-Schwarz bound the sum of mismatch probabilities by $\sqrt{l(\ln2)a/2}$. For a fixed word permutation the expected moved collisions under uniform challenges are at most $n2^{-b}$; changing one challenge changes at most two comparisons. Thus total expected moved collisions are at most $sn(2^{-b}+2\sqrt\epsilon)\le\eta n/4$, proving (2).

**Replication.** Give each port $P$ copies, always bearing its one label, and put $N=gnP$. Inequality (2) becomes $\mathbb E D_{\rm bad}\ge16\alpha N$ for any fixed bijection of the copies, even if it mixes copy numbers. Collapsing the copies gives a $P$-regular bipartite multigraph. It decomposes into $P$ perfect matchings by repeatedly applying Hall's theorem (count incident edges to verify Hall). Use a fixed decomposition and sum (2).

## 3. Four ways to read a table

Use the following explicit constants:
$$
\begin{aligned}
l&=\lceil\log L\rceil,\quad w=4L,\quad
\tau=\alpha/(64w),\quad \rho=2^{-68}\tau^2,\\
m&=\left\lceil (w+2)/\rho\right\rceil,\qquad
J=\left\lceil 8(4+l)/\alpha\right\rceil,\\
\zeta&=\alpha/[8(m+w)],\qquad
P=\left\lceil(1+2l)/\zeta^2\right\rceil,\\
F&=J(4m+2w),\qquad h=J(m+w).
\end{aligned} \tag{3}
$$

There are three perfect matchings of four symbols: $01\mid23$, $02\mid13$, $03\mid12$. A label $\ell$ assigns them weights $(0,\ell,w-\ell)$. A table is $F$ bits. Its first four chunks, each $Jm$ bits, have **fixed positions independent of the label**, one per symbol. Partition the remaining bits, in a fixed order, into two chunks for each matching, one per pair, each of length $J$ times its weight.

Probe $P_\ell(x,a)$ reads the private chunk of symbol $a$ and the three pair chunks containing $a$, a total of $h$ bits. For two probes with the **same label**, the number of distinct bit positions in their union is $h+Jd_\ell(a,a')$, with
$$
d_\ell(a,a')=m\,1_{\{a\ne a'\}}+t_\ell(a,a').
$$
Here $t_\ell=0$ on the diagonal and its three off-diagonal matching values are $(w,w-\ell,\ell)$. Their sum is always $2w$, and their unordered triple identifies the label. Every symbol permutation permutes the three matchings. Consequently for any labels $\ell,\ell'$ and symbol permutation $\sigma$, one matching has
$$
t_\ell(a,a')-t_{\ell'}(\sigma(a),\sigma(a'))\ \ge\ 1_{\{\ell\ne\ell'\}} \tag{4}
$$
for both its pairs. This follows by taking the largest coordinate of a zero-sum integer difference, nonzero if the labels differ.

For **different labels** the shared chunks need not align, but the private chunks do. The union size is always between $h+Jm\,1_{\{a\ne a'\}}$ and $h+Jm\,1_{\{a\ne a'\}}+Jw$. This coarser bound is important when comparing different source messages.

## 4. One use of the relay channel

The input of the source consists of $z$, the registry and claimed bits, two lists $S,R$ each of $gP$ four-symbol choices, and a free $gPh$-bit payload $U$. The relay input $\widehat X$ is a list of $gP$ tables, each $F$ bits. Independently at every use the channel draws a list $X$ of $gP$ fresh independent uniform $F$-bit tables. The relay output is exactly $X$.

Using the positive labels and choices $S$, probe the fresh tables $X$ and concatenate the results into $A$. Using the negative labels and choices $R$, probe the relay input tables $\widehat X$ into $D$. The destination sees
$$
Y=(z,S,D,U\oplus A). \tag{5}
$$
It does not receive $R$, the labels, or the registry. Both $S$ and $R$ are controlled by the **same source**. Given the two inputs, every possible $X$ gets probability $2^{-gPF}$ with the corresponding destination output (5), and every other output pair gets zero. This explicitly specifies a finite dyadic memoryless table. There is no action by the relay on the current noise: at time $i$ its input must be a function of $X^{i-1}$ only.

Set $B=b+gP(2+h)$. The channel randomness is correlated between the relay and destination even given both inputs. The relay's input interacts with the source's choice of probe; this is not a primitive relay with an independent bit pipe.

### YES code: strict causality costs one layer

Order the vertices of the $q$-layer model by layers, and keep the copy number on each matched edge. The source uses $Z,S$ freely, chooses truthful registries for the entire cyclic model, and copies the positive choices to the matched negative ports to form $R$. This only requires knowledge of its own message. The relay, without knowing any choices, forwards each whole table from layer $a$ to its matched position in layer $a+1$ for $0\le a<q-1$. Its first-layer input is arbitrary. Every forwarded table was observed strictly earlier.

The destination already has $Z,S$. On each nonwrap edge, the later $D$ chunk equals the earlier $A$ chunk because the table, label, and choice all agree. The destination knows the matching from the code design, so it removes the earlier pad. Use free payloads on all but the last layer, where they are fixed. The zero-error rate is $B-gPh/q$ for every $q\ge2$. The channel table is independent of $q$ and of the model size. Letting $q$ grow gives $C_0\ge B$; no finite block is claimed to attain $B$.

## 5. Converse: paying for hidden controls

Fix a deterministic length-$n$ code and a uniform message $M$. Random seeds can be fixed by averaging. Use capitals for whole words. The $N=gnP$ fresh tables are independent of $M$. The entire relay input is a fixed function of those tables, independent of $M$. In fact the upper bound allows this function to see the entire random tape noncausally. It cannot see the source input.

For each fixed message $u$, write $A_u,D_u$ for the two readings as functions of this random tape. For every $u$, $A_u$ consists of $Nh$ independent uniform bits. Thus
$$
H(Y^n\mid M)=Nh+H(D\mid A,M).
$$
On the other hand $H(Y^n)\le H(Z,S)+H(D\mid Z,S)+Nh$. Subtracting,
$$
nB-I(M;Y^n)\ge
\underbrace{nb+2N-H(Z,S)}_{\text{public deficit}}
+\underbrace{Nh-H(D\mid Z,S)}_{\text{relay-read deficit}}
+\underbrace{H(D\mid A,M)}_{\text{extra noise}}. \tag{6}
$$
Every term is nonnegative. This proves the upper bound $B$. Suppose in NO that some code has $I(M;Y^n)\ge n(B-\epsilon)$. All three deficits are at most $n\epsilon$. In particular $H(Z)\ge nb-n\epsilon$.

The second read could convey information about the hidden source controls. We must charge it. Let $\Lambda$ be the complete positive and negative label lists **before replication**. Conditional on $R$ and the negative labels, the law of $D$ does not depend on $M$: the relay tape and relay function are independent of the message. Therefore
$$
\begin{aligned}
H(D\mid M)&\ge H(D\mid Z,S)-2N-gnl,\\
\beta:=\mathbb E_u H(A_u\mid D_u)
&=Nh+H(D\mid A,M)-H(D\mid M)\\
&\le 2n\epsilon+2N+gnl\le(4+l)N .
\end{aligned} \tag{7}
$$
We do not assume that $D$ communicates only noise, or that $R$ is determined by $S$.

## 6. Two-message entropy comparisons

Compare any two fixed messages $u,u'$ using the **same** fresh random tape in the analysis. Thus the relay input tables are identical for both, even if the relay uses an arbitrary nonlinear strategy. Write $s,r$ and $s',r'$ for their choices and $b_u=H(A_u\mid D_u)$. We have
$$
H(A_u,A_{u'})\le H(D_u,D_{u'})+b_u+b_{u'}.
$$
The left side equals the number of distinct positive bits read from the uniform tables. The first term on the right is at most the number of distinct negative bit positions read from the relay's tables, regardless of their dependence. Applying Section 3 and canceling $Nh$ gives
$$
m\,d_H(s,s')\le m\,d_H(r,r')+wN+(b_u+b_{u'})/J. \tag{8}
$$
If the two messages have identical label vector $\lambda=(\ell_i,\ell'_j)$, with labels repeated over the copies, the finer inequality is
$$
\sum_i d_{\ell_i}(s_i,s'_i)
\le\sum_j d_{\ell'_j}(r_j,r'_j)+(b_u+b_{u'})/J. \tag{9}
$$
Both are deterministic inequalities on pairs of messages. No decoder sees two transcripts.

**Decoupling the public choices from the labels.** The source can choose its labels as a function of $S$. However, $H(\Lambda)\le2gnl$ and $H(S)\ge2N-n\epsilon$ by (6). Conditional on each label vector, couple $S$ to a uniform four-symbol product word $V$ using Section 2, then draw the rest of the message by its conditional law. This fixes a joint law of $(M,V)$ with $V$ independent of $\Lambda$ and
$$
\mathbb E d_H(S,V)
\le\sqrt{N(2N-H(S\mid\Lambda))}
\le N\sqrt{(\epsilon/g+2l)/P}\le\zeta N. \tag{10}
$$
Here Jensen averages the conditional coupling bounds. This is the purpose of using many copies of each port under one label.

First use **any** coupling of two uniform product words $V,V'$ and sample messages from the fixed kernels $M\mid V$ and $M'\mid V'$ independently given the two words. Their label vectors need not agree. By (7), (8), (10) and (3),
$$
m\,\mathbb E d_H(V,V')\le
m\,\mathbb E d_H(R,R')+(w+\alpha)N, \tag{11}
$$
since $2(m+w)\zeta+2(4+l)/J\le\alpha$. Each copy has the original one-message marginal. We will later choose a different coupling with equal labels, keeping these marginals.

## 7. Extracting one matching, not a matching per message

For the first coupling, take $V$ uniform and independently change every coordinate to a uniformly chosen different symbol. Its partner $V'$ is uniform. By (11),
$$
\frac1N\sum_j p_j\le(w+\alpha)/m\le\rho,\qquad
p_j=\Pr(R_j=R'_j). \tag{12}
$$

**Four-color lemma.** For a randomized symbol $C$ generated from $V$, and $C'$ from $V'$ by the same kernel with independent conditional draws, write $p=\Pr(C=C')$. Some coordinate $i$ and permutation $\sigma$ of the four symbols satisfy
$$
\Pr(C\ne\sigma(V_i))\le 2^{32}\sqrt p . \tag{13}
$$

**Proof.** If $p\ge2^{-64}$ the bound is trivial. Otherwise let $F_a=1_{\{C=a\}}$, $f_a=\mathbb E[F_a\mid V]$, $\mu_a=\mathbb E f_a$. Use an orthogonal product basis of constants and mean-zero one-coordinate functions. The single-coordinate transition has eigenvalue $-1/3$ on mean-zero functions; the degree-$j$ multiplier is $(-1/3)^j$. Expanding the coincidence probability and substituting the total mass for the degree-one term gives
$$
p=\frac43\sum_a(\mu_a-1/4)^2
+\frac13\sum_a\mathbb E\operatorname{Var}(F_a\mid V)
+\sum_a\sum_{j\ge2}\left(1/3+(-1/3)^j\right)\|f_a^{=j}\|_2^2.
$$
In particular the last coefficients are at least $1/4$. For a fixed color write $F_*=F_a$, $G=\mu_a+\sum_i G_i(V_i)$ for its degree-at-most-one projection. Then
$$
\mathbb E(F_*-G)^2\le4p,\quad |\mu_a-1/4|\le\sqrt p,\quad
v=\sum_i v_i\ge1/8,\quad v_i=\mathbb E G_i^2.
$$
Here $G_i=\mathbb E[F_*\mid V_i]-\mu_a$ are centered independent variables bounded by one, $v\le1$, and $v\ge1/8$ follows from $\mu_a(1-\mu_a)-4p$. Expanding the sixth moment of their sum gives at most $6^6$: singleton indices vanish, there are at most $6^6$ partitions of the six factors, and for each partition with $r$ blocks of size at least two the absolute contribution is bounded by $(\sum_i v_i)^r$. Hence $\mathbb E(1+|G|)^6\le2^5(2^6+6^6)<2^{24}$. Factoring $G^2-G=(G-F_*)(G+F_*-1)$ and applying Cauchy-Schwarz gives
$$
\mathbb E(G^2-G)^2\le
\sqrt{\mathbb E(G-F_*)^2}\sqrt{\mathbb E(1+|G|)^6}\le2^{13}\sqrt p.
$$
The degree-two component is $2\sum_{i<j}G_iG_j$, whose squared norm is $4\sum_{i<j}v_iv_j\ge2v(v-\max_i v_i)$. Thus for a maximizing $i$ the mean-square prediction error from $V_i$ is at most $2^{16}\sqrt p$. Rounding the conditional mean at $1/2$ gives error at most $2^{17}\sqrt p$, since $\min(t,1-t)\le2t(1-t)$.

Each rounded class has measure a multiple of $1/4$ within $(2^{17}+1)\sqrt p$ of $1/4$, so is a singleton in its coordinate. Two colors using different coordinates would have overlap $1/16$, exceeding the sum of their errors. The same argument excludes the same singleton for different colors. The four singleton classes therefore give a permutation of one coordinate, proving (13).

Apply (13) to each $R_j$ and use Jensen and (12). There are predictions $\widehat R_j=\sigma_j(V_{i(j)})$ with total expected Hamming error at most $2^{32}\sqrt\rho\,N\le\tau N$. These are fixed functions of the unconditional joint law, not of a realized message or label vector.

Let $I$ be the positive coordinates missed by $i(j)$. For a second coupling, change exactly those coordinates of $V$ by fixed derangements. All predicted symbols remain unchanged. Since the one-copy marginals are unchanged, $\mathbb E d_H(R,R')\le2\tau N$. Applying (11) gives $|I|\le(2\tau+\rho)N\le3\tau N$. Keep one representative per used coordinate and reassign duplicates bijectively to the unused coordinates. The resulting map $j\mapsto i(j)$ is a **single bijection** with total expected error at most $4\tau N$.

## 8. Testing the fixed matching with equal labels across trials

Now sample a common $\Lambda=\lambda$ and a uniform $V$ independently. For each positive $i$ and its paired negative $j$, use (4) with their labels and $\sigma_j$ to pick one of the three perfect matchings. Send $V_i$ to its partner in that matching to obtain $V'_i$. Thus **conditional on every $\lambda$**, both ideal words have uniform product marginals. Sample the two messages using the fixed conditional laws $M\mid(V,\Lambda)$ and $M'\mid(V',\Lambda)$. This is valid by (10): the ideal word is independent of the label vector. The full one-copy marginals are unchanged. In particular the prediction errors still average at most $4\tau N$ per copy. We do not need independence of the two predictions here.

The two messages now have the same label vector, so apply (9). Replacing their positive choices by the ideal ones costs at most $2(m+w)\zeta N$ in expectation. The conditional-entropy terms cost at most $2\beta/J$. Hence
$$
\mathbb E\sum_i d_{\ell_i}(V_i,V'_i)
\le\mathbb E\sum_j d_{\ell'_j}(R_j,R'_j)+\alpha N. \tag{14}
$$
Every positive distance includes $m$, and every actual negative distance includes **at most** $m$. Replacing the small negative $t$ terms by their predictions costs at most $8w\tau N$ in expectation by the two error counts. By (4) the difference of the ideal small terms counts at least all unequal labels. Consequently
$$
\mathbb E\#\{j:\ell_{i(j)}\ne\ell'_j\}
\le(\alpha+8w\tau)N<2\alpha N.
$$
This contradicts (2) with replication, which demands at least $16\alpha N$ mismatches for this fixed bijection. The large scale $m$ never multiplies a prediction error in this last step because every ideal symbol changes.

Therefore in NO every code has $I(M;Y^n)<n(B-\epsilon)$. Fano gives $(1-P_e)\log|\mathcal M|\le I(M;Y^n)+1$, proving (1) in the limit. For zero error no Fano slack is necessary. The argument uses neither an assumed form of compression nor separate decodability at the relay.

## 9. From an effective gap to arbitrary fixed additive error

For any alleged algorithm of fixed error $E$, take an integer $t$ with $t\epsilon>2E$. Form one larger relay channel by running $t$ independent copies of the same transition law in parallel per time step. Its capacity is exactly $tC$. For the lower bound run independent codes in parallel, splitting the single message; the joint error is at most the sum of errors. For the upper bound serialize an arbitrary vector code into the original channel, computing the entire relay input vector before each group and ignoring within-group observations. This is strictly causal and has exactly the vector code's error. The same proof applies to $C_0$.

Compare the algorithm's output with $t(B-\epsilon/2)$. The error intervals in (1) are disjoint. The construction is finite and effective for each input, and $t$ is chosen without knowing the halting witness size. This gives the claimed contradiction to FA. It also makes the rational strict-threshold problem undecidable. It is not a fixed-alphabet or relative-error result.

## 10. Small check of the mechanism, independent of FA

Take two independent uniform $h$-bit strings $X_0,X_1$ as the relay's observation each use. Its input is a pair $T_0,T_1$ of $h$-bit strings. The source chooses bits $s,r$ and $h$ bits $u$. The destination sees $(s,T_r,u\oplus X_s)$. The relay copies the previous pair and the source sets $r_i=s_{i-1}$. Every payload except the last is decoded exactly. This achieves $1+h$ bits/use in closure. No code exceeds it: the output has at most $1+2h$ bits and, at every fixed message, the masked payload word alone has entropy $nh$. This small example checks the delay and entropy budget, **not** the hard-instance converse.

### Comparison with a proposed single-letter formula

There is a potential conflict with [Ponniah, *The Capacity of the Relay Channel*, v2, Section IV, equations (80)-(98) and Theorem 4](https://arxiv.org/html/2609.15709v2#S4). Here is a concrete way of checking it separately from the undecidability argument. Take $h=2$ in the preceding example, so the operational capacity is **3 bits/use**. Put $X=(X_0,X_1)$, $T=(T_0,T_1)$, $W=(s,r,u)$, $D=T_r$, $Y=(s,D,u\oplus X_s)$. Decode-forward has rate zero since $X$ is independent of $(W,T)$.

For the independent-input reading of uncoordinated compress-forward, let $W,T$ be independent and let $V$ be any description drawn from $(X,T)$ with $I(V;X\mid T)\le I(T;Y)$, as in the relaxed (92). Write $p=\max_a\Pr(s=a)$ and $d=H(D\mid s,T)\le1$. The masked packet is uniform independent of $(W,T)$, whence $I(T;Y)\le2-d$. The description is independent of the source given $T$. The rate in (96) satisfies
$$
\begin{aligned}
I(W;V,Y\mid T)
&\le h_2(p)+d+\sum_a\Pr(s=a)I(X_a;V\mid T)\\
&\le h_2(p)+d+p(2-d)\\
&\le h_2(p)+1+p\le\log_2 6<3.
\end{aligned}
$$
For the first line, bound the entropy of the masked packet by two and subtract its entropy given $W,T,V$, namely the average conditional entropy of $X_s$. The second line uses independence of the two state components given $T$. No bound on the size of $V$ is needed.

For the forward-law expression in (97), (82) is proportional to the uniform state law as a function of the relay observation: the latter is independent of both inputs. Thus (83), on its support, has no dependence on that observation. Under (85) the description conveys no state information given $T$, so that rate is at most $H(s,D\mid T)\le2$ even for correlated inputs. The printed set names in (94)-(95) appear interchanged. If the alignment restriction (88) is imposed on (96) literally, the same proportionality makes its description state-independent on any normalized feasible law; if the names are swapped back, the independent-input estimate above applies. This is a proposed discrepancy with those displayed expressions, not a claim about a different corrected formula. It warrants checking against the authors' intended conventions.

### What needs independent review

The principal points are: (i) simultaneous use of a common relay tape when comparing two messages in (8); (ii) switching from an unconditional pair of trials to a common-label pair without changing either one-copy marginal in (10)-(14); (iii) preservation of the action gap under the clock and replicated matching; and (iv) the exact imported finite-action theorem. The proof uses a nonorthogonal source-relay interaction of the kind studied in [Li, Simeone and Yener](https://arxiv.org/abs/1102.0755), with both conferencing rates zero. The four-color estimate is related to [Alon, Dinur, Friedgut and Sudakov on graph products](https://people.math.ethz.ch/~sudakovb/tenzor-coloring.pdf); Section 7 includes the needed randomized version. The argument does not depend on the preprint comparison above.
