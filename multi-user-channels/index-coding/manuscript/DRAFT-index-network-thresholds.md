# Undecidable capacity thresholds for unicast index and network coding

**Research note, 14 December 2026.** This is a direct reduction using Yashfe's almost-entropic matroid theorem. The reduction below is a draft, not a claim of priority or independent verification. It uses neither the proposed broadcast-channel proof nor an assumption on noisy channels.

**Result.** For equal-size independent messages and unrestricted (possibly nonlinear) codes, the following exact decisions are undecidable:

1. Given a directed single-unicast index-coding instance and a positive integer $k$, is its asymptotic broadcast rate $\beta$ equal to $k$, even promised $\beta\ge k$? Equivalently, does its symmetric capacity reach $1/k$?
2. Given a directed acyclic multiple-unicast network with unit noiseless edges, is its symmetric capacity exactly one, even promised it is at most one?

Both statements hold for zero error in the limit and for vanishing average error. **They do not establish numerical uncomputability.** Section 6 identifies a precise additional question needed for the latter in the index-coding case.

## 1. What is imported

[Cheuk Ting Li, IEEE Transactions on Information Theory, 2023](https://arxiv.org/abs/2205.11461) proves undecidability of exact finite network solvability over some finite alphabet and notes implications for multiple unicast and index coding. See also [Effros, El Rouayheb and Langberg](https://arxiv.org/abs/1211.6660) for the network-to-index reduction. A fixed finite alphabet **and** fixed blocklength permit exhaustive search. Existence of a finite exact solution is not the same as the supremum of rates reaching a threshold.

For the asymptotic statements use [Geva Yashfe, Theorem 1 and Section 7](https://arxiv.org/html/2509.06302v1#Thmthm1): there is no algorithm recognizing whether an input finite matroid has an almost-entropic rank vector. A rank vector $r$ is almost entropic if it lies in the closure $K$ of finite joint entropy vectors. This closure is a cone, so normalized joint entropies of finite variables belong to it. In particular, the reduction below does not require undecidability with a promised positive distance from $K$.

Write $M$ for a matroid with $m$ elements $E$, rank $r=r(E)$, and circuits $\mathcal C$ (minimal dependent sets). We may remove loops and coloops. Removing them preserves almost-entropic recognition in both directions: restrict the profile, or add constants and independent fair bits, respectively. An empty remainder is trivial. Thus each element lies in at least one circuit, and each circuit has at least two elements. A basis is a maximal independent set. For a basis $B$ and $e\notin B$, there is a unique circuit in $B\cup\{e\}$, called the fundamental circuit of $e$ relative to $B$.

## 2. From a directed graph to a storage problem

An index instance has $v$ independent $t$-bit messages. Receiver $i$ knows the messages in $N_i$, not including $i$, and wants message $i$. Define $A_t$ to be the maximum size of a set of $v$-tuples of $t$-bit strings on which every coordinate $i$ is a function of the coordinates in $N_i$. Call this a storage set. These tuples need **not** have independent coordinates. Put
$$
\gamma=\sup_{t\ge1}\frac{\log_2 A_t}{t}.
$$
The broadcast rate is the infimum asymptotic number of broadcast bits per message bit. For both error conventions,
$$
\beta=v-\gamma. \tag{1}
$$
This is the [index coding / storage duality](https://arxiv.org/abs/1511.01050). Here is the short proof. For a broadcast of $b$ bits with joint success probability $1-p$, each broadcast fiber restricted to successful inputs is a storage set, so $(1-p)2^{tv}\le 2^b A_t$. Conversely, translates of a storage set under bitwise XOR are storage sets. Uniform random translates cover all $2^{tv}$ tuples using at most $\lceil(2^{tv}/A_t)(1+tv\ln 2)\rceil$ translates by the union bound. Broadcast the index of a covering translate. Receivers subtract its shift from their known coordinates and use the local recovery functions. The $O(\log t)$ overhead vanishes; Cartesian powers of any fixed storage set allow arbitrarily large $t$ at the same normalized size. This also explains why vanishing error does not improve the asymptotic value here.

## 3. A single-unicast graph built from circuits

Create a main coordinate $Z_e$ for each element $e$ and one share $T_{e,C}$ for every circuit $C$ containing $e$. Write $T_e$ for the bundle, $d_e$ for its size, and $a=\sum_e d_e$. There are $v=m+a$ coordinates. Give each coordinate **one** receiver:

| Requested coordinate | Side information |
|---|---|
| $Z_e$ | All shares $T_e$ |
| $T_{e,C}$ | Its siblings $T_e\setminus\{T_{e,C}\}$ and the main coordinates $Z_{C\setminus\{e\}}$ |

There is no receiver demanding more than one coordinate and no coordinate demanded twice. Put
$$
D=a-m+r,\qquad k=v-D=2m-r.
$$
We prove that $\gamma\le D$ and
$$
\gamma=D\quad\Longleftrightarrow\quad M\text{ is almost entropic}. \tag{2}
$$

### Upper bound and extracting the matroid

Take a uniform point in an arbitrary storage set. Normalize entropies by $t$, so each coordinate has entropy at most one. Let $H$ denote these normalized entropies. Choose a basis $B$. From each bundle omit one share, choosing the fundamental circuit for each $e\notin B$ and any incident circuit for $e\in B$. The following $D$ coordinates determine the entire stored tuple:

- $Z_B$;
- all shares except the one omitted per element.

Indeed, recover the missing nonbasis shares using the basis elements in their fundamental circuits, then the nonbasis main coordinates using their bundles, then all remaining missing shares. Hence joint entropy is at most $D$. Write it as $D-\delta$, where $\delta\ge0$.

For **every** such determining list, each sublist of length $j$ has entropy at least $j-\delta$, since the remaining entries can contribute at most $D-j$. Also, mutual information between any two disjoint sublists is at most $\delta$ by the same argument. In particular $H(Z_I)\ge |I|-\delta$ for every independent $I$, by extending it to a basis.

**Removing the sibling information.** Fix a circuit $C$ and an element $e\in C$. Choose $f\in C\setminus\{e\}$ and extend $C\setminus\{f\}$ to a basis $B$. Necessarily $f\notin B$ and its fundamental circuit is $C$. In the determining list omit $T_{e,C}$ and $T_{f,C}$, with the other choices as above. Put $U=T_e\setminus\{T_{e,C}\}$. The entire tuple $Z_C$ is a function of the part of this list **outside** $U$: it contains $Z_{C\setminus\{f\}}$ and the siblings of $T_{f,C}$, which determine $T_{f,C}$ and hence $Z_f$. By data processing,
$$
I(U;Z_C)\le\delta.
$$
But $Z_e$ is a function of $(U,Z_{C\setminus\{e\}})$ by first recovering $T_{e,C}$. Therefore
$$
H(Z_e\mid Z_{C\setminus\{e\}})
=I(U;Z_e\mid Z_{C\setminus\{e\}})\le I(U;Z_C)\le\delta. \tag{3}
$$
This step is needed because otherwise the extra shares could alter the dependencies on the main coordinates.

For any subset $S$, take a basis $I$ of its restriction. Each $e\in S\setminus I$ has a circuit contained in $I\cup\{e\}$. Equation (3), the chain rule and the independent-set lower bound give
$$
r(S)-\delta\le H(Z_S)\le r(S)+(|S|-r(S))\delta.
$$
If $\gamma=D$, the normalized profiles approach the rank vector, proving it is almost entropic. Quantitatively, for $d=\operatorname{dist}_\infty(r(\cdot),K)$ this gives $d\le m(D-\gamma)$.

### Achievability without assuming exact finite representability

Choose any $\xi>d$. A finite joint law can approximate the rank vector within $\xi$ in every coordinate, by the definition of closure. Approximate this law by a rational one while keeping the strict tolerance. For a large common denominator multiple $n$, take its joint type class (all length-$n$ samples having exactly that empirical law). Standard multinomial counts give:

- At least $2^{n(r-\xi-o(1))}$ joint words.
- At most $2^{n(1+\xi)}$ possibilities for any one element's word.
- Given the words indexed by $C\setminus\{e\}$, at most $2^{2n\xi}$ possible words for $e$. This follows from the conditional type-class bound, because $r(C)=r(C\setminus\{e\})$.

For each of the $a$ circuit incidences assign an ordinal to $e$'s word within the list associated with the other words of that circuit. Retain the largest class with all $a$ ordinals fixed. This costs at most $2^{2na\xi}$ in size and makes all circuit recoveries **exact** on the retained set. Injectively label each element's words by $t=\lceil n(1+\xi)\rceil$ bits.

For each retained main tuple, independently choose all shares subject only to the XOR of each bundle equaling its main coordinate. There are $2^{t(a-m)}$ choices. The main receiver takes the XOR, and a share receiver recovers its main value using the circuit dependency, then subtracts the siblings. This is a storage set, so
$$
\gamma\ge a-m+\frac{r-(1+2a)\xi}{1+\xi}.
$$
Let $\xi$ decrease to $d$. Combining the two directions and (1),
$$
\boxed{\frac{d}{m}\le \beta-k=D-\gamma\le
\frac{(r+1+2a)d}{1+d}.} \tag{4}
$$
In particular $\beta=k$ exactly when the matroid is almost entropic. No effectiveness of a sequence of approximants is needed for this equivalence. All graph and threshold data are computed from the finite rank table.

## 4. Turning it into a multiple-unicast network

For each of the $v$ messages create a distinct source and a distinct sink that wants only that message. Use the following directed acyclic network with noiseless unit edges:

1. Each source sends through one unit edge to its own splitter. The splitter has one outgoing edge to the central encoder and one to every sink that knows this message in the index instance.
2. The central encoder communicates with a fan-out node over $k$ unit links.
3. The fan-out node has $k$ unit links to each sink. If parallel links are disallowed, replace each by a path of length two with its own new internal node.

In the standard block DAG model, if each edge carries $t$ bits, each sink can receive the same $kt$ central bits. The single outgoing edge per source implies symmetric capacity at most one. Conversely, a network code yields an index code by broadcasting all $kt$ bits at the central cut. Each index receiver can simulate its direct side links using the messages it knows, and can simulate the fan-out from the broadcast. This preserves the error probability. An index code with $b$ broadcast bits for $u$-bit messages runs on this network at blocklength $\max\{u,\lceil b/k\rceil\}$, by routing the original side information and copying the broadcast. Passing to limits gives, for either error convention,
$$
C_{\rm net}=\min\{1,k/\beta\}=k/\beta. \tag{5}
$$
The last equality uses $\beta\ge k$. Hence testing $C_{\rm net}=1$ is undecidable even among these directed multiple-unicast networks. The number of users grows. No general equivalence of zero and vanishing error in arbitrary distributed networks is needed.

## 5. What the threshold proof does not show

The two alternatives are $C_{\rm net}=1$ and $C_{\rm net}<1$, **not** $C_{\rm net}=1$ and $C_{\rm net}\le1-\epsilon(M)$ with a computably supplied positive separation. Bound (4) involves the unknown distance to a closed entropy cone. It does not supply that separation.

For comparison, let $x_e=1$ if program $e$ never halts and $x_e=1-2^{-j}$ if it first halts at step $j\ge1$. This family is uniformly computable to error $2^{-n}$ by simulating $n$ steps, but equality to 1 is undecidable. A threshold theorem alone cannot rule out an approximation algorithm.

## 6. A precise numerical frontier

For **single-unicast index coding**, the reduction gives the following criterion when combined with [Kupavskii and Terekhov, Section 10, Theorem 10.3](https://arxiv.org/html/2610.27892v1#S10):

> Uniform numerical computability of the asymptotic symmetric index-coding capacity is equivalent to the existence of a procedure that halts exactly on finite matroids that are **not** almost entropic.

**Forward.** Given a matroid, reduce it to the instance above and request successively finer certified intervals for $\beta$ (or invert the symmetric rate, which is at least $1/v$). Halt once the lower endpoint exceeds $k$. This happens exactly off the almost-entropic class. Loops, coloops and empty remainders are handled as in Section 1. The same implication follows from a numerical oracle for general directed multiple-unicast symmetric network capacity by (5).

**Reverse for index coding.** For any directed index graph, call a set of vertices closed when it contains $i$ whenever it contains $N_i$. Closed sets form an intersection-closed family containing the full set. A storage set is exactly a family of tuples in which the agreement set of every pair is closed: this is another way of saying that agreement on the known coordinates forces agreement on the demanded one. Thus $A_t$ in (1) equals the extremal function for this closure system on an alphabet of size $2^t$. Its growth exponent is $\gamma$ by concatenation and the existence of the limit (equivalently, restrict the closure-system limit to powers of two). Theorem 10.3 of the cited preprint gives computability of these exponents under the stated halting-procedure hypothesis. Equation (1) finishes the implication. This uses the paper's **equivalence**, not the truth of its open conjecture.

Consequently, the approximation question remains distinct. A refutation of Kupavskii and Terekhov's Conjecture 10.2 would imply numerical uncomputability for both models. This note does not refute it or establish the reverse implication for arbitrary distributed networks.

### Related work and scope

The route through almost-entropic recognition and exact network thresholds also appears in [December 2026 project notes on asymptotic network decidability](https://www.gokhanmergen.com/agentic-information-theory/problems/network-coding-capacity-decidability.html), which discuss unrefereed reductions via Chan-Grant networks. The direct circuit-and-share argument here keeps one receiver per message. For background see [Riis on graph guessing and network coding](https://arxiv.org/abs/0711.4175) and [Chan and Grant on network coding via entropy functions](https://arxiv.org/abs/1201.1062). This note is not a result on the Shannon capacity of a fixed confusability graph: index-coding agreement constraints act on entire message blocks.
