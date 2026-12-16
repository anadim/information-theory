# Undecidable thresholds for noiseless multiple unicast and uncomputable capacities in noisy networks

**Abstract.** It is undecidable whether the symmetric multiple-unicast capacity of a simple directed acyclic network of unit bit pipes equals one, even when the cut bound is one and no finite common alphabet admits a perfect solution. This holds separately for zero error and vanishing average error. The proof identifies the optimal finite-block success probability with that of a single-unicast index problem. A second construction needs only two source-destination pairs, at a growing integer threshold. We determine the entire rate region of a padded version and realize the distance to the closed entropy cone as a shortfall from the cut. It is also undecidable whether the vector-linear supremum equals the unrestricted capacity, even when the latter is given. These are exact comparisons. On the first parametrized family, a fixed relative gap is decidable if and only if non-almost-entropic matroids are computably enumerable. Numerical computability for noiseless networks remains open.

For a single message through a noisy diamond, saturation of the exit links is equivalent to private-message broadcast feasibility. At an infeasible exit cut, success decays exponentially for codes approaching the cut. Using the two-receiver broadcast noncomputability theorem, we show that **no fixed finite additive error suffices** to approximate capacity, even with a strictly positive dyadic product first hop, equal integer pipes and a known cut bound. Independent noisy channels of the same capacities can replace the pipes. Separate conditional results concern a proportional gap with growing alphabets, a shrinking gap with fixed alphabets, and generalized feedback. In contrast, a directed acyclic graph consisting entirely of separately driven independent point-to-point channels is numerically equivalent to a bit-pipe graph for vanishing average error.

## 1. Questions and scope

Rates are in bits per use. Write $\log=\log_2$, $[x]_+=\max(x,0)$ and $h_2$ for binary entropy. A capacity is a supremum in the closure of achievable rates. Equality at the supremum need not be achieved by any finite code. A **numerical algorithm** must halt on every finite instance and every rational $\epsilon>0$ with a rational answer within $\epsilon$ of the value. A **gap decision** need only be correct and halt on the two promised alternatives. A set is computably enumerable (c.e.) if some procedure halts exactly on its members.

The two reductions have opposite enumerability obstructions. In the noiseless construction the **saturated** instances are not c.e. A positive shortfall on each negative instance is not a computable separation. In the noisy construction the **nonsaturated** instances are not c.e. Since a numerical algorithm would eventually certify every strict shortfall from a known cut, this second obstruction already rules out numerical computation. Neither statement concerns the time needed to optimize a code at a prescribed finite length.

| Family | Quantity and error | Question | Result | Scope or dependency |
|---|---|---|---|---|
| Simple unit-edge DAG, many unicasts | Symmetric $C_0$ or $C_{\rm av}$ | $C=1$ versus $C<1$ | Undecidable; YES not c.e., even promised no perfect finite solution | Cut bound one; depth four with one source exit, three without; Sections 3, 5 |
| Unit-edge DAG of maximum total degree three | Either symmetric capacity | Same test with a prescribed rational routing value in $(0,1)$ | YES not c.e., even promised no perfect finite solution | Leaf terminals, logarithmic depth and ordering-cut bound one; Section 5.2 |
| Circuit panel, without a no-solution promise | Perfect common-alphabet code | Some finite alphabet of size at least two | Undecidable but c.e. | Fixed alphabet and length are decidable; Section 5.1 |
| Simple unit-edge DAG, two unicasts | Symmetric or sum, either error | $C_2=v$ or $C_{\Sigma,2}=2v$ | Each undecidable; YES not c.e. | Integer $v$ grows; fixed $(1,1)$ after rational rescaling only; Sections 4, 5 |
| Noiseless DAGs, including two unicasts | Either symmetric capacity | $C=C_{\rm lin}$ | Undecidable; YES not c.e. | Prescribed field or best over fields, even given a one-use optimal binary code; Section 5.2 |
| DAGs with auxiliary demands | Either capacity | $C=C_{\rm rout}$ | Equivalent on this family to $\beta(G)\ge q$ and to validity of unconditional linear information inequalities | Opposite comparison; no unconditional undecidability claim; Section 5.3 |
| Marked index-to-network construction | Either capacity | $C=1$ versus $C\le 1/q$, fixed rational $q>1$ | Decidable **iff** non-almost-entropic matroids are c.e. | Equivalence, not a resolution; Section 5.4 |
| Marked two-unicast construction | Symmetric or sum, either error | Saturation versus a fixed positive additive shortfall | Decidable **iff** non-almost-entropic matroids are c.e. | Exact values on the padded families; Sections 4, 5.4 |
| Two unicasts with acyclic padding | Closed region, either error | Realize a prescribed entropy optimization | One network suffices for a finite disjunction of closed-cone feasibility tests | No computable separation inferred; Sections 4.3, 5.4 |
| Unrestricted unit-edge DAGs | Symmetric, either error | Any fixed finite additive accuracy | Equivalent to arbitrary precision; **open** | Source degrees may grow; Section 5.4 |
| DAG of separately driven independent memoryless edges | Vanishing average error | Numerical computation; exact threshold | Numerically equivalent to bit pipes; exact test still undecidable | Even the same positive channel on every edge for the exact test; Section 6.3 |
| Primitive diamond | One message, vanishing average error | Exit-link saturation | Equivalent to broadcast feasibility and subexponential success at the cut | Unconditional identity and modulus, even for correlated arms; Section 6 |
| Two-relay rational diamond | One message, vanishing average error | Requested precision; exact exit-link saturation | No approximation scheme; saturation undecidable | Broadcast region theorem [BC]; product hop and integer budgets suffice; Appendix B |
| Positive dyadic product first hop, equal integer pipes | One message, vanishing average error | Any fixed finite additive accuracy; saturation versus any fixed positive shortfall | Both impossible; saturation not co-c.e. | Either broadcast theorem in [BC, Theorem 1], growing alphabets; Section 7.1 |
| Same diamond, growing alphabets | One message, vanishing average error | Saturation versus a proportional shortfall | Undecidable under (W) | Stronger word-test hypothesis, not (B) alone; Section 7.4 |
| Product first hop of shape $(118259969,17,17)$, pipes $(4,4)$ | One message, vanishing average error | Saturation at eight; requested precision | Undecidable and numerically uncomputable under (P) | **Instance-dependent** gap and unbounded probability precision; Section 7.5 |
| Four-node memoryless networks | One message, vanishing average error | Saturation and approximation | Each diamond result transfers with its own hypotheses | Independent positive second hops of known capacities; Section 7.2 |
| X-channel and cognitive interference channel | Private sum or symmetric rate, vanishing average error | Any fixed finite additive accuracy | Impossible | Sum uses (B), symmetric rate needs only (BR); Section 7.2 |
| Three encoders with generalized feedback | Sum or symmetric rate, vanishing average error | Any fixed finite additive accuracy | Impossible | Positive agreement channel, (BR); Section 7.2 |
| Two encoders with generalized feedback | Sum or first axis, zero or vanishing average error | Printed integer versus at least one bit below | Impossible under (FA) | Separate finite-action input; a smaller gap survives full support for average error only; Appendix A |

All graphs and alphabets are finite. Channel and budget data in algorithmic questions are rational unless further restricted; alphabet sizes may grow. Messages are independent and uniform. There is no external advice, assistance or feedback except for the observations expressly specified in the feedback models. Codes may be nonlinear. Input-independent coding tapes can be fixed jointly by averaging success; this does not remove channel noise. For a fixed finite number of sinks, vanishing probability of any error and vanishing error at each sink are equivalent.

In the noiseless **block DAG** convention, every unit edge carries a word of $t$ bits; a vertex acts on its incoming words and its own messages in a topological order. The sources and terminals are pairwise distinct; no edge enters a source or leaves a terminal. Each terminal demands just its own source's message. $C_0$ uses perfect codes, and $C_{\rm av}$ permits the joint error to tend to zero as $t$ grows. Symmetric rates use equal $u$-bit messages and rate $u/t$; sum rates allow different lengths and add the individual rates. Restriction to equal binary subalphabets loses less than one bit on rounding down the minimum log size: random independent subsets preserve average success in expectation.

We use finite-alphabet entropy identities, the error-indicator bound $H(M\mid\widehat M)\le 1+p\log|\mathcal M|$ at error probability $p$, the law of large numbers, the divergence bound on total variation and the memoryless point-to-point coding theorem. The noiseless undecidability theorem imports results on **matroid rank tables** [E, W], not an oracle for distance to an entropy cone. The diamond impossibility imports the numerical theorem [BC], not a conjecture about a single-letter formula. The reductions and quantitative identities are proved below. Sections 7.3-7.5 and Appendix A state separate sufficient hypotheses; they are not needed for the basic diamond theorem. None of the noisy inputs enters the noiseless results. Appendix B distinguishes the written proofs from the scope of the Lean 4 declarations.

## 2. From a rank table to local recovery

### 2.1. Storage and broadcast

An index instance $G$ on $v\ge1$ vertices gives receiver $i$ the messages indexed by $N_i\subseteq[v]\setminus\{i\}$ and asks it for message $i$. A central sender sees all the messages. Let $\beta(G)$ denote the limiting minimum number of broadcast bits per message bit. A **storage set** of width $t$ is a set of tuples of $v$ binary $t$-words on which each coordinate is a function of its neighbors $N_i$. The stored coordinates need not be independent. Write $A_t(G)$ for the largest cardinality and put $A_0=1$.

**Lemma 1 (storage identities).** For either error convention,
$$
 \gamma(G)=\lim_{t\to\infty}\frac{\log A_t(G)}t
          =\sup_{t\ge1}\frac{\log A_t(G)}t,\qquad
 \beta(G)=v-\gamma(G),\qquad 1\le\beta(G)\le v.                 \tag{1}
$$
For any law on $t$-word coordinates $X=(X_i)$ and a finite variable $U$,
$$
 H(X\mid U)-\sum_i H(X_i\mid U,X_{N_i})\le\log A_t(G).         \tag{2}
$$

**Proof.** Concatenating storage sets gives superadditivity of $\log A_t$. Deleting any one coordinate is injective on a storage set. For a $b$-bit broadcast with success $p$, the successful part of each broadcast fiber is a storage set, so $p2^{tv}\le 2^bA_t$. Conversely, bitwise XOR translates of a largest storage set are storage sets. With $N=2^{tv}$, taking $\lceil(N/A_t)(1+\ln N)\rceil$ independent uniform translates leaves fewer than one tuple uncovered in expectation. Send the index of a covering translate; subtract its shifts from the side messages, recover the missing entry and restore its shift. The overhead over $tv-\log A_t$ is $O(\log(t+1))$ for fixed $G$. This proves (1), including the error assertion; see also [S].

For (2) fix $U=u$. Independently draw each entry of each local recovery table from the conditional law of $X_i$ given its side tuple and $u$, using arbitrary entries on null contexts. A tuple $x$ is recovered with probability
$w(x)=\prod_i P(x_i\mid u,x_{N_i})$. The sum of these weights is at most $A_t$, since the successful tuples of any fixed tables form a storage set. Apply concavity of $\log$ to $w(X)/P(X\mid u)$ on the support and average over $u$. In particular (2) needs neither independence nor exact recovery in the trial law. $\square$

We will also use a version with entropy budgets. Let $K_m$ be the closure of joint entropy profiles of $m$ finite random variables, including every subset entropy. It is a convex cone: independent products add profiles, and a common flag of probability $\lambda/N$ can select $N$ independent copies on success and constants otherwise. Each nonempty entropy is then $\lambda H(S)+h_2(\lambda/N)$. Let $N\to\infty$ and take closures. In particular normalized entropy profiles belong to $K_m$. Conditional entropies below denote differences of profile entries.

**Lemma 2 (entropy budgets).** On an almost-entropic profile $g$ of $(X,U)$, for $s>0$,
$$
 g(X\mid U)\le s\gamma(G)+\sum_i[g(X_i)-s]_+
                       +\sum_i g(X_i\mid U,X_{N_i}).            \tag{3}
$$

**Proof.** By continuity it suffices to use a finite rational law. For multiples $n$ of its denominator, take the joint type, the words with exactly the given empirical frequencies. Its size is $2^{nH(X,U)-o(n)}$ by the multinomial formula. There are at most $2^{nH(U)}$ possible $U$-words. Keep a largest fiber. Partition the marginal words at $i$ into bins of size at most $2^{\lfloor ns\rfloor}$, at most $2^{n[H(X_i)-s]_++o(n)}$ bins, and keep a largest joint bin. Relabel within each chosen bin injectively. For fixed neighboring words the list at $i$ has size at most $2^{nH(X_i\mid U,X_{N_i})}$: each possible word has the reciprocal of this bound as its product conditional probability. Apply (2) to the uniform retained tuple with constant auxiliary, divide by $n$ and pass to the limit. $\square$

In particular, for arbitrary finite conditioning data $B$,
$$
 H(X\mid B)\le \gamma(G)\max_i H(X_i\mid B)
                   +\sum_i H(X_i\mid X_{N_i},B).                \tag{3a}
$$
Apply (3) with a constant auxiliary to the profile $S\mapsto H(X_S\mid B)$, a convex combination of entropy profiles, with $s$ its largest singleton. If $s=0$ use subadditivity.

### 2.2. Several recoveries of one coordinate

A **groupcast** instance $\mathcal H$ has $m$ coordinates and $d_i\ge1$ requests for coordinate $i$, from sets $N_{ij}$ not containing $i$. A storage set must satisfy every request. Write $a=\sum_i d_i$. Form a single-unicast graph $U(\mathcal H)$ with a main $Z_i$ and a bundle $T_i=(T_{ij})_{j=1}^{d_i}$. The main sees the whole bundle; share $T_{ij}$ sees its siblings and $Z_{N_{ij}}$.

**Lemma 2a (exact transfer).** With the same storage exponent convention,
$$
 \gamma(U(\mathcal H))=a-m+\gamma(\mathcal H).                \tag{3b}
$$
For any finite joint law on $Z$ and $s=\max_i H(Z_i)$,
$$
 H(Z)-\sum_i\max_j H(Z_i\mid Z_{N_{ij}})\le s\gamma(\mathcal H).
                                                                    \tag{3c}
$$

**Proof.** For (3c) first use a rational law, $s>0$, a joint type of length $n$ and $b_i=\max_j H(Z_i\mid Z_{N_{ij}})$. Give each possible word at $i$ an independent uniform label of $\lceil nb_i+\log(2a)\rceil$ bits. In each of the $d_i$ conditional lists there are at most $2^{nb_i}$ possible words. For each tuple the probability of losing uniqueness in any request is at most $1/2$ by the union bound. Choose labels leaving at least half the tuples collision-free and freeze a most frequent vector of labels among them. The remaining words fit in $\lceil ns\rceil$ bits per coordinate and satisfy all recoveries. Divide log sizes by $n$ and take limits. Continuity and the trivial zero case finish (3c). The cost at one coordinate is the **maximum**, not the sum, of the conditional entropies.

In a uniform width-$t$ storage tuple for $U(\mathcal H)$, for every $j$,
$$
 H(T_i\mid Z)\le H(T_i\mid Z_i,Z_{N_{ij}})
       = H(T_i\mid Z_{N_{ij}})-H(Z_i\mid Z_{N_{ij}})
       \le(d_i-1)t-H(Z_i\mid Z_{N_{ij}}).
$$
The equality uses the main recovery; the last step uses the share recovery. Sum the strongest bound for each bundle and apply (3c) to $H(Z,T)\le H(Z)+\sum_i H(T_i\mid Z)$. Conversely each stored main tuple for $\mathcal H$ has $2^{(a-m)t}$ extensions by choosing the shares to XOR to their mains. This proves (3b). $\square$

### 2.3. The circuit construction

Let $M$ be a finite matroid with ground set $E$, rank function $R$, $m=|E|$ and $r=R(E)$. It is **almost entropic** (AE) if $R\in K_m$. Write $d=\mathrm{dist}_\infty(R,K_m)$. Delete loops and coloops. Restriction in one direction and adjoining constants and independent fair bits in the other preserve AE and even $d$. An empty remainder is a known YES. Otherwise $1\le r<m$. A circuit is a minimal dependent set; every element now belongs to a circuit and every circuit has size at least two. A basis is a maximal independent set. For $e$ outside a basis $B$, the unique circuit in $B\cup\{e\}$ is its fundamental circuit.

Create one main coordinate $Z_e$ for each element and one share $T_{e,C}$ for each incidence $e\in C$ of a circuit. Write $T_e$ for the bundle at $e$ and $a=\sum_C |C|$. The receiver for $Z_e$ knows all of $T_e$; the receiver for $T_{e,C}$ knows its siblings and $Z_{C\setminus\{e\}}$. These are all the demands and side sets. Set
$$
 v=m+a,\qquad D=a-m+r,\qquad k=v-D=2m-r,\qquad
 \Delta=\beta(G_M)-k=D-\gamma(G_M).
$$

**Proposition 3 (rank stability).** The finite construction satisfies
$$
 0\le\Delta\le r,\qquad
 \frac{\Delta}{\beta(G_M)+1}\le d\le \frac{\Delta}{2}.        \tag{4}
$$
In particular $\beta(G_M)=k$ if and only if $M$ is AE.

**Proof: extraction.** Let $\mathcal H_M$ demand $e$ from $C\setminus\{e\}$ at every circuit incidence. Then $G_M=U(\mathcal H_M)$ and $\Delta=r-\gamma(\mathcal H_M)$ by (3b). In a uniform storage law for $\mathcal H_M$ divide entropies by the width. A basis of a restriction to $S$ recovers $S$, so $H(Z_S)\le R(S)$. Extend that basis to a full basis: $r-R(S)$ more coordinates recover everything. Thus if $H(Z_E)=r-\delta$ then $R(S)-\delta\le H(Z_S)\le R(S)$ simultaneously. Add $(\delta/2)1_{S\ne\varnothing}$ to the normalized profile. This is addition in $K_m$ of a scaled common independent bit; the distance problem imposes no singleton ceiling. The new profile has sup error at most $\delta/2$. Taking limits gives $2d\le\Delta$, and constants give $\Delta\le r$.

We also need a **finite-block** estimate on the graph with shares. Put the uniform law on any nonempty storage set there and again divide entropies by its width $t$. Choose a basis $B$ and omit one share per element, using its fundamental circuit off $B$ and any incident circuit on $B$. The list of $Z_B$ and all unomitted shares determines the whole tuple: first recover omitted nonbasis shares, then nonbasis mains, then omitted basis shares. Every such list has $D$ entries and the same entropy $D-\delta$, with $\delta\ge0$ now the deficit of the graph storage set. Any $j$ entries have entropy at least $j-\delta$ since the rest contribute at most $D-j$. Any two disjoint sublists have mutual information at most $\delta$. Extending independent sets to bases gives $H(Z_I)\ge |I|-\delta$ for independent $I$.

It matters that the sibling information can be removed. Given $e\in C$, take $f\in C\setminus\{e\}$, extend $C\setminus\{f\}$ to a basis and omit $T_{e,C}$ and $T_{f,C}$; the latter is the fundamental choice. Let $L$ be the list and $U=T_e\setminus\{T_{e,C}\}$. The part of $L$ outside $U$ determines $Z_C$: it contains $Z_{C\setminus\{f\}}$ and the siblings needed to recover $T_{f,C}$ and hence $Z_f$. Also $U,Z_{C\setminus\{e\}}$ determine $Z_e$. Thus
$$
 H(Z_e\mid Z_{C\setminus\{e\}})
 = I(U;Z_e\mid Z_{C\setminus\{e\}})
 \le I(U;Z_C)\le I(U;L\setminus U)\le\delta .                 \tag{5}
$$
For a basis $I$ of the restriction to $S$, each $e\in S\setminus I$ has a circuit in $I\cup\{e\}$. Consequently
$$
 R(S)-\delta\le H(Z_S)\le R(S)+(|S|-R(S))\delta .
$$
This direct finite-block estimate loses a nullity factor in the upper error; (3b) avoids the factor in the asymptotic conclusion.

**Proof: construction.** It remains to bound $\Delta$ from above in terms of $d$. We can use one balanced partition per element, regardless of the number of its circuit incidences.

Suppose $d<1$ and take $d<\xi<1$. By closure and continuity there is a finite rational law within $\xi$ of $R$ on every subset. Its length-$n$ joint type has at least $2^{n(r-\xi-o(1))}$ tuples and each element has at most $2^{n(1+\xi)}$ possible words. For an incidence $(e,C)$ the list of $e$-words given the other circuit words has size at most $2^{2n\xi}$ by the conditional type bound and $R(C)=R(C\setminus\{e\})$.

For each element randomly permute its word alphabet into $L=\lceil2a\,2^{2n\xi}\rceil$ bins of sizes differing by at most one. Two distinct words among $s$ collide with probability at most $(\lceil s/L\rceil-1)/(s-1)\le 1/L$. For a fixed tuple the union bound over all its alternative words at all incidences gives failure probability at most $1/2$. Fix partitions leaving at least half the tuples free of collisions. Freeze the $m$ bin numbers on a largest such class, at a further cost at most $L^m$. Now all circuit dependencies are exact. Each remaining alphabet fits in $t=\lceil n(1-\xi)\rceil$ bits since its size is at most $\lceil 2^{n(1+\xi)}/L\rceil$. The XOR extension and (1) give
$$
 \gamma\ge a-m+\frac{r-(2m+1)\xi}{1-\xi},\qquad
 \Delta\le\frac{(k+1)\xi}{1-\xi}.
$$
Let $\xi\downarrow d$ and rearrange. For $d\ge1$ the left inequality of (4) is automatic. This argument needs neither a finite exact entropy representation nor an effective sequence of approximants. $\square$

## 3. A network with an exact finite-block simulation

For any $G$ and integer $h\ge1$, form $N(G,h)$ as follows.

1. Source $s_j$ has just one outgoing edge to its own splitter $p_j$. Send one edge from $p_j$ to a common encoder and one to terminal $d_i$ exactly when $j\in N_i$.
2. The encoder sends $h$ unit edges to a fan-out vertex, which has no other input. Give it $h$ unit edges to **each** $d_i$. The sole demand at $d_i$ is the message of $s_i$.
3. For a simple graph replace each link in both kinds of parallel bundle by its own two-edge path with a new internal vertex. Forwarding expands a code and composition with the unary maps contracts it.

The sources and terminals are all distinct. With $L=\sum_i|N_i|$ and $p=h(v+1)$, the simple graph has $3v+2+p$ vertices, $2v+L+2p$ edges and longest path length six. The side paths do **not** traverse the central panel. Splitters and fan-out may recode differently on every outgoing edge.

**Theorem 4 (finite simulation and exponent).** Let $P_I^*(l,b)$ and $P_N^*(u,t)$ be the best joint success probabilities for the index problem ($l$ bits per message, $b$ broadcast bits) and this DAG. With $l=\min(u,t)$,
$$
 P_N^*(u,t)=2^{-v(u-l)}P_I^*(l,ht),\qquad
 C_0(N)=C_{\rm av}(N)=\min\{1,h/\beta(G)\}.                    \tag{6}
$$
In fact whenever $u/t\to R_0\ge0$ and $t\to\infty$,
$$
 -\frac1t\log P_N^*(u,t)\longrightarrow
 v[R_0-1]_+ + [\,\beta(G)\min(R_0,1)-h\,]_+.                  \tag{7}
$$

**Proof.** An index sender can broadcast the raw $ht$-bit panel. Each receiver can simulate all downstream maps from this transcript and its direct side paths from the messages it knows. To account for $u>t$, injectively label the range of each first-edge map $F_j$ with $l$ bits. Two winning inputs cannot have the same vector of labels, since all decisions factor through the first edges. On a vector of valid labels, expand to first-edge words and run the same simulation. Apply $F_i$ and the labeling to the terminal's estimate to obtain the index decision. Complete unused inputs arbitrarily. This injects **winning tuples** into winning label tuples; it does not assume uniformity of actual labels. Conversely send $l$-bit prefixes, copy the side information, run any index code of length $ht$, copy the broadcast and guess all discarded suffixes as zero. Exactly one suffix tuple wins per winning prefix tuple. This proves the finite identity.

Put $z=2^{b-vl}A_l$. The fiber bound and $2^b$ independent uniform translates give
$$
 \tfrac12\min(1,z)\le 1-(1-A_l2^{-vl})^{2^b}
 \le P_I^*(l,b)\le\min(1,z).
$$
Indeed encode any covered input by a covering translate, and use $1-e^{-z}\ge z/(1+z)$. This proves (7) by (1), with the $R_0=0$ case following also from $0\le\log A_l\le vl$. In particular the success probability tends exponentially to zero above the claimed rate. Conversely a zero-error $b$-bit index code on $u$-bit messages runs with
$t=\max\{u,\lceil b/h\rceil\}$. Take $b/u\to\beta$ and $u\to\infty$. For a strictly causal unit-delay implementation, pipeline independent zero-error blocks in topological layers and buffer early arrivals; the bounded number of start and flush epochs is negligible. The finite identity concerns the block convention. $\square$

**Two outer bounds.** First, the symmetric cut bound is the minimum of $|\partial^+ S|/|I(S)|$ over cuts with $I(S)=\{i:s_i\in S,\ d_i\notin S\}$ nonempty. For $N(G_M,k)$ it equals one. In each nonempty group of separated indices belonging to one element, order the main first if present, then the shares. Each source after the first has a side path to the preceding terminal, since the latter knows its share. Connect the first source to the last terminal through the encoder using a distinct central lane per group. There are at most $m\le k$ groups. These edge-disjoint paths cross the cut, though they need not connect demanded pairs. A singleton source cut gives equality.

Second, even the outer bound that **first takes the closed entropy cone** and then imposes the network constraints is tight on the symmetric slice of $N(G,h)$. To see this, let $g$ be any such profile with independent sources $X_i$, edge entropies at most one, and zero conditional entropies for the local maps and recoveries. Set $s=\min_i g(X_i)>0$. Given the other sources and the first edge at $i$, the entire computation can be simulated, so independence gives $g(X_i)\le1$. For the panel $U$, $g(U)\le h$ and $g(X_i\mid U,X_{N_i})=0$ by the same simulation. These implications use only chain rules and nonnegativity of conditional mutual information. By (3),
$$
 \sum_i g(X_i)-g(U)\le g(X\mid U)
 \le s\gamma+\sum_i(g(X_i)-s),
$$
so $s\beta\le h$. The $s=0$ case is trivial, and (6) attains the bound in closure. This is a network-specific argument. The sources are not colocated, and no exchange of closure and functional constraints is assumed for general networks [C].

**How much depth is necessary?** Depth counts edges on a longest path. Replace the entire part after the encoder by $h$ relays, each with one input from the encoder and one output to each terminal. This simple depth-four graph preserves even (6)'s finite identity: the relays may copy and a terminal seeing the raw panel can simulate all old downstream functions. In reverse the original fan-out can simulate these relays.

Contract each source's private first edge as well. The graph now has depth three. A terminal's own message, conditional on all others, reaches it only through the source-to-encoder edge, since there is no self-side link. At most $2^t$ values can then be decoded correctly. This gives the rate-one ceiling. Broadcasting the panel simulates all decisions at the original message length; achievability is unchanged, proving the capacity formula again. The cut proof still works: for the upper bound take one source together with its side terminals.

The joint first-edge count for $u>t$ need not survive contraction. On a directed four-cycle take $h=4,t=1,u=2$. Broadcast the four low bits on the panel. Each source sends its high bit on its side edge, and each terminal guesses its own high bit by the one it sees. All four high bits must agree. There are 32 successes among 256 inputs, whereas with private first edges at most 16 inputs succeed.

Both depth thresholds are sharp for deciding saturation at one. At depth at most two in a simple DAG all source-to-own-terminal paths are edge-disjoint, even across sessions. For a given pair each relevant first edge carries at most one unit of its message; counting the paths and routing them suffices. At depth at most three with one exit per source, reject disconnected pairs and set direct pairs aside. Group the remaining sources by the common head of their first edge. At each head list for each user those outgoing edges that can reach its terminal. If a subset of $j$ users lists in total $b<j$ distinct edges, then fixing all other messages leaves at most $2^{bt}$ jointly successful input choices for these users: their decisions factor through the listed edges. Otherwise the bipartite matching criterion assigns distinct exits to the users. Continue each by at most one more edge. The resulting paths are globally edge-disjoint, since first edges are private, assigned edges have distinct tails across groups and a final edge into a terminal cannot be used by another pair. This gives a finite decision procedure.

**Unequal rates and a common helper.** For the original panel let $A(\mathbf u)$ denote the largest storage size with coordinate bit lengths $u_i$. Put
$$
 S_G(\mathbf x)=\lim_t t^{-1}\log A(\lfloor t\mathbf x\rfloor),\qquad
 B_G(\mathbf x)=\sum_i x_i-S_G(\mathbf x),\qquad y_i=\min(x_i,1).
$$
Increasing one length by $b$ increases $\log A$ by between zero and $b$, by freezing the extra bits on a largest class. Products and rounding down give superadditivity in $t$ and hence the limit. The increment bound yields continuity and the same limit for any $\mathbf u/t\to\mathbf x$. In particular $B_G$ is nondecreasing and homogeneous. With $l_i=\min(u_i,t)$ the proof of (6) loses exactly the factor $2^{-\sum_i(u_i-l_i)}$ relative to the index optimum on $\mathbf l$. Thus the joint success exponent is
$$
 E(\mathbf x)=\sum_i[x_i-1]_+ +[B_G(\mathbf y)-h]_+ .          \tag{7a}
$$
In particular both closed regions are $\{\mathbf x\in[0,1]^v:B_G(\mathbf x)\le h\}$. For achievability, the translate cover at these lengths fits after $o(t)$ extra channel uses.

Separately allow a helper seeing all messages to broadcast $\rho t$ bits, rounded down, to the sinks. The exponent becomes $[E(\mathbf x)-\rho]_+$ and both closed regions are $E(\mathbf x)\le\rho$. Indeed fixing any extra transcript leaves an unassisted code successful on all winning inputs with that transcript. Summing gives the exponent converse, even for arbitrary added acyclic links of that total budget. Conversely first spend the helper bits on the discarded suffixes, guessing any that remain, then combine the remaining bits with the panel for a prefix index code. The translate bounds of Theorem 4 give the exponent. The perfect cover needs only $o(t)$ extra bits at the boundary; for $\rho>0$ dilate time to absorb them, and for $\rho=0$ use the unassisted region above. Thus the exact helper price at unit rate is $[\beta-h]_+$, and even arbitrary $o(t)$ extra traffic cannot enlarge either unassisted region on this family.

The closure-first bound is tight for this entire helper region. In any feasible profile write $s_i=g(X_i)$, $z_i=\min(s_i,1)$, let $F_i$ be the first words, $U$ the panel and $J$ the helper word. Then $g(F_i\mid J)\le z_i$, $g(X\mid F,J)=0$, and $g(F_i\mid F_{N_i},U,J)=0$. The conditional profile of $F$ given $(U,J)$ is almost entropic. Its total is at most $S_G(\mathbf z)$: repeat the type proof of (3) with coordinate bin sizes $2^{\lfloor nz_i\rfloor}$, approximating the profile by rational laws. The bin losses and conditional list costs per symbol tend to zero. Thus
$$
 \sum_i s_i-\rho\le g(X\mid J)\le
 \min\left\{\sum_i z_i,\ h+S_G(\mathbf z)\right\},
$$
or $E(\mathbf s)\le\rho$. Conversely normalized code profiles have convergent subsequences by the edge and source bounds; the error-indicator bound forces zero conditional decoding entropies in the limit.

## 4. A two-unicast test with a growing threshold

The following construction uses the butterfly idea of [T]. Rather than treating nearly independent intermediate words as independent messages in a new code, we count the successful pairs with two reciprocal weights.

Create two sources holding messages $A,B$ and two sinks demanding them respectively. Each source has $v$ outgoing unit edges to private splitters, carrying $X_i=X_i(A)$ and $Y_i=Y_i(B)$ respectively. Supply the $X$-splitters, the common encoder and the $h$-lane fan-out as in Section 3. In place of terminal $i$ put a node that additionally receives a link from the $Y_i$ splitter. It emits **one** unit word $W_i$ to a private splitter. Two separate nodes take inputs from that splitter and, respectively, the $Y_i$ and $X_i$ splitters. They emit one unit word each, $P_i$ to the $A$-sink and $Q_i$ to the $B$-sink. There are no other links. Thus for arbitrary recoding, with $U$ the central transcript,
$$
 W_i=f_i(U,X_{N_i},Y_i),\qquad
 P_i=p_i(W_i,Y_i),\qquad Q_i=q_i(W_i,X_i).                    \tag{8}
$$
Here and below a map may ignore inputs. Subdivide parallel bundles as before. Denote the resulting simple DAG by $T(G,h)$.

**Theorem 5 (two sessions).** For either error convention let $C_2$ and $C_{\Sigma,2}$ be the symmetric and sum capacities of $T(G,h)$. With $e=[\beta(G)-h]_+$,
$$
 \frac e4\le v-C_2\le e,\qquad
 \frac e2\le 2v-C_{\Sigma,2}\le e .                           \tag{9}
$$
In particular $C_2=v$ if and only if $C_{\Sigma,2}=2v$ if and only if $\beta\le h$. The two error conventions are not asserted to coincide away from saturation.

**Proof.** In a zero-error $b$-bit index code on $t$-bit messages, fix the first $[b-ht]_+$ broadcast bits to a most frequent value. Source $A$ can choose among at least $2^{vt-[b-ht]_+}$ remaining tuples $X$; unlike the original index messages, these are controlled by a single source. The suffix fits the panel. The other source sends all $vt$ bits as $Y$. At node $i$ recover $X_i$ and send $X_i\oplus Y_i$; the two following nodes subtract their respective side pieces. Taking $b/t\to\beta$ and restricting the larger message for symmetric operation gives both upper bounds on the deficits.

For a fixed code let $\mathcal S$ be the set of jointly successful pairs. Each of $(W,Q)$ and $(X,Q)$ determines a pair in $\mathcal S$: $Q$ gives $B$ and hence $Y$; from $W,Y$ one obtains $P$ and then $A$, and from $X,Y$ one can also compute $W$. For each success form the positive integer
$$
 D(W,Q)=\prod_i\#\{x:q_i(W_i,x)=Q_i\}.
$$
For each fixed $W$ the sum of these multiplicities over **all** $Q$ is $2^{vt}$. Injectivity into $(W,Q)$ gives $\sum_{\mathcal S}D\le2^{2vt}$.

Next fix $(U,Q)$, hence also $Y$. For each $i$ and side context $X_{N_i}$, (8) computes $W_i$. Predict $X_i$ by a uniform preimage of $Q_i$ under $q_i(W_i,\cdot)$, independently across receivers, with an arbitrary prediction on empty lists. Each successful pair in the class has all predictions correct with probability $1/D$. Its $X$ is distinct from the others, and the correctly predicted $X$'s for fixed tables form a storage set. The expected count is at most $A_t(G)$. Summing over the classes and applying the square-sum inequality gives
$$
 \sum_{\mathcal S}D^{-1}\le2^{(h+v)t} A_t(G),\qquad
 |\mathcal S|^2\le2^{(3v+h)t} A_t(G)\le2^{(4v+h-\beta)t}.     \tag{9a}
$$
For independent messages of $u_A,u_B$ bits with success probability $p$, $\log|\mathcal S|=u_A+u_B+\log p$. Each rate is also at most $v$ in the reliable limit by the source cuts. Taking limits proves (9). $\square$

**Sharpness.** Take the graph $D_5$ with $v=5$ and side sets $\varnothing,\varnothing,\{2\},\{1\},\{3\}$ in order. They are acyclic, so $A_t=1$ and $\beta=5$. With $h=1$, use one-bit edges with $A=(a,b,r,d)$ and $B=(i,j,k,l)$ and send
$$
 X=(a,d+r,b,a+r,b),\qquad Y=(i,0,j,k,l)
$$
over the binary field. The panel carries $X_2+X_1+X_4=d$. The five nodes can therefore form $Z=(0,d,r,a,b)$ and send $W=Z+Y$. Take $P=W+Y$ and add $X_i$ to $W_i$ only at positions $2,4,5$ to obtain $Q=(i,r,r+j,r+k,l)$. Both messages are recovered. Thus $C_2=4$, $C_{\Sigma,2}=8$ and both lower bounds on deficits are attained. Over any finite field use $X=(a,d+r,b,a+r,b)$, panel $X_2+X_1-X_4$, $Z_3=X_2-d$, $P=W-Y$ and subtraction on the three active positions of $Q$. Its entries become $(i,-r,r+j,k-r,l)$, again sufficient. At the other extreme, on an edgeless graph, given $B$ the first sink depends on $A$ only through $U$. The upper bounds on both deficits in (9) are then attained.

**A local entropy version.** Under the uniform law on $\mathcal S\ne\varnothing$ put $a=vt-H(A\mid B)$ and $b=vt-H(B)$. The other $v-1$ sink words contribute at most $(v-1)t$ bits, so $H(P_i\mid B)\ge t-a$ and $I(B;Q_i)\ge t-b$. Without any independence after selection,
$$
 \begin{aligned}
 H(X_i\mid U,X_{N_i},B)
 &\le H(X_i\mid W_i,B)\\
 &=H(X_i,W_i)-I(B;X_i,W_i)-H(W_i\mid B)\\
 &\le 2t-I(B;Q_i)-H(P_i\mid B)\le a+b .
 \end{aligned}                                                \tag{10}
$$
Moreover $X,B$ determine $P$ and hence $A$, so $H(X\mid B)\ge vt-a$. Applying (2) with auxiliary $(U,B)$ gives the alternative, generally weaker estimate $t(\beta-h)\le a+v(a+b)$. It identifies the local recovery constraints imposed by the two sinks.

There is a sharp entropy argument as well. Condition on the **entire second transcript** $Q$, not just its decision. Write $H_*=H(A,B)=H(W,Q)=H(X,Q)$ under the success law. The same injections used in (9a) give
$$
 \begin{aligned}
 H(X\mid U,Q)&\ge H_*-(h+v)t,\\
 \sum_i H(X_i\mid U,Q,X_{N_i})
 &\le\sum_i H(X_i\mid W_i,Q_i)\\
 &=\sum_i\{H(X_i,W_i)-H(W_i,Q_i)\}\le 2vt-H_* .
 \end{aligned}
$$
Indeed $Q$ gives $Y$, and $Q_i$ is a function of $(X_i,W_i)$. Substitution in (2) recovers (9a). In the closure-first outer bound the same functional implications hold, with $t=1$ and $H_*$ the sum of the two source entropies by independence. Use (3) with auxiliary $(U,Q)$ and $s=1$. This proves the same sum ceiling $2v-e/2$ even for that outer bound.

For $G_M,h=k$ the ordinary **symmetric** cut bound is $v$ and the cut region permits $(v,v)$. For a cut separating only the first pair, use the paths of Section 3 with all indices, continuing through the $W_i$ and $P_i$ links. For only the second pair, use the $Y_i,W_i,Q_i$ paths. If both pairs are separated, use the $2v$ edge-disjoint cross paths from the $X_i$ splitters through the $Q_i$ nodes and from the $Y_i$ splitters through the $P_i$ nodes. The source cuts give the opposite inequalities. Scaling all edge capacities to $1/v$ gives the fixed target $(1,1)$ by rescaling time. This is **not** the fixed pair $(1,1)$ on unit edges.

### 4.1. An exact value by adding five-track components

For a graph $G$ of order $v$, let $b\ge0$ and $j\ge1$ be integers with $b+3j\ge v$. Write $jD_5$ for disjoint index copies and put
$$
 \widehat T(G,b,j)=T(G\sqcup jD_5,b+5j),\qquad n=v+5j .
$$
There are still just two messages. For either error convention,
$$
 C_{\rm cut}=n,\qquad C_2=n-\tfrac14[\beta(G)-b]_+,\qquad
 C_{\Sigma,2}=2n-\tfrac12[\beta(G)-b]_+.                     \tag{10a}
$$
Here $C_{\rm cut}$ is symmetric. Disjoint index unions add broadcast rates by (1): each projection of a storage set is a storage set, and Cartesian products attain the product of the sizes. Thus (9) proves the converses. Run the full-rate two-message protocol on the $G$ tracks with a zero-error broadcast of rational cost $B\le v$ approaching $\beta(G)$. On each $D_5$ use the one-lane code for fraction $[B-b]_+/(4j)$ of the block and otherwise use five lanes to send all five first-source words. This fraction is at most one. The saving is $[B-b]_+$ lanes at a cost of one quarter as much rate to each message. Repetition clears the denominators and the panel concatenates the broadcasts. For the first cut use $v$ central paths on $G$ and three side paths and two central paths on each $D_5$, possible since $v+2j\le b+5j$. The second and joint cuts work as above. This proves (10a), also fieldwise with the corresponding linear broadcast rate defined in Section 5.2. The sharp entropy argument shows that the closure-first outer bound is tight for both objectives.

### 4.2. Keeping the index network as a separate block

There is a distinction between (8) and putting all the butterflies **after** the inner network [T]. Let $v\ge2$, $r=v-1$, and $d\in\{0,1\}$. The first source supplies $X_1,\ldots,X_r$ and optionally a direct unit word to its sink if $d=1$. The second supplies $Y_1,\ldots,Y_r,X_v$. Feed $X$ into $N(G,h)$, taking one unit output $Z_i$ from each former terminal. Thus $Z_i$ is a function of $(U,X_{N_i})$. For $i\le r$ use (8) with $W_i=f_i(Z_i,Y_i)$; send $Z_v$ directly to the second sink. All branching is after the specified unit links. Write $K=2v-1+d$. For this network,
$$
 \frac{e}{2v}\le K-C_{\Sigma,2}\le \frac{ve}{\beta},\qquad
 \frac{e}{4v}\le v-C_2\le\frac{(v-1)e}{\beta}\quad(d=1),       \tag{10b}
$$
where the sum assertion holds for either $d$. Indeed, operate **all** $X$ tracks at rate approaching $z=\min(1,h/\beta)$ by (6), padding decoded words with zeros for the XORs. The $Y$ tracks and direct path run at unit rate. The resulting pair approaches $(rz+d,r+z)$. The last $X$ track cannot in general be credited at full rate: on an edgeless graph the panel, $Y$ and the direct word determine both messages on success (recover $A$ first), so the sum is at most $h+r+d$.

For the converse use the uniform law on successful pairs and put
$a=(r+d)t-H(A)$, $b=vt-H(B\mid A)$, $L=a+b=Kt-H(A,B)$. Both slacks are nonnegative by the sink cut sizes. Given $A$, the entire second-source output $(Y,X_v)$ recovers $B$. Thus $H(Y_i\mid A,X_v)\ge t-b$. For $i\le r$, $Z_i$ is determined by $(A,X_v)$, and $H(P_i\mid A)\le a$, $I(A;P_i)\ge t-a$ by the first sink. Consequently
$$
 H(P_i\mid Z_i)\le I(Y_i;Z_i,P_i)\le I(Y_i;A,X_v)+H(P_i\mid A)\le L .
$$
Since $Q_i$ uses $(W_i,X_i)$ and $P_i$ uses $(W_i,Y_i)$,
$$
 \begin{aligned}
 H(P_i\mid X_i)&\le I(B;P_i\mid X_i)+t-I(B;Q_i\mid X_i)\\
 &\le vt-H(B\mid X_i,P_i)\le b+H(P_i\mid A).
 \end{aligned}
$$
For the first line, $t\ge H(W_i\mid X_i)\ge I(B;Q_i\mid X_i)+H(P_i\mid B,X_i)$. For the second, $H(B\mid Q_i,X_i)\le rt$ by the remaining second-sink words, and $H(B\mid X_i,P_i)\ge H(B\mid A)-H(P_i\mid A)$. It follows that $H(X_i\mid P_i)\le t+b-I(A;P_i)\le L$, hence $H(X_i\mid Z_i)\le2L$. Finally $I(B;Z_v\mid X_v)\le I(B;A\mid X_v)\le I(B;A)$, so
$H(X_v\mid Z_v)\le t-I(B;Z_v)+I(B;A)\le b$.
The source words together recover both messages; deleting $Y$ and the optional direct word costs at most $(r+d)t$, giving $H(X)\ge vt-L$. Applying (2) with $U$ gives $(\beta-h)t\le L+2rL+b\le2vL$. Taking reliable limits proves (10b). In particular the full pair $(r+d,v)$ is in the closed region exactly when $\beta\le h$. This argument uses the specified index block, not a converse for arbitrary inner networks.

### 4.3. The full two-session region with acyclic padding

We can arrange that **either** source pays for a reduction in panel usage. Fix integers $b,j\ge0$ with $2j\ge v-b$. Let $D$ be the acyclic index graph on $s=1+2j$ positions
$$
 0,L_1,R_1,\ldots,L_j,R_j,
$$
each knowing all earlier positions. Put $n=v+s$, $T^+(G,b,j)=T(G\sqcup D,b+s)$ and $e_b=[\beta(G)-b]_+$. There is no side information between the two components.

**Theorem 5a (region and finite success).** The cut region of $T^+$ is $[0,n]^2$. Its two closed operational regions and its closure-first entropy outer region coincide:
$$
 \mathcal R_0=\mathcal R_{\rm av}=\mathcal R_{\rm out}
   =\{(R_A,R_B)\in[0,n]^2:R_A+R_B\le2n-e_b/2\}.               \tag{10f}
$$
In particular the symmetric deficit is $e_b/4$ and the sum deficit is $e_b/2$. For edge width $t$ and message lengths $u,w$, write
$$
 N=nt,\quad D_t=vt-\log A_t(G),\quad g=\tfrac12[D_t-bt]_+,\qquad
 Z=\max\{0,u-N,w-N,u+w-2N+g\}.
$$
The optimal joint success satisfies
$$
                   2^{-Z-1}\le P^*(u,w;t)\le 2^{-Z}.            \tag{10g}
$$

**Proof.** For the first cut use a central path for each old position, a side path from each padding position to the next and a central path from the last to the first. There are $b+s\ge v+1$ lanes. The second and joint cuts are as in Section 4. The padding storage size is one at every width, by induction. Thus (9a), the individual cuts with the other input fixed and the bound $|\mathcal S|\le 2^{2N}$ give the upper bound in (10g). The sharp entropy proof following (10) gives the same limiting outer region inclusion.

At each bit position the guard $0$ carries two free symbols. Assign each pair one of three roles, fixed by the code. All entries are independent data except that at a pair charged to $A$ set $X_R=X_L$, and at one charged to $B$ set $Y_L=0$. Idle pairs cost two raw panel bits $X_L,X_R$ each. For the entire padding send just one more panel bit
$$
 U_0=X_0+F_1,\qquad F_i=\sum_{k\ge i:\,k\ {\rm charged\ to}\ B}
                      (X_{L_k}+X_{R_k}),\qquad F_{j+1}=0 .
$$
Use binary addition, or any finite field with the signs shown. The left mixer can compute $F_i$ by subtracting $X_0$ and the earlier contributions from $U_0$. Every mixer sends $W=Z'+Y$, and every first arm sends $P=W-Y$. The remaining rules are local:

| Position | $Z'$ | $Q$ |
|---|---|---|
| Guard | $U_0$ | $W_0-X_0$ |
| Idle | $(X_L,X_R)$ | $(W_L-X_L,W_R-X_R)$ |
| Charged to $A$ | $(0,X_L)$ | $(W_L,W_R-X_R)$ |
| Charged to $B$ | $(F_i,X_L)$ | $(W_L,W_R+X_R)$ |

Both sinks see $F_i$ at every left position charged to $B$, since there $Y_L=0$. Across other pairs the suffix sum is unchanged. The first sink obtains $X_0=U_0-F_1$ and, on a $B$ pair, $X_R=F_i-F_{i+1}-X_L$. The second removes $F_1$ from its guard and $F_i-F_{i+1}$ from each such right position. All other free symbols are explicit. Thus activating $r$ of the $jt$ pair-bit positions, with $x$ charged to $A$, uses $st-2r$ padding bits on the panel and costs $x,r-x$ source bits respectively.

On $G$ use all $vt$ symbols at both sources and the mixers of Theorem 5. A broadcast of up to $bt+2r$ bits fits, since the panel concatenates both components' words. For a shortest zero-error broadcast of length $\ell_t\le vt$ choose $r=\lceil[\ell_t-bt]_+/2\rceil\le jt$. By the translate cover, $r/t\to e_b/2$. Varying $x$ from zero to $r$ and restricting message sets attains the whole region in (10f), without needing a finite optimizer for $\beta$.

For (10g), any $r$ gives success at least $1-\exp(-z)$ at lengths $(N-x,N-r+x)$, where $z=2^{bt+2r-D_t}$ by Theorem 4. Shortening either input by restriction can preserve this success on average; extending it by guessing a suffix costs a factor of two per extra bit. Put $a=[N-u]_++[N-w]_+$ and $K=[u-N]_++[w-N]_+$. First assign charges to the unused lengths. The least number of guesses over $0\le x\le r$ is $K+[r-a]_+$, whereas $Z=K+[g-a]_+$. If $g\le a$, take $r=\lceil g\rceil$ and use $z\ge1$. Otherwise choose the nearest integer to $g$, necessarily in $[a,jt]$. The extra exponent over $Z$ is $r-g$, with $z=2^{2(r-g)}\in[1/2,2]$. On this interval $1-\exp(-z)\ge\sqrt z/2$: use $\exp(z)\ge1+z+z^2/2$ and
$$
 4z(1+z/2)^2-(1+z+z^2/2)^2=(2z-1)+2z^2-z^4/4\ge0 .
$$
This proves the lower bound. In particular the limiting success exponent is the maximum in $Z$ with $u,w,N,g$ replaced by $R_A,R_B,n,e_b/2$. $\square$

## 5. What the noiseless reductions decide

### 5.1. Exact saturation and finite solvability

**Theorem 6.** For either error convention it is undecidable whether $C=1$ for the networks $N(G_M,k)$, or whether $C_2=v$ or $C_{\Sigma,2}=2v$ for $T(G_M,k)$. In each test the saturated instances are not c.e. It is also undecidable whether the ordinary symmetric cut bound is tight. The many-session conclusions hold at both reduced depths of Section 3.

**Proof.** Every graph and integer in the construction is computable from the rank table. By (4), (6) and (9),
$$
 M\text{ is AE}\quad\Longleftrightarrow\quad \beta=k
 \quad\Longleftrightarrow\quad C=1
 \quad\Longleftrightarrow\quad C_2=v .
$$
The AE recognition result used here is the matroid case in the proof of [E, Theorem 1, Section 7], not an inference from undecidability on arbitrary integer vectors. An empty remainder can be replaced by the rank-one matroid on two parallel elements, represented by two copies of a fair bit.

For non-enumerability we use more of the proof. By [W, Theorem 2.11] there is a fixed finitely presented torsion-free sofic group with undecidable word problem. Name an input word by a generator, introducing auxiliary products to obtain a symmetric triangular presentation. The construction of [W, Definition 9.15, Theorem 9.16] and [E, Lemma 40, Section 7.2] computes a **finite list** of matroids such that the word is nontrivial exactly when at least one member is AE. The forward direction passes through almost multilinearity; the reverse uses the extension to AE in [E]. Triviality is c.e. by enumerating products of conjugates of relators and their inverses. Enumerability of saturated networks would therefore enumerate nontriviality by parallel runs on the list, deciding the word problem. The cut assertions follow from Sections 3 and 4. $\square$

The same finite-list proof works for the full pairs of Section 4.2 by (10b). In particular it gives the sum test at $2v-1$ without a direct path and the symmetric test at $v$ with one.

**Finite solvability.** Existence of a perfect solution over **some finite alphabet** is a different, c.e. question [F]. At fixed alphabet and length, table search is finite. A rate-one solution over $q\ge2$ letters implies binary saturation: repeat it $n$ times, inject $\lfloor n\log q\rfloor$ bits per source and pack each edge into $\lceil n\log q\rceil$ bits.

For $N(G_M,k)$ and either shallower version a perfect $q$-letter code exists exactly when there is an array $\mathcal Z\subseteq[q]^m$ with
$$
 |\pi_S\mathcal Z|=q^{R(S)}\quad(S\subseteq E).
$$
Indeed the raw panel partitions all $q^v$ inputs into at most $q^k$ storage sets, each of size at most $q^D$ by the determining list of Section 2.3. At equality every such projection onto a determining list is bijective. Independent mains therefore have full support, and (5) with $\delta=0$ makes every circuit recovery exact on the mains. This gives the array. Conversely equal projection sizes on a circuit and on deleting any member imply the required recovery. Split each array entry into shares by addition modulo $q$, giving $q^D$ stored tuples. Translating **only the complementary coordinates** of a determining list tiles the cube: for each list value there is a unique original completion. The $q^k$ tile labels give a perfect broadcast.

Existence of such an array for some $q$ is precisely the entropic representability question of [W, Problem 1.1, Theorem 1.2], hence undecidable even here. A uniform row gives entropies $(\log q)R$. Conversely suppose discrete entropies equal $\lambda R$ for $\lambda>0$. On a circuit of size at least three, write two entries as $X,Y$ and the others as $V$. Each supported triple has mass both $P(x)P(v)$ and $P(y)P(v)$ by independence on proper subsets and exact recovery. All pairs $(x,y)$ occur, forcing uniform letters of common size $2^\lambda$. Elements on no such circuit form separate parallel classes or coloops; replace each class by copies of one fresh uniform letter, independently, using $q=2$ if there is no larger circuit. Restore loops as constants. Independent sets have full support and bases determine the remaining coordinates, as required.

**A promise excluding every finite solution.** Let $M_2,M_3$ be the column matroids of
$$
 (x,y,z,x+y,x+z,y+z,x+y+z)
$$
for three independent columns over the binary and ternary fields. Their circuit graphs have respectively 56 and 69 vertices and 11 lanes each. Write $H=G_{M_2}\sqcup G_{M_3}$. Both component arrays exist over their own fields, so $\beta(H)=22$.

Yet no single $q$ works for both, even nonlinearly. In either array the six common dependent triples make the pair functions $P(x,y),R(x,z),S(y,z)$ Latin squares and the last entry $T$ a Latin function of each pair entry and the remaining singleton: any two entries on a line determine the third and all pairs occur. Fix a reference triple. Label its output zero, each singleton by the output obtained by varying it alone, and each pair entry by the output with the remaining singleton zero. These are bijections. Then $P=T(x,y,0)$, $R=T(x,0,z)$, $S=T(0,y,z)$ and
$$
 T=R(P(x,y),z)=P(R(x,z),y)=P(x,S(y,z)).
$$
Setting $y=0$ gives $R=P$; setting $x=0$ gives $R(y,z)=P(z,y)=S(y,z)$. Thus the common operation is commutative, associative and Latin with identity zero, an abelian group law. The pair map has kernel $(g,-g,-g)$ with $2g=0$. Its image has size $q^2$ in $M_2$ and $q^3$ in $M_3$ by the respective ranks. Thus the first group is killed by two and the second has odd order, incompatible for $q\ge2$. This is an alphabet obstruction of the kind in [A].

There is a sharp distinction even at finite length. For $Q=2^t$, $t\ge1$, the first array works over $Q$ letters by bitwise addition. The second works over every odd number of letters by cyclic addition: the six dependent triples are additive lines and the nonzero basis determinants are $\pm1,\pm2$, hence units. Thus for $Q$ source letters the least common edge alphabet on $H$ is $Q+1$. With $t$ binary edge bits the largest perfect common binary message length is $t-1$. At length $u=t\ge2$ one can instead restrict just the second component to $Q-1$ letters, mapping the extra letter to a representative and decoding only valid letters. The resulting joint success is $(1-2^{-t})^{69}\to1$, without a claim of finite optimality.

Adjoin these components to every input, using $G_M\sqcup H$ and $k+22$ lanes. A perfect code would yield an array for the direct sum and hence both forbidden projections. The cut is still one by the same group argument, and the capacity is $(k+22)/(\beta(G_M)+22)$. The many-session assertions of Theorem 6 therefore persist even with **no perfect common alphabet** promised.

### 5.2. Is vector-linear coding optimal?

Fix a finite field $F$. In a vector-linear code take $u$ and $t$ in field symbols and all encoding maps linear. Write $C_F$ for the resulting supremum, and $C_{\rm lin}=\sup_F C_F$. A code uses **one field throughout**; it may change with blocklength. A linear observation of a uniform vector either determines a given linear demand, in which case a linear decoder suffices, or leaves it uniform on an affine space of positive dimension. In the latter case even arbitrary decoding succeeds with probability at most $1/|F|$. Thus asymptotically vanishing error gives the same linear values as zero error. Unrestricted binary capacity dominates these values by repetition and alphabet packing as in Section 5.1.

Write $\gamma_F$ for the supremum of storage subspace dimension divided by coordinate length, and $\beta_F=v-\gamma_F$. The kernel of any exact linear broadcast is a storage subspace. Conversely the quotient by a storage subspace is a valid broadcast: each local determination on the subspace is linear and extends to the ambient space. Thus $\beta_F$ is the linear broadcast rate. Exposing the panel as in Section 3 gives
$$
 C_F(N(G,h))=\min(1,h/\beta_F(G)).
$$
The bounds in (9) hold fieldwise with $\beta_F$. For the converse use field units in (9a). Given $(U,Q)$, each receiver can select preimages by a linear right inverse on the image of $q_i(0,\cdot)$, extended linearly to its ambient space, applied to $Q_i-q_i(W_i,0)$, plus a uniform independent kernel element. Use one kernel shift per receiver across **all** contexts. The rules are affine in the side coordinates and still predict each successful $X$ with probability $1/D$. The solution set of the rules, if nonempty, is a translate of a linear storage space. Its size is at most $|F|^{t\gamma_F}$. Achievability fixes the excess broadcast symbols to zero, uses their kernel for $X$ and replaces XOR by field addition and subtraction.

We will also use the following local restriction. In the projection of a linear space onto $(X_{N_i},X_i)$, choose a complement to the kernel of deleting $X_i$. Restricting to its inverse image costs exactly the conditional dimension of $X_i$ given $X_{N_i}$ and makes that recovery exact. Intersecting several such restrictions costs at most the sum of these dimensions.

**Theorem 6a (optimality of a class of codes).** Neither equality $C=C_F$ for any prescribed finite field nor $C=C_{\rm lin}$ is c.e., for either unrestricted error convention. This holds with $C=1$ promised for the many-session construction, and with the unrestricted integer capacity supplied for the two-session construction. In either case a one-use binary code attaining that capacity can be supplied.

**Proof, step 1: the hard linear threshold.** On the finite lists of Section 5.1 a trivial word gives $\beta_F(G_M)\ge\beta(G_M)>k$ for every member, with a strict lower bound uniform over fields for that member. For a nontrivial word some member has $\beta_F(G_M)=k$ over any prescribed finite field. We justify the field qualification, since the complex representation in [W, Theorem 9.16] alone would not suffice.

In the existence argument identify generators with the same group image and complete the true triangular relations, an allowed choice in the finite family. Soficity gives finite permutation approximations on any finite set of products, with multiplication error tending to zero in normalized Hamming distance and distinct elements asymptotically separated. Include the prefixes of the required words and of their first $l$ powers. For a nonidentity pair difference or triple product, torsion-freeness makes all these powers nonidentity. For fixed $l$ the fraction of points in cycles of length at most $l$ tends to zero, being bounded by the sum of the fixed-point fractions of those powers. The remaining cycles number at most $n/(l+1)$ on $n$ points. Over every field $\dim\ker(I-P)$ for a permutation matrix is the number of cycles. Thus normalized rank distance from identity tends to one for the nonidentity tests, by increasing $l$, and to zero on relators, where it is bounded by the moved fraction. Multiplication errors likewise tend to zero.

These are the pair and triple hypotheses of [W, Theorem 9.11] over $F$. Pass to a single member of the finite list on a subsequence. Its approximate vector-space representations have projection ranks divided by a common dimension $n$ approaching $R$: an independent sublist loses $o(n)$ rank and each extra element adds $o(n)$ by a fundamental circuit [W, Definitions 9.1 and 9.4]. For a rank error at most $\epsilon n$, embed all coordinate images in $F^t$, $t=\lceil(1+\epsilon)n\rceil$. In each circuit projection, deleting its distinguished member has kernel dimension at most $2\epsilon n$. Restrict to complements as above, losing at most $2a\epsilon n$ dimensions altogether. Extend each remaining main tuple by shares summing to its mains. This gives linear storage dimension at least
$$
 (a-m)t+\big(r-(1+2a)\epsilon\big)n .
$$
Direct sums before rounding and $\epsilon\downarrow0$ give $\gamma_F=D$. No true generator identifications have to be found by the algorithm.

**Step 2: an operation on storage.** For $p\ge1$ form $P_p(G)$ with coordinates $X_i,D_{ij},T_{ij}$, $1\le i\le v$, $1\le j\le p$, and put $T_{i0}=X_i$. Let $T^*=(T_{ip})_i$. The side sets for the three kinds of demands are respectively
$$
 T^*_{N_i},\qquad (T_{ij},D_{-i,j}),\qquad (T_{i,j-1},D_{ij}),
$$
where $-i$ means all rows other than $i$. Then
$$
 \gamma(P_p(G))=vp+[\gamma(G)-p]_+.                           \tag{10c}
$$
This holds also with $\gamma_F$ on both sides. For the two lower bounds, store $D$ freely, $T=D,X=0$; or store $X$ according to $G$, copy $X_i$ down its row, and make the entries of each $D$ column free subject to zero sum.

For the upper bound use a uniform storage tuple and let $s=\max_i H(T_{ip}\mid D)$, attained at row $i$. Given $D$, the final row entries collectively determine $X$ and conversely. Each $T_{kp}$ is recovered from its neighbors given $D$. Thus $H(X\mid D)\le s\gamma(G)$ by (3a). In the linear case, compress the images in the fiber $D=0$ to their largest dimension to get the same bound with $\gamma_F$. Reveal all $D$ outside row $i$, then its entries in order. At step $j$ let $L_j$ be the entries already revealed. The local rule gives
$$
 H(D_{ij}\mid L_j)=I(D_{ij};T_{ij}\mid L_j)
       \le t-H(T_{ij}\mid D)\le t-s .
$$
The last inequality uses the later gates in row $i$. Thus total entropy is at most $vpt+(\gamma(G)-p)s$. Use $0\le s\le t$. This charges a loss on the independent positions of $D$, not on repeated copies of a common symbol.

**Step 3: a fixed graph with known linear cost.** Take the rank-three matroids of the columns
$$
 A,B,C,W,X,Y,Z=e_1,e_2,e_3,e_1+e_2,e_1+e_3,e_2+e_3,e_1+e_2+e_3
$$
over the binary and ternary fields, respectively. The circuit graphs have $(v,D)=(56,45),(69,58)$, respectively, and $\gamma=D$ by the displayed representations. The triples $WAB,XAC,YBC,AZY,BZX,CZW$ are circuits in both. The triple $WXY$ is a circuit in the binary matroid and independent in the ternary one. We show
$$
 \gamma_F\le D-1/96                                          \tag{10d}
$$
for the first graph in odd characteristic and for the second in characteristic two.

For a linear storage space of dimension $Dt-\delta$, impose the six main recoveries of the first letter from the last two in the six triples, and in the binary matroid also $W$ from $XY$. By (5) in field units and the complement argument each costs at most $\delta$ dimensions. Project to $ABC$ in the first case and $WXY$ in the second and take a linear section. The independent-set estimate of Proposition 3 leaves dimension at least $3t-8\delta$. In either case $ABC$ is injective on this section since it determines $WXY$.

In the $ABC$ image keep the product of its intersections with the three axes. Each has dimension at least $t-8\delta$. The three axis maps into $Z$ are injective: for example on the first axis $Y=0$ and $A$ is recovered from $ZY$. Their images intersect in a space $L$ of dimension $\ell\ge t-24\delta$. Identify the restricted axes with $L$ by those maps, so $Z=a+b+c$. If $W(a,b)=0$, take $c=-a-b$; recovery from $ZW$ forces $c=0$. Hence $a+b$ is a linear function of $W$, onto $L$. Similarly $a+c$ and $b+c$ are functions of $X,Y$, respectively. On zero-sum pairs each of the three pair maps therefore has rank at most $t-\ell$. The common kernel of the maps $v\mapsto W(v,-v),X(v,-v),Y(v,-v)$ in $L$ has dimension at least $4\ell-3t\ge t-96\delta$. On the cube of this kernel each pair variable is an injective image of its pair sum. In odd characteristic the three sums determine all three inputs and vary independently, contradicting $W$ from $XY$ on a nonzero kernel. In characteristic two the diagonal maps to zero, contradicting injectivity of $WXY$ on the second section. Thus $t\le96\delta$, proving (10d).

Disjoint unions add storage exponents and broadcast costs, by projection and products with synchronized lengths. The complete two-way join $\vee$ takes the maximum of the broadcast costs: fix the other part for a lower bound, or add padded broadcasts since each part knows the other. Both rules hold field by field. For $H$ the disjoint union of 96 copies of the **pair** above, $N=|V(H)|=12000$, $\gamma(H)=9888$ and $\gamma_F(H)\le9887$ for every $F$. By (10c), $P=P_{9887}(H)$ satisfies, with $B_*=9888N$,
$$
 \beta(P)=B_*-1,\qquad \beta_F(P)=B_* \quad\text{for every }F .
$$

**Step 4: make the unrestricted optimum known.** Write $E_b$ for the edgeless graph on $b$ vertices, $aP$ for $a$ disjoint copies, and set
$$
 l=v-k,\qquad b=k+lB_*,\qquad J=(G_M\sqcup lP)\vee E_b .
$$
Since $\beta(G_M)\le v$ and $\beta_F(G_M)\ge k$,
$$
 \beta(J)=b,\qquad \beta_F(J)=b+\beta_F(G_M)-k .
$$
Consequently $N(J,b)$ always has capacity one and $T(J,b)$ always has capacity $|V(J)|$. By the field versions of (6) and (9), equality of linear and unrestricted suprema would semidecide nonidentity on the finite lists if it were c.e. This holds for one prescribed field and for optimization over fields, since the negative instances have a field-independent strict excess. No field infimum has been interchanged with addition.

For the stronger promise take $l=2(v-k)$ instead, leaving both identities valid. Find once by exhaustive search a binary zero-error code of width $t_0$ on $P$ costing at most $(B_*-1/2)t_0$ bits. It exists by Step 3. Sending $G_M$ uncoded and using these fixed codes costs at most $(v+l(B_*-1/2))t_0=bt_0$ bits. Add the raw edgeless part by the join rule. Now replace each vertex by $t_0$ clones, mutually uninformed within the group, each seeing all clones of the former neighbors. Use $bt_0$ lanes. Grouping clones gives a code on $J$ at a multiple of $t_0$, and conversely; repetition removes this divisibility restriction. Hence $\beta$ and every $\beta_F$ scale by $t_0$, while the specified code becomes a one-bit-per-clone broadcast implementation in one use of the network. The XOR mixers give a one-use optimum for the two-session version as well. The undecidable comparison is still with a **supremum** of linear rates. $\square$

**A sparse exact-threshold corollary.** Even for simple unit DAGs with leaf terminals, all internal vertices of total degree three and logarithmic depth, there is no c.e. test accepting binary vector-linear capacity one and rejecting closure-first outer value strictly below one. This holds on the promise of no perfect common-alphabet solution, with both ordinary and ordering-cut bounds one and any prescribed rational routing rate strictly between zero and one.

For $v,h\ge2$ implement each source splitter by a balanced binary fork tree, with one port per lane and per outgoing side link. In each lane a balanced $v$-input merge tree feeds a $v$-output fork tree through a single panel edge. A terminal merge tree collects its lane and side ports and has one exit to the terminal. Use distinct trees and single links between ports. The raw panel converse of Section 3, including the entropy outer estimate, still applies. Conversely every binary vector-linear broadcast fitting the budgets can be implemented: apply separate linear transforms on the last fork ports, sum at each merge, and use the same method for each decoder. Partial sums need only one word. Thus
$$
 \min(1,h/\beta_{\mathbb F_2})=C_{\mathbb F_2}
 \le C_0\le C_{\rm av}\le C_{\rm out}\le \min(1,h/\beta).
$$
There is no claim that a binary merge tree can compute every nonlinear map.

An ordering cut deletes edges $F$ so that on a nonempty set $I$ of sessions the residual relation $j\to i$ if $s_j$ reaches $d_i$ is acyclic, including no loops. The rate bound is $|F|/|I|$: fix the other messages and deleted words, and recover successful messages successively in topological order. If $\mu$ is the largest order of an acyclic induced index subgraph, the best bound here is $\min(1,h/\mu)$. Delete a source exit or the entire panel for the two upper estimates. Conversely charge each deleted source-tree edge, feeder or side link to its source, each terminal port or tree edge to its terminal, and the rest to their lane. If $b>0$ sessions of $I$ remain uncharged, they retain all mutual side paths so $b\le\mu$, and all lanes must be charged to prevent loops. Thus $|F|\ge |I|-b+h$; when $b=0$, $|F|\ge|I|$. This proves the formula.

On $G_M$, $\mu=k$. The complement of a determining list is acyclic by its recovery order. Conversely for known coordinates $S$ use the potential, with $d_e=|T_e|$,
$$
 \sum_e\min(|S\cap T_e|,d_e-1)+
 R(\{e:Z_e\in S\text{ or }T_e\subseteq S\}).
$$
It goes from zero to $D$, increases by at most one per added coordinate and does not increase for local recoveries. For a recovered share the siblings saturate the first term and the other circuit elements span its element. The complement of any acyclic set recovers everything, so has size at least $D$. At $h=k$ the ordering bound is therefore one, as is the ordinary cut bound since deleting a cut boundary destroys all reachability between its separated sources and terminals.

Every demanded path needs a lane. Routing achieves $\min(1,h/v)$ by sending $1/\max(v,h)$ per user per lane. To prescribe $a/b\in(0,1)$, choose $n$ large and adjoin $an-k-1$ isolated index vertices and a disjoint complete bidirected clique of $(b-a)n-(v-k)+1$ vertices. Take $an$ lanes for the $bn$ users. Each isolate and the entire clique cost one each in $\mu,\beta,\beta_{\mathbb F_2}$, so all three excesses over the panel width are unchanged.

Apply this construction to the finite lists of Theorem 6a, Step 1. A trivial word gives $C_{\rm out}<1$ on every output, hence no finite solution. For a nontrivial word some output has $C_{\mathbb F_2}=1$. Run the putative test on all outputs **in parallel with finite-solution search**. The latter catches any linear-positive member outside the promise. Neither search can accept a trivial word. This would enumerate nontriviality, a contradiction. In particular either unrestricted saturation test is not c.e. even on the promise.

### 5.3. Routing and the direction of comparison

Routing means fractional path flow with no coding. In $N(G,h)$ every path for a demanded pair uses the panel, so $C_{\rm rout}=\min(1,h/v)$. For $h<v$ routing is optimal exactly when $G$ is acyclic: a directed cycle stores one free common coordinate, whereas successive removal of vertices with no remaining neighbors fixes every coordinate in an acyclic instance.

There is a different DAG $R(G,p)$, $p\ge1$, with the exact formula
$$
 C_{\rm rout}=1,\qquad C_0=C_{\rm av}
     =1+\frac{[\gamma(G)-p]_+}{v+p}.                          \tag{10e}
$$
Use separate source-sink pairs for $X_i$ and $D_{ij}$ of Step 2. Every source can send two units to a common encoder. It broadcasts a $v$-unit transcript $B$ via a fan-out to all sinks. There is no unit restriction on the aggregate output of a source. Separately, a gate with a single unit output $T_{ij}$ receives $D_{ij}$ and $T_{i,j-1}$, starting with $X_i$. A splitter sends its output to the next gate if any and to the $D_{ij}$ sink. Send $T_{ip}$ to the $X_k$ sinks with $i\in N_k$. Supply each $D_{ij}$ sink also from the other $D$ sources in its column. Each direct source link in this description has two units. No gate feeds the central encoder. Subdivide all bundles privately.

Routing sends $X$ centrally and $D$ through their own gates; no $X_i$ can reach its own sink except through the panel. For a coding rate above one, pass the first $t$ bits of each $X_i$ down its row. Broadcast an index code on these parts, the $v(u-t)$ extra bits, and the $p$ column sums of $D$ of length $u$. The load is $(\beta+o(1))t+v(u-t)+pu$. Fitting it into $vt$ approaches the second branch of (10e) from below; $u/t<2$ suffices.

Conversely in a reliable code all message lengths are $O(t)$ by the finite source cuts, so local decoding losses are $o(t)$. Give all decoders the raw panel and their full indicated side data. With $s=\max_i H(T_{ip}\mid B,D)$ the chain argument of Step 2 conditioned also on $B$ gives
$$
 H(D\mid B)\le (v-1)pu+p(t-s)+o(t),\qquad
 H(X\mid B,D)\le\gamma(G)s+o(t).
$$
Indeed the final coordinates have the $G$ recoveries up to $o(t)$ given $B,D$, since each $X_i$ can be decoded from $B,T^*_{N_i}$ and its row recomputed with $D$. Also $H(X\mid B,D,T^*)=o(t)$, so (3a) applies. All messages are independent. Subtracting these bounds from their joint entropy gives
$$
 vt\ge H(B)\ge(v+p)u-pt+(p-\gamma(G))s-o(t).
$$
This proves (10e); the fiber argument of Step 2 proves its fieldwise analogue.

For rational $0<q<v$ take $d$ disjoint copies of $G$ with $p=d(v-q)$ a positive integer. Routing equality in (10e) is exactly $\beta(G)\ge q$. Conversely this same comparison decides equality on the marked family; the endpoints use $1\le\beta\le v$ and the acyclicity test. Strict improvement $\beta<q$ has a finite-code enumeration. Thus even a semidecision of routing equality on every such DAG would decide these comparisons, hence compute $\beta$ by bisection. Theorem 6 uses $\beta\le k$ **given** $\beta\ge k$, not the comparison just obtained. An undecidable positive-gap promise for the former would suffice by taking a midpoint, but it has not been obtained here.

**Theorem 6b (entropy inequalities and routing).** The following decision problems are many-one equivalent: routing optimality on the marked family $R(G,p)$; $\beta(G)\ge q$ for rational $q$; and validity on all finite joint laws of $\max_{1\le l\le b} L_l(h)\ge0$ for homogeneous rational linear forms in subset entropies. Even $b=1$ suffices, allowing extra variables. There are **no hypotheses on the law**. This is not a reduction from validity subject to exact independence or other equalities.

**Proof.** By (3c) and uniform laws on storage sets, $\gamma(G)\le p$ for $p\ge0$ is equivalent to
$$
 H(Z)-\sum_i H(Z_i\mid Z_{N_i})\le p\max_i H(Z_i)
$$
on all finite laws, a maximum-of-forms inequality [I]. Use $p=v-q$ for $\beta\ge q$ in range; outside it use fixed true or false instances.

For the reduction to one form negate the $L_l$ and clear denominators. A counterexample requires simultaneous strict positivity of
$$
 \Lambda_l(h)=k h(V)-\sum_j h(A_{lj}\mid S_{lj}),
 \qquad A_{lj}\cap S_{lj}=\varnothing ,
$$
where $V$ is the whole variable set. Indeed replace a positive copy of $h(S)$ by $h(V)-h(V\setminus S\mid S)$, subtract negative copies as costs with empty conditioning and pad by $h(V)-h(V)$ to a common $k\ge1$. Introduce a common variable $Y$, strings $R_l=(R_{lj})_j$ and variables $P_{lj}$. Put
$$
 \begin{aligned}
 L={}&H(Y)+\sum_l\left[\sum_j H(R_{lj})-H(R_l)+H(R_l\mid Y)\right]\\
 &+\sum_{lj}\big[I(A_{lj};P_{lj}\mid S_{lj})
                  +H(A_{lj}\mid S_{lj},P_{lj},R_{lj})\big],
 \end{aligned}
$$
using a set index for its random tuple. All penalties are nonnegative. The first term and row $l$'s bracket cover $\sum_j H(R_{lj})$; the chain rule gives $H(A\mid S)\le I(A;P\mid S)+H(R)+H(A\mid S,P,R)$. Thus $kH(V)>L$ implies every required strict inequality.

Conversely take a rational simultaneous witness and draw uniformly from its length-$n$ joint type. Let $O_{lj}$ be the conditional ordinal of $A_{lj}$ given $S_{lj}$, using $b_{lj}=\lceil n h(A_{lj}\mid S_{lj})\rceil$ bits for the original law $h$. Take $Y$ independent uniform of length $\max_l\sum_j b_{lj}$. Give the $R_{lj}$ disjoint substrings of those lengths **within each row**, reusing bits between rows, and put $P_{lj}=R_{lj}\oplus O_{lj}$. The brackets and the last line vanish. The joint type entropy is $nh(V)-o(n)$, so $kH(V)>L$ for large $n$. Strictness justifies rational approximation at the start.

Finally take a single integer form $\Lambda=k h(V)-\sum_{j=1}^m h(A_j\mid S_j)$ as above, adding a zero cost if necessary so $m\ge1$. Its normalized support is
$$
 M(\Lambda)=\max\{\Lambda(h): h\in K_{|V|},\ h(V)\le1\}.
$$
The set is compact by monotonicity, and $M\ge0$ vanishes precisely when $\Lambda\le0$ is valid, by conicity and continuity. We realize **this value**, not only its sign. Use $k$ rows of groupcast coordinates $X_r=(X_{ri})_{i\in V},J_r,(U_{rj},D_{rj})_{j=1}^m$, with recoveries
$$
 \begin{array}{ll}
 J_r\leftarrow X_r,\quad X_{ri}\leftarrow J_r, &
 U_{rj}\leftarrow(X_r,D_{rj}),\\
 D_{rj}\leftarrow(U_{rj},D_{-r,j}), &
 X_{ri}\leftarrow(U_{rj},X_{r,S_j})\quad(i\in A_j).
 \end{array}
$$
For a width-$t$ storage law set $h_r(S)=H(X_{r,S}\mid D)/t$. Then $h_r\in K_{|V|}$, $h_r(V)\le1$ by $J_r$, and $t h_r(A_j\mid S_j)\le H(U_{rj}\mid D)$. In each column choose a row maximizing this last entropy. Reveal all unchosen $D$ entries, then the chosen ones in order. As in (10c), each chosen entry costs at most $t-\max_r H(U_{rj}\mid D)$. The helpers are determined by $X,D$. The normalized total storage entropy is bounded by
$$
 km+\sum_r h_r(V)-\sum_j\max_r h_r(A_j\mid S_j)
 \le km+k^{-1}\sum_r\Lambda(h_r)\le km+M(\Lambda).
$$
Conversely approximate a maximizing profile within $\epsilon$ by a rational law $g$. Each row independently ranges over its full joint type at length $n$, with $J_r$ its ordinal and $t=\lceil n(1+\epsilon)\rceil$. In column $j$ require zero sum of the $D$ prefixes of length $b_j=\lceil n g(A_j\mid S_j)\rceil\le t$. Store in $U_{rj}$ the conditional ordinal for $A_j$ given $S_j$ followed by the remaining suffix of $D_{rj}$. Every recovery holds. The $D$ entries contribute $kmt-\sum_j b_j$ free bits and the rows contribute at least $kn(g(V)-o(1))$. Take $n$ large and $\epsilon\downarrow0$ to attain the bound in closure.

Apply (3b) to get a graph $G_\Lambda$ on $v$ vertices. With $p=km+\sum_i(d_i-1)$ from that conversion, $\gamma(G_\Lambda)=p+M(\Lambda)$. Equation (10e) gives
$$
 C(R(G_\Lambda,p))=1+M(\Lambda)/(v+p).
$$
All instance data are effective without computing the support. This finishes the reductions. $\square$

### 5.4. Distances, numerical precision and powers

On the circuit family $C=k/\beta$, and (4) yields
$$
 \frac{2d}{k+2d}\le 1-C=\frac{\Delta}{k+\Delta}
 \le \min\left\{\frac{r}{2m},\ (1+1/k)d\right\}.              \tag{11}
$$
There is no total computable positive rational $g(M)$ such that **all** negative instances satisfy $1-C\ge g(M)$. Otherwise one could enumerate finite zero-error codes until their rate exceeded $1-g(M)/2$, semideciding saturation. The same argument applies to $v-C_2$ and, via (11), to a proposed lower bound for $d$ on all negative instances. This does not preclude a different promise family with an effective gap.

Nor does it disprove numerical computability. For example, set $x_e=1$ if machine $e$ never halts and $x_e=1-2^{-j}$ if it first halts at step $j\ge1$. Simulation for $n$ steps computes $x_e$ to error $2^{-n}$ although equality to one is undecidable.

**Exact distance, on a different graph.** For any integer table $f$ on subsets of a nonempty finite set $E$, with $f(\varnothing)=0$, let $d_f=\mathrm{dist}_\infty(f,K_{|E|})$. One can construct a graph $G$ on $v$ vertices and an integer $b\ge1$ with
$$
 \beta(G)=b+d_f,\qquad C(N(G,b))=\frac b{b+d_f},\qquad
 6v-C_2(\widehat T(G,b,v))=d_f/4.                             \tag{11'}
$$
Both symmetric cut bounds are attained when $d_f=0$ and are respectively one and $6v$ irrespective of $f$. No distance estimate is an input.

To see this, use the box $K_V^\Box=\{h\in K_{|V|}: h(i)\le1\ (i\in V)\}$. For any nonempty finite list of integer linear forms we will realize
$M=\max_{h\in K_V^\Box}\min_l\Lambda_l(h)$. As in Theorem 6b, write each form as $kh(V)-\sum_j h(i_{lj}\mid S_{lj})$, separating singleton costs by the chain rule. Pad to the same arbitrarily large $k$; let $m\ge1$ count all columns $(l,j)$ together.

Use the $k$ storage rows of Theorem 6b with two changes. Replace $J_r$ by one duplicate of each $X_{ri}$ with mutual recovery. In recovering $D_{rlj}$ give the decoder, besides its helper and the other entries of its column, **all** $D$ entries from groups $l'\ne l$, but no other columns of its own group. To bound the entropy, fix $l$ and reveal the outside entries first. Inside that group apply the column charge of Theorem 6b. The normalized storage entropy is at most
$$
 km+\sum_r h_r(V)-\sum_j\max_r h_r(i_{lj}\mid S_{lj})
 \le km+\Lambda_l(\bar h),\qquad
 \bar h=k^{-1}\sum_r h_r\in K_V^\Box.
$$
The conditional row profiles $h_r(S)=H(X_{r,S}\mid D)/t$ are the same for every group. Take the minimum.

Conversely approximate an optimizer within $\epsilon$ by a finite rational law $g$. Use independent joint-type rows at width $t=\lceil n(1+\epsilon)\rceil$, duplicating the individual labels. The conditional ordinals of lengths $b_{lj}=\lceil n g(i_{lj}\mid S_{lj})\rceil$ fit by the singleton ceilings. Put each ordinal and the unused suffix of $D_{rlj}$ in its helper. For each row and group concatenate the prefixes of $D$ of these lengths and right-pad with zeros to $B=\max_l\sum_j b_{lj}$. Require the XOR of **all** concatenations to be zero. This costs exactly $B$ bits since one longest string supplies a free position in each check. In the interval of a missing prefix, the only terms from the same group are in its own column; all outside terms are known. Thus every prefix is recovered. The $D$ entries contribute $kmt-B$ free bits. Passing to the limit attains $km+M$. There are $w=2k(|V|+m)$ groupcast positions and $s=km$ additional demands, so (3b) yields
$$
 \gamma(G)=p+M,\qquad p=km+s,\qquad v=2w+s .
$$

Take $R=\max\{1,\|f\|_\infty+\max_i[f(\{i\})]_+\}$ and add a variable $Z$ to $E$, writing $z=h(Z)$. Use both forms $Rz\pm(Rh(S)-f(S)z)$ for each $S\subseteq E$. Their minimum is at most $(R-d_f)z\le R-d_f$, by conicity for $z>0$ and directly for $z=0$. Equality is obtained by dividing a nearest profile by $R$ and adding an independent fair bit $Z$. Such a profile exists by closedness in finite dimension, and its singleton at $i$ is at most $f(\{i\})+d_f\le R$, since $d_f\le\|f\|_\infty$. Thus $M=R-d_f$. Choose $k\ge R$. Then $b=v-p-R=2w-km-R\ge w$, enough central lanes for the $w$ groups in the cut argument of Section 3. Equations (1), (6) and (10a) prove (11'). Replacing every edge of the last network by four private unit paths realizes symmetric cut $24v$ and capacity $24v-d_f$, by the scaling argument below. In (10e), price $p+R-q$ gives routing equality exactly for $d_f\ge q$, $0\le q\le R$ integral. Rational comparisons follow by clearing denominators.

**The same network over a field.** Let $K_{E,F}$ be the closure of profiles $S\mapsto\dim(\pi_S L)/n$ of subspaces over a fixed finite field $F$, with arbitrary finite coordinate dimensions and positive integers $n$. Direct sums and rescaling give a closed convex cone. With $d_{f,F}$ the distance to this cone, the very same four-lane network has $C_F=24v-d_{f,F}$. Indeed the upper proof uses projections of the fiber $D=0$. For the lower proof replace the type by a subspace approximation, repeating to enlarge $n$. A conditional ordinal becomes a linear measurement injective on the coordinate image with side coordinates zero, extended linearly to the ambient space. Its length is the conditional dimension. Use field addition in the pooled check.

For clarity, (3b) holds fieldwise too. In (3c) take a linear space of mains and let $b_i$ be the largest conditional dimension among the requests for $i$. On $a'$ direct copies choose independent random linear maps at $i$ with $a'b_i+c$ outputs. For each request the differences with side coordinates zero have dimension at most $a'b_i$ at $i$. The chance that some nonzero such difference is killed is at most $\sum_i d_i |F|^{-c}<1$ for fixed large $c$. Restrict the space to the kernels at all coordinates, losing at most $\sum_i(a'b_i+c)$ dimensions and making every recovery exact. Divide by $a'$ and take limits. This gives (3c) in field units; the bundle proof is unchanged. In particular the linear-optimality gap on the constructed network is $\inf_F d_{f,F}-d_f$, not a lower bound on $d_f$.

**Residuals and a finite disjunction.** For a finite system of homogeneous integer linear constraints $L_l(h)\ge0$ include $L_0=0$ and let $\rho$ be the minimum of $\max_l(-L_l(h))$ over $h\in K_{|V|}$ with $h(V)=1$, where $V$ is nonempty. Take an integer $R\ge1$ at least the largest sum of absolute coefficients. Apply pooled parity to the forms $Rh(V)+L_l(h)$, keeping the joint ordinal of Theorem 6b instead of the duplicates. Now $h(V)\le1$ and the max-min value is $R-\rho$ by scaling, since $\rho\le R$. Here $w=k(|V|+1+2m)$; the same counts give (11') with $\rho$ in place of $d_f$.

In fact **one** graph realizes the minimum residual of any nonempty finite list. Relabel the variable sets $V_i$, $1\le i\le a$, to be disjoint, take $V=\bigcup_i V_i$ and a common bound $R$. In the singleton box on $V$ and fresh variables $Z,Y_1,\ldots,Y_a$, put $z=h(Z)$, $y_i=Rh(Y_i)$ and
$$
 E=\max\{0,R(z-h(V)),\max_{i,l}(-L_{il}(h|_{V_i})-y_i)\}.
$$
The functional $Rz-\sum_i y_i-(a+1)E$ is a minimum of integer linear forms. Its maximum is $R-\min_i\rho_i$. Indeed, $y_i+E\ge\rho_i h(V_i)$ by normalization, also when $h(V_i)=0$. The last copy of $E$ pays at least $R[z-h(V)]_+$. Subadditivity and $\min_i\rho_i\le R$ give
$$
 \sum_i y_i+(a+1)E\ \ge\ \sum_i\rho_i h(V_i)+R[z-h(V)]_+
 \ \ge\ z\min_i\rho_i .
$$
For equality put a minimizing normalized profile on just one best block, take $z=1$ and $y_i=\rho_i$ there, and make all other blocks and costs zero. Independent scaled bits realize the auxiliary entropies in the closed cone; $E=0$. The same proof works in each closed linear rank cone.

With $k\ge R$ as above this gives $\beta(G)=b+\min_i\rho_i$. In particular, replacing every edge of $T^+(G,b,j)$ by four private unit paths gives a two-session symmetric cut deficit **exactly** $\min_i\rho_i$, by (10f) and the scaling below. Saturation means that at least one system has a normalized solution in the closed cone. Even an AE test fits this formulation: for a positive-rank table impose $R(E)h(S)=R(S)h(E)$ for every $S$, using both signs. Compactness makes each infeasible residual positive; it gives no algorithm for bounding it away from zero on an undecidable family.

**The reverse oracle.** Conversely a distance oracle computes every $\beta$. By (3c) and storage laws,
$$
 \gamma(G)=\max_{h\in K_{[v]}^\Box} P(h),\qquad
 P(h)=h([v])-\sum_i h(i\mid N_i).
$$
Take a rational grid of mesh $\epsilon=1/j$ in the cube $[0,v]^{2^v-1}$ with singletons at most one. Estimate distances within $\epsilon$ by clearing denominators; retain estimates at most $2\epsilon$. Rounding down an optimizer gives a retained point. Every survivor is within $3\epsilon$ of a cone profile with singletons at most $1+3\epsilon$. Since $P$ is $(1+2v)$-Lipschitz and $\gamma\le v$, the maximum retained value differs from $\gamma$ by at most $(3+9v)\epsilon$. The same argument applies over a fixed field. This oracle equivalence does not require any recognition theorem.

**Theorem 7 (fixed-gap criterion).** Fix rationals $q>1$ and $g>0$. The following statements are equivalent, with either error convention:

1. Non-AE finite matroids are c.e.
2. Capacity is uniformly numerically computable on the marked family $N(G,h)$, whose input supplies $G,h$.
3. On that family one can decide the promise $C=1$ versus $C\le 1/q$.
4. On $T(G,h)$ one can decide $C_2=v$ versus $C_2\le v-g$. Equivalently, one can decide $C_{\Sigma,2}=2v$ versus $C_{\Sigma,2}\le2v-g$.
5. On $\widehat T(G,b,j)$ one can approximate the symmetric (or sum) capacity to any one fixed positive additive accuracy. The equivalent assertion holds on $T^+(G,b,j)$.

**Proof.** The closure-system theorem [K, Theorem 10.3] equates statement 1 with uniform approximation of the growth exponents of all finite closure systems. We use this equivalence, **not** the truth of its Conjecture 10.2. Here take the intersection-closed family of sets $S\subseteq[v]$ such that $N_i\subseteq S$ implies $i\in S$. A family of tuples is a storage set exactly when every pair's agreement set belongs to this family. Thus the extremal cardinality on alphabet $2^t$ is $A_t$. Its exponent is $\gamma$ by (1), taking the powers-of-two subsequence of the closure-system limit. Hence 1 implies 2 by (6), and 2 implies 3 by approximating strictly within half the promised separation.

For the reverse, in the lexicographic product $G\circ H$ replace every vertex of $G$ by a copy of $H$. A receiver knows its inner neighbors and every coordinate of each outer neighboring copy. The product rule [P, (7)] is
$$
 \beta(G\circ H)=\beta(G)\beta(H).
$$
For clarity, composition of zero-error codes gives the upper bound: repeat the inner code enough times that its broadcasts pack into whole outer message blocks. For the lower bound take any width-$t$ product storage set. If $H$ has $w$ vertices, a whole inner tuple is one of $N=2^{wt}$ letters. Given the outer neighbors, the list of possible letters at a position has size at most $A_t(H)$, by inner recovery. Independently restrict each of the $v$ outer alphabets to a uniform subset of size $2^s$, with $s=\lfloor\log(N/(2vA_t(H)))\rfloor$ for large $t$. Conditional on a tuple surviving, the chance of another retained letter on any of its lists is at most $v A_t(H)2^s/N\le1/2$. Keep the surviving tuples without competitors. After relabeling these form a width-$s$ storage set for $G$. Hence
$$
 A_s(G)\ge \tfrac12(2^s/N)^v A_t(G\circ H).
$$
Use $s/t\to\beta(H)$ in (1) to obtain the opposite bound.

Now run the promised test in parallel for $N(G_M^{\circ j},k^j)$, $j\ge1$. Their capacities are $(k/\beta)^j$. Even the cut bound remains one: group the indices by their $j$ underlying elements. Within each group order the indices lexicographically in the orders of Section 3. At the first differing position the earlier index knows the later one, so the same path argument uses at most $m^j\le k^j$ lanes. In an AE instance all calls are promised high. Otherwise some call is promised low. Halt at the first low answer. Even arbitrary behavior in the intermediate interval is harmless, and no computable upper bound for $j$ is needed. This proves 1 from 3.

One can insist on the no-finite-solution promise in 2 and 3. Adjoin the fixed $H$ of Section 5.1 to each power and add 22 lanes. The capacities $(k^j+22)/(\beta^j+22)$ are still one or converge to zero, respectively. At alphabet size $a\ge2$ every graph $L$ has storage size at most $a^{\gamma(L)}$ by repeating and packing into binary words. On the power this is at most $a^{v^j-k^j}$, and on $H$ the bound $a^{125-22}$ is strict. Projection onto the two components therefore rules out a perfect broadcast. The cut proof adds just 14 groups. Both shallow graphs are allowed.

Statement 1 computes $\beta$ as above. By (9), saturation in 4 requires $\beta\le h$, whereas a shortfall at least $g$ requires $\beta\ge h+g$. Thus 1 implies 4, and (10a) and (10f) give 5. Conversely run 4 in parallel on $T(jG_M,jk)$ for all positive $j$, using disjoint index copies. The deficit is zero on AE and at least $j\Delta/4$ otherwise, so the first low answer semidecides non-AE. Finally use either padded construction on $mG$ with $b=0$, and let $n$ be its number of tracks. In either case
$$
 \beta(G)=4(n-C_2)/m=2(2n-C_{\Sigma,2})/m .
$$
One query of fixed accuracy $E$ now gives error at most $4E/m$ or $2E/m$, respectively. This proves 5 implies 2. $\square$

Thus on the marked family any fixed additive accuracy strictly better than $1/2$ would imply statement 1 (choose $q$ large enough). Error $1/2$ itself is trivial. So would any fixed two-sided approximation factor $f\ge1$: choose $q>f^2$ to separate the two possible estimate intervals. Conversely statement 2 gives any factor $f>1$ using the positive bound $C\ge 1/v$. A numerical oracle on general DAGs, even just on the two-session family of Section 4, would semidecide non-AE by waiting for an upper endpoint strictly below the printed threshold. A decision algorithm in Section 5.3 would do so too. No converse for arbitrary distributed DAGs follows.

**Two different amplifications.** On a new promise family with effective $\Delta\ge\eta>0$ on NO inputs and $\Delta=0$ on YES inputs, any $j$ with $j\eta\ge(q-1)k$ gives $(1+\eta/k)^j\ge q$. The lexicographic construction would then give a fixed **relative** separation. In contrast, replacing **every edge** of a DAG by $b$ parallel unit paths, with the same sessions, multiplies capacity by $b$: flatten $b$ words into one long word, or pad a long block to a multiple of $b$ and split it. This preserves the ratio. It converts any fixed finite additive error algorithm on the unrestricted class into an arbitrary-precision algorithm, but does not preserve the one-edge exit promise. For two sessions (9) would give an additive separation $b\eta/4$ after this scaling, not a constant ratio.

In particular, suppose an undecidable promise problem effectively produced a finite list of matroids with a positive rational $c$ for each member, with some AE member on YES and $d\ge c$ for every member on NO. Use $\eta=2c$ by (4). Run the amplified tests concurrently; accept at the first high answer and reject only when every answer is low. A promised-high member prevents false rejection even if other calls are off promise. This would exclude every fixed finite factor on the many-session class and every fixed finite additive accuracy already on two sessions. A lower bound requiring a separately supplied proof of rejection is **not** such an input.

For contrast, simply forming $T(G^{\circ j},h^j)$ gives relative symmetric shortfall at most $(\beta/v)^j$ by (9), tending to zero when $\beta<v$. A factor approximation of the **shortfall** in (11'), required to return zero at zero, would decide the hard equality. This is not a factor approximation of capacity.

The distinction applies also to Theorem 6b. An effective promise $M=0$ versus $M\ge\eta>0$ would give an index threshold $v-p$ versus at most $v-p-\eta$. Decrease $\eta$ to a positive rational less than $v-p$ if needed. Take $d$ disjoint copies clearing denominators and choose panel width $d(v-p-\eta)$. The capacities are respectively $1-\eta/(v-p)$ and one. Taking lexicographic powers of this index graph and the same powers of the panel width preserves saturation and amplifies the deficit. The equivalence with validity by itself supplies no such hard promise.

### 5.5. What can be computed about the entropy outer bound?

**Corollary 7a.** Each of the following is equivalent to statement 1 of Theorem 7: enumeration of rational profiles outside $K_m$; enumeration of rational forms **strictly positive** on $K_m\setminus\{0\}$; uniform Hausdorff approximation of $\Sigma_m=\{h\in K_m:h([m])=1\}$; uniform upper semicomputability of the closure-first symmetric outer bound of Section 3 on unit-edge DAGs. All dimensions are variable. Upper semicomputability means enumeration of all strict rational upper bounds.

**Proof.** Under statement 1 we can compute $\beta$ and hence the distances of (11'), also for rational tables by clearing denominators. A nonzero empty coordinate already certifies exclusion. Positive distance semidecides all remaining exclusions.

Here is why rational exclusions suffice for the whole compact section. Work in its normalizing hyperplane, omitting the empty coordinate. The profiles $u_S(A)=1_{A\cap S\ne\varnothing}$ for nonempty $S$ come from giving a common bit to the indicated variables. They form an affine basis: if $h=\sum_S a_Su_S$, then $h([m])-h([m]\setminus B)=\sum_{S\subseteq B}a_S$, invertible by inclusion-exclusion. Their barycenter $p$ is therefore an interior point of the simplex in that hyperplane.

For every excluded rational $q$ in the hyperplane enumerate the open set
$$
 \left\{q+\sum_S b_S(q-u_S): b_S>0\right\}.
$$
It is open since the directions span the parallel linear space. It misses $\Sigma_m$, since otherwise $q$ would be a convex combination of a point in the section and the vertices. Conversely, for any exterior $x$, choose small $0<\tau<1$ so $(1-\tau)x+\tau p$ is still exterior. Perturb this point to an exterior rational $q$; for sufficiently small perturbations $(q-(1-\tau)x)/\tau$ stays inside the simplex. Then the displayed open set contains $x$.

This cover makes strict positivity enumerable: test whether a finite subcollection covers the part of the normalized unit cube where the form is nonpositive. Each test is decidable by elimination of quantified rational linear inequalities, and compactness gives completeness. Conversely a point outside the cone has a rational separator strictly positive on the section and negative at the point: first separate, add a small multiple of the full entropy if necessary, then perturb rationally. Thus strict positivity enumeration alone semidecides non-AE.

Intersect the normalized cube with the successive closed half-spaces from those strict forms. The nested rational polytopes shrink to $\Sigma_m$. For the other direction enumerate a dense sequence by normalizing positive-total finite rational laws; their entropies are **computable reals**, not generally rational. At precision $\epsilon$ enclose sample points by rational centers with error below $\epsilon/3$ in sup norm. Search until the outer polytope is covered by the open $\epsilon/2$ balls about finitely many centers. Compactness and density ensure termination, and the centers give a Hausdorff approximation. Conversely such approximation computes minima of rational forms on the section, semideciding strict positivity.

For a DAG introduce one profile coordinate variable for each source and edge, with the independence, local-function, recovery and capacity constraints from Section 3. Each source entropy is bounded by its terminal indegree, and the sum of all singleton bounds bounds the joint entropy. Intersect this bounded rational system with successive homogeneous half-spaces for the strict forms, including monotonicity and subadditivity from the start. The maximum common rate decreases to the exact outer value by compactness. Conversely such upper estimates on $N(G_M,k)$ semidecide non-AE by tightness there. $\square$

For bounded profiles with rational inequalities and a strictly feasible point, the same upper estimates and enumeration of feasible finite laws compute the optimum: mixing toward the strict point makes near-optimizers strictly feasible. This argument does **not** give inner bounds on arbitrary equality slices. On a DAG where tightness is independently known, the upper procedure can be paired with operational lower estimates. For zero error enumerate codes. For vanishing error repeat any candidate with small error and use the outer error-correction argument of Section 6.3 with no channel simulation. Without tightness, these are bounds on different quantities. Nor does enumeration of strict forms settle the weak inequality problem of Section 5.3.

## 6. One message through separate noisy relays

### 6.1. Operational identities

Let $W(y_1,\ldots,y_l\mid x)$ be a finite memoryless broadcast law. One transmitter has $l$ independent private messages, and receiver $i$ must decode message $i$. Write $\mathcal B(W)$ for the closed region under vanishing average error and $B(W)$ for its maximum sum. Independent random restrictions of the message sets preserve average success in expectation, so the region is downward closed. Pooling the decoders gives $B(W)\le\log|\mathcal X|$. The region depends only on the marginals $W_i$, by the union bound. We need $l=2$ for the numerical reduction; the saturation argument works for any finite $l$.

In the **primitive diamond** [D] there is one source message and no direct link. The first hop is any memoryless law $V$ with marginals $W_i$. Relay $i$ sends $J_i=f_i(Y_i^n)$, with at most $2^{nc_i}$ possible values, to one destination that sees just $J=(J_i)_i$. Write $D_V(c)$ for capacity, using $D_W^{\rm prod}(c)$ when $V=\prod_i W_i$. Here $c_i\ge0$ and $q_i=|\mathcal Y_i|$. Exactly
$$
 D_V(c)=\sup_{n,P_{X^n},(f_i)} I(X^n;J)/n .                  \tag{11a}
$$
Indeed data processing and the error-indicator bound give the converse. For achievability use any trial as a single symbol of a point-to-point channel, multiply the index alphabets over repetitions, and apply the memoryless coding theorem. If a pipe requires $\lfloor nc_i\rfloor$ bits instead of a range bound, concatenate trials before packing, allowing bounded padding for the last rounding bit of each positive pipe. Zero pipes are constant. Fixed superletters can be padded to cover every sufficiently large total length.

**Private binning lemma.** For finite $(U_1,\ldots,U_l,X)$ followed by $W$, the closed region contains, in any chosen order,
$$
 r_i=[H(U_i\mid U_{<i})-H(U_i\mid Y_i)]_+ .                   \tag{11b}
$$
In particular the sum is at least $H(U_1,\ldots,U_l)-\sum_i H(U_i\mid Y_i)$ and each coordinate is at most $H(U_i)$. For independent auxiliaries all the individual mutual informations are simultaneously achievable. Apply this also to $n$-letter channels and divide the rates by $n$. For two receivers this is a corner of the private binning bound [Bin]; we give the argument to specify exactly the coding input.

**Proof.** Omit nonpositive coordinates, which can only help the others. On $m$ independent trials randomly and independently assign each $U_i^m$ word to a pair of bins $(M_i,F_i)$ of rates $R_i,f_i$ with
$$
 f_i>H(U_i\mid Y_i),\qquad R_i+f_i<H(U_i\mid U_{<i}).
$$
In expected total variation this pair tends to uniform independently of the preceding source words. Indeed, given the predecessors discard atoms of conditional probability above $a=2^{-m(H(U_i\mid U_{<i})-\epsilon)}$ for small fixed slack $\epsilon$. Their mean mass tends to zero by the law of large numbers. On the remaining sublaw the sum of the bin variances is at most $a$, by independent assignment. For $b$ bins the expected sum of absolute deviations is therefore at most $\sqrt{ba}$, tending to zero. By data processing to the previous bins and the triangle inequality, the entire bin vector approaches the uniform product.

Receiver $i$ recovers $U_i^m$ from $F_i,Y_i^m$ with small mean error. List words of conditional probability at least $2^{-m(H(U_i\mid Y_i)+\epsilon)}$; the true word is listed with high probability, and each rival collides in $F_i$ with probability $1/|F_i|$. Fix assignments with small total error and variation. Replace the bin law by independent uniforms, draw the input according to its original conditional law given the bins (arbitrarily on empty bins), and use the real channel. The Markov property bounds the error increase by the total variation just estimated. Fix the auxiliary bin indices and encoder randomness by averaging, leaving independent uniform messages $M_i$. Take limits to obtain (11b). $\square$

We need one extension in Section 7.5. For a further upstream variable $K_0$ one may condition both entropies of (11b) on $K_0$ and also send a common stream of rate $\min_i I(K_0;Y_i)$, split arbitrarily among the private messages. Bin $K_0$ first, taking the auxiliary-bin rate above $\max_i H(K_0\mid Y_i)$ and the combined rate below $H(K_0)$. Every receiver recovers it first and uses it as additional side information. The same variation estimate now conditions on this first word too. If the common ceiling is zero, time share the codes conditional on its values, since averaging positive parts cannot hurt. For two arms without a common stream, time sharing the orders gives the nonnegative pairs below both individual information ceilings and the sum ceiling $H(U_1,U_2)-\sum_i H(U_i\mid Y_i)$.

### 6.2. Quantitative saturation

Put $c_+=\sum_i c_i$. Downward closure permits clipping a broadcast point at the pipe budgets, so
$$
 \sigma=c_+-D_V(c),\qquad
 \lambda=\mathrm{dist}_1(c,\mathcal B(W))
         =c_+-\max_{r\in\mathcal B(W),\ r\le c}\sum_i r_i .
$$
These deficits are relative to the **exit links**; those links need not give the smallest network cut.

**Theorem 8 (quantitative saturation).** Put
$$
 z(s)=\min\{1,\sqrt{(\ln 2)s/2}\},\quad
 f_q(s)=h_2(\min\{z(s),1/2\})+z(s)\log\max(1,q-1),\quad
 F(s)=s+\sum_i f_{q_i}(s).
$$
With $K=1+\sum_i(4+\lceil\log q_i\rceil)$,
$$
 \begin{gathered}
  0\le\sigma\le\lambda\le F(\sigma),\qquad
  \min\{1,(\lambda/K)^4\}\le\sigma,\\
  D_V(c)=c_+\quad\Longleftrightarrow\quad c\in\mathcal B(W).
 \end{gathered}                                               \tag{12}
$$
More precisely, for every length-$n$ diamond code of rate $R$ and success probability $p>0$, put $u=c_+-R+n^{-1}\log(1/p)$. Then $u\ge0$, $\lambda\le F(u)$ and
$$
  p\le 2^{-n[R-c_++\omega]_+},\qquad
  \omega=\min\{1,(\lambda/K)^4\}.                              \tag{12a}
$$
Thus $c\in\mathcal B(W)$ is also equivalent to the existence of codes with $R\to c_+$ and $-\log p=o(n)$. This is an exponent at the exit cut, not a strong converse at every rate above the unknown capacity.

**Proof: the easy direction.** The index tuple bounds the rate by $c_+$. Split a source message into independent parts, broadcast them and forward the local estimates. Approach boundary rates from below, taking a singleton on a zero-budget arm. This gives $\sigma\le\lambda$.

**Accounting after selection.** Write $P$ for the experiment with uniform message $M$ and $Q$ for its law conditioned on joint success. Use $D_2$ for divergence in bits, averaging conditional divergences under the first law. With $Y^n$ denoting all the observations, set
$$
 d=D_2(Q_M\Vert P_M),\qquad
 b=D_2(Q_{Y^n\mid M}\Vert P_{Y^n\mid M}\mid Q_M).
$$
The chain rule gives $d+b=\log(1/p)$. Under $Q$ the indices determine the message, so $H_Q(J)=nR-d+H_Q(J\mid M)$. Hence
$$
 0\le nc_+-H_Q(J)=nu-b-H_Q(J\mid M).
$$
This argument uses the message, not injectivity of the input code. Since each $J_i$ is a function of its own word,
$$
 \begin{aligned}
 a_i&=D_2(Q_{Y_i^n\mid M,J_i}\Vert W_i^{\otimes n}(\cdot\mid X^n)\mid Q_{M,J_i})\\
 &=D_2(Q_{Y_i^n\mid M}\Vert W_i^{\otimes n}(\cdot\mid X^n)\mid Q_M)
        +H_Q(J_i\mid M)\le b+H_Q(J\mid M)\le nu .
 \end{aligned}
$$
The marginal divergence need not vanish: success can depend on all arms.

**Fresh observations.** Use $(J,X^n)$ under $Q$ as the upstream law and draw a **fresh** output tuple $(\widetilde Y_i^n)_i$ from $W^{\otimes n}$ given $X^n$, independently of the old experiment. Then
$$
 \frac1n H(J_i\mid\widetilde Y_i^n)\le f_{q_i}(a_i/n).       \tag{13}
$$
At fixed supported $(m,j_i)$ couple the selected old word sequentially to its original product row. At each joint prefix maximally couple the old next-symbol conditional given its own prefix to the fresh product marginal at that site. This gives the prescribed fresh product law even conditional on $m,j_i$. Each conditional mismatch is total variation, at most $\sqrt{(\ln 2)D/2}$ for the corresponding divergence $D$ in bits. The divergence chain rule and concavity of the square root over positions, prefixes and $m,j_i$ bound the average mismatch fraction $\theta$ by $z(a_i/n)$.

The old word determines $J_i$. Describe the mismatch pattern and then the old symbols at mismatches. By subadditivity and concavity this costs at most
$n[h_2(\theta)+\theta\log\max(1,q_i-1)]$ bits of conditional entropy. The clamp at $1/2$ makes the upper bound monotone, proving (13). The coupling is used only for the marginal $(J_i,\widetilde Y_i^n)$, separately on each arm. It is **not** the joint law used for broadcast coding. Small normalized conditional entropy need not give small block error in guessing the old index.

**The broadcast code.** Take $U_i=J_i$ in (11b). The fresh outputs ensure the required Markov chain. The coordinates fit the pipes, and the achievable sum is at least
$$
 \frac{H_Q(J)-\sum_i H(J_i\mid\widetilde Y_i^n)}n\ge c_+-F(u).
$$
Hence $\lambda\le F(u)$. For $0\le u\le1$ we have $F(u)\le K u^{1/4}$ since $z(u)\le\sqrt u$ and $h_2(t)\le4\sqrt t$ (use $-t\ln t\le(2/e)\sqrt t$, $-(1-t)\ln(1-t)\le t$, $\ln2\ge1/2$). Thus $u\ge\omega$, also when $u>1$, proving (12a). Taking reliable limits proves (12), including zero coordinates and singleton outputs. Only the saturation set, not necessarily capacity away from saturation, is invariant under changing the first-hop coupling. $\square$

There is also an unselected version for every trial in (11a). Put $s=c_+-I(X^n;J)/n$. Exactly
$$
 ns=\sum_i(nc_i-H(J_i))+\Big(\sum_i H(J_i)-H(J)\Big)+H(J\mid X^n).
$$
All terms are nonnegative. In (13) condition on $X^n$ in place of $M$ and take $Q=P$. Now the old row given $x^n,j_i$ is its restriction to the index cell, so $a_i=H(J_i\mid X^n)\le ns$. The same binning gives $\lambda\le F(s)$ directly.

For example let each of two relays see the same binary input through a flip of probability $1/4$, with a unit pipe per relay. Both can forward everything. With a shared flip the capacity is $1-h_2(1/4)$; with independent flips it is $1+h_2(3/8)-2h_2(1/4)$, strictly larger. The first output is uniform independent of the output XOR for uniform input, which is optimal by symmetry and concavity. Identical marginals need not give identical diamond values.

**An alternative bound for product rows.** Suppose the arms are independent given the input. Within each arm allow a deterministic part and conditionally independent components $W_{ij}$; a single component always suffices. Put $A_{ij}=\sum_y\max_x W_{ij}(y\mid x)-1$, $A=\sum_{ij}A_{ij}$. For every $0<t\le1$,
$$
 \lambda\le u/t+\sum_{ij}\log(1+t A_{ij})\le u/t+2tA .       \tag{13a}
$$
The same bounds hold with $s$ or $\sigma$ in place of $u$. In particular $\lambda\le(1+2A)\sqrt{\sigma}$ for $\sigma\le1$. If $\lambda\ge g>0$ then $u,s,\sigma\ge\min\{g/2,g^2/(8A)\}$ by taking $t=\min\{1,g/(4A)\}$, with $t=1$ and the second term omitted when $A=0$. A component consisting of an independent uniform seed and one masked bit costs at most one in $A$, however long the seed.

To prove this, for a product row $\nu=\bigotimes_k\mu_k$ let $K_t$ resample coordinates independently from their own marginals with probability $t$. Then
$$
 t\,\mathbb E_\nu\ln K_t f\ \ge\ \ln\mathbb E_\nu f^t,\qquad f\ge0 .
$$
For one coordinate normalize positive $f$ to mean one. The scalar inequality
$u^t-1\le t\ln(t+(1-t)u)+t^2(u-1)$ follows by differentiating the difference: after division by $t$ the derivative is $t+(1-t)/(t+(1-t)u)-u^{t-1}$. For $u\ge1$ the first two terms sum to at least $t+(1-t)/u\ge u^{t-1}$; for $u\le1$ they sum to at most $1/(t+(1-t)u)\le u^{t-1}$. Average and use $\ln v\le v-1$. For tensorization split off coordinate $x$, denote the rest by $y$ and put $g=K_{t,\mathrm{rest}} f$. The one-coordinate bound gives $\mathbb E_y\ln\mathbb E_x g^t$ as a lower bound. Convexity of log-sum-exp bounds this below by $\ln\mathbb E_x\exp(t\,\mathbb E_y\ln g)$; apply induction and then a positive approximation.

On arm $i$ keep deterministic fields unchanged and replace each component resampling measure by the unnormalized envelope $\max_x W_{ij}(y\mid x)$. The resulting operator $L_t$ dominates $K_t$ on the row support. Applied to the index-cell indicators and divided by $\prod_j(1+tA_{ij})^n$, it gives a probability predictor from the fresh observation alone. Given $m,j_i$, the fresh law is the original product row. Apply the bound to the indicator of the $j_i$ cell, unchanged by taking its $t$th power. Averaging negative log predictions and using the cross-entropy bound gives
$$
 H(J_i\mid\widetilde Y_i^n)\le e_i/t+n\sum_j\log(1+tA_{ij}),
 \qquad e_i=\mathbb E_Q[-\log P(J_i\mid M)] .
$$
The logarithm uses the **original** law. Conditional independence under $P$, not under $Q$, gives
$$
 e=\sum_i e_i=H_Q(J\mid M)+D_2(Q_{J\mid M}\Vert P_{J\mid M}\mid Q_M)
 = H_Q(J\mid M)+b\le nu .
$$
The equality with $b$ holds because success is determined by $(M,J)$, so selection leaves the law of the old outputs given these variables unchanged on the selected support. Now $nc_+-H_Q(J)=nu-e$, and (11b) gives (13a). Without selection use $e=H(J\mid X^n)$ and $nc_+-H(J)=ns-e$, then let $s$ approach $\sigma$. For a selected code or an information trial the same finite-length bounds also bound $c_+-J_n^*/n$ from above, where $J_n^*$ is the supremum of the untruncated binning sum $H(U)-\sum_i H(U_i\mid Y_i^n)$ over all upstream trials at that length. In particular $B(W)=\sup_n J_n^*/n$: use (11b) in one direction and the independent messages of reliable codes with the error-indicator bound in the other.

For correlated arms each separate predictor still works. Since the selected law is supported on the index cell, $e_i\le a_i\le b+H_Q(J\mid M)$. Thus in (13a) one can replace $u/t$ by $l u/t$ for $l$ arms, using $nc_+-H_Q(J)=nu-b-H_Q(J\mid M)$. The analogous statement holds for unselected trials.

**Deterministic boundary.** For a first hop with two deterministic outputs the capacity is computable:
$$
 \max_{P_X}\min\{c_1+c_2,\ c_1+H(Y_2),\ c_2+H(Y_1),\ H(Y_1,Y_2)\}. \tag{13b}
$$
Use (11a), subadditivity and concavity at the time-averaged input law for the upper bound. For achievability use $U_i=Y_i$ in both orders in (11b). Time sharing and downward closure give the two individual entropy ceilings and the joint entropy sum ceiling; intersecting with the pipe box gives the displayed minimum. Rational simplex nets and the finite entropy continuity bound compute the maximum. This is not an exact equality test. A fixed deterministic multiuser transition table is not a programmable noiseless node: identical XOR outputs for two binary inputs permit sum rate one, because the common observation recovers both messages, whereas a node free to forward the two inputs separately permits sum two.

### 6.3. Separately driven point-to-point edges

**Proposition 8a.** In a finite DAG with a separate input for each edge and independent memoryless edge laws, the vanishing-average-error region equals that of noiseless pipes of the respective point-to-point capacities $c_e$ [N, Part I]. Numerical approximation of the symmetric multiple-unicast value is uniformly equivalent to the unit-pipe problem. Even with one fixed strictly positive dyadic law on every edge, testing equality to one under the promise of an upper bound of one is undecidable.

**Proof.** This is the point-to-point equivalence of [N, Part I]. We include the argument because both the error convention and the independence of the inputs **as controls**, not as random variables, matter here.

A pipe of rate $c_e$ carries $\lfloor nc_e\rfloor$ bits at duration $n$. Dilate the duration by an arbitrarily small relative amount. On each positive edge use a below-capacity code with vanishing maximal error, obtained by expurgation. A union bound suffices. For strictly causal edges, pipeline whole blocks by levels as in Section 3, increasing the number of blocks slowly enough that the total error still vanishes. A zero-capacity channel has identical rows and needs no transmitted bits.

For the converse fix an edge with rows $P_x$ and capacity-achieving output distribution $\nu$. Its support covers every row, and $D_2(P_x\Vert\nu)\le c_e$ for every $x$, where $D_2$ denotes relative entropy in bits. Indeed, perturb a maximizing input toward point mass at $x$: a new output atom gives an infinite positive right derivative of mutual information, and otherwise the derivative is $D_2(P_x\Vert\nu)-c_e\le0$.

Simulate $k$ uses with arbitrary specified inputs. The log likelihood against $\nu^k$ under the target product law has mean at most $kc_e$ and variance $O(k)$ uniformly in the input word, since the finite rows have bounded log likelihood on their supports. Except on target mass $o(1)$ the likelihood ratio is at most $A=2^{k(c_e+\epsilon/2)}$. Give the endpoints a shared list of $\lceil2^{k(c_e+\epsilon)}\rceil$ independent proposals from $\nu^k$, each with an independent uniform mark on $[0,1]$. Accept the first proposal in the bounded-ratio set with mark at most the ratio divided by $A$. Each succeeds with probability $(1-o(1))/A$; conditional on success the result has the target law restricted to that set. Send the index or a failure symbol. The total variation error is $o(1)$ uniformly, at a cost of at most $k(c_e+\epsilon)+O(1)$ bits. Identical rows can instead be sampled at the head.

For a fixed length-$n$ slotted code, stack $k$ executions and simulate each edge at each time with fresh lists. The uniform conditional error adds to $o_k(1)$ for fixed $n$. A union bound over the $k$ original block errors would not suffice. Instead, for each message alphabet of size $M$ use an outer code across copies with minimum distance $>2\rho k$, $0<\rho<1/4$. Greedily removing balls of radius $\lfloor2\rho k\rfloor$ gives at least $(1-2\rho)\log M-h_2(2\rho)$ bits per copy. Independently permute each message alphabet at each copy and invert at the sink. Averaged over the permutations the expected fraction of copies with any error is at most $p_n+o_k(1)$, where $p_n$ is the original joint error. The outer codes correct a fraction up to $\rho$ simultaneously. Thus some fixed lists and permutations give joint error at most $(p_n+o_k(1))/\rho$. In a DAG each sequence of indices is a block function of the incoming transcripts and local data. Absorb the excess bit cost by duration dilation using the least positive $c_e$. Take $k$ sufficiently large for each $n$, with $\rho,\epsilon\to0$ and $p_n/\rho\to0$. The same simulation works directly in topological order for block channels.

For rational rows, zero capacities are recognizable; approximate the rest by finite simplex nets within a prescribed relative error. Monotonicity and joint homogeneity under time rescaling sandwich the resulting network rates. The sum of edge alphabet log sizes gives an effective absolute bound for separated terminals. Clear rational denominators and subdivide integer bundles into unit paths. This reduces numerical approximation to unit DAGs. Conversely the additive channel on $\mathbb Z/8$ in Section 7.1 has capacity exactly one, so substituting it on every edge preserves the unit-pipe value, including the equality test of Theorem 6. Its full support forces **zero** zero-error rate for separated terminals: every received word has common support for all messages. $\square$

This is not a separation theorem for a broadcast channel. Even conditionally independent relay observations in Section 6.1 use a **single** controlled input. A single unicast on the separately driven noiseless DAG, by contrast, is computed by maximum flow.

## 7. What a numerical oracle for noisy networks would compute

**Imported theorems.** On finite rational two-receiver memoryless broadcast tables with independent private messages, no feedback and vanishing average error, we use the following consequences of [BC, Theorem 1]:

- **(BR)** No uniform procedure, given the table and $j$, returns a finite rational set within $2^{-j}$ of $\mathcal B(W)$ in two-sided maximum-norm Hausdorff distance.
- **(B)** No uniform procedure computes $B(W)$ to arbitrary requested precision.

The cited theorem excludes even fixed finite additive accuracy. Rational marginal tables suffice, since we may take their product. A region algorithm computes the maximum sum, with error at most twice its region error, so (B) implies (BR). We give a reduction using (BR) alone as well as a direct comparison using (B). Neither uses matroid recognition, a fixed-shape theorem or a relative gap. Section 7.3 gives a separate sufficient hypothesis for (B), **not** needed to invoke [BC].

### 7.1. A finite grid and a single threshold test

**Theorem 9 (uniform reduction).** A numerical algorithm for primitive diamond capacity would compute $\mathcal B(W)$ and hence $B(W)$. Even a fixed finite additive error suffices, on strictly positive dyadic product first hops with two equal integer pipes of capacity at least three. A rational input distribution at which the exit cut is strictly below the other three cuts can be supplied. Consequently, by (BR), there is no such algorithm, nonsaturation is not c.e., and for every rational $g>0$ it is undecidable even to distinguish saturation from a deficit of at least $g$.

**Proof: the basic grid.** The broadcast region lies in $[0,m]^2$ with $m=\lceil\log|\mathcal X|\rceil$. Use a rational mesh $0<h\le1$ starting at zero. Rounding down both coordinates of a maximizing point costs less than $2h$. Put $\tau=(h/K)^4/4$. At each grid point estimate $D_W^{\rm prod}(c)$ within $\tau$ and retain the point if $\widehat D\ge c_+-\tau$. Every feasible point survives. Every survivor has $\sigma\le2\tau$, so (12) gives a broadcast sum at least $c_+-h$. If $G$ is the largest surviving sum, then
$$
 G-h\le B(W)\le G+2h.                                         \tag{14}
$$
No equality test was used. In fact the surviving points approximate the **region** in two-sided maximum-norm distance at most $h$: round any feasible point down, and use $\lambda\le h$ for the reverse inclusion. Thus the region part of [BC, Theorem 1] already suffices on unrestricted rational diamonds.

Even without a modulus, one can discard a point as soon as a certified upper estimate for its diamond capacity lies strictly below $c_+$. The largest surviving sum plus $2h$ remains an upper bound. Eventually every infeasible point has been discarded. In parallel enumerate certified broadcast lower bounds from finite rational laws in (11b) on all blocklengths. They are complete: take the independent messages of a reliable code as auxiliaries and use the error-indicator bound, then continuity. Stop when the bracket has width less than $3h$; recognizing the last deletion is unnecessary. Likewise (11a) gives uniform lower semicomputability of $D_V$ on rational data. The range constraints are decidable by clearing denominators and comparing integers.

**Restricting the first hop.** Approximate each marginal row of $W$ within total variation $\theta\le1/2$ by a strictly positive dyadic row: mix with a small uniform law, then round on a sufficiently fine binary grid preserving the sum. Couple old and new outputs at every site conditional on the input. In either direction the conditional entropy of one word given the other is at most $n\eta_i$, $\eta_i=h_2(\theta)+\theta\log q_i$, by describing mismatches. Thus on any block the loss in each upstream mutual information is at most this much. Use the old independent messages in (11b) on the new channel and reverse roles. The region changes by at most $\max_i\eta_i$ in Hausdorff distance, the sum by at most $\sum_i\eta_i$. The same sum bound applies to the change of $J_n^*/n$, or of the joint-output information for fixed inputs and product arms. These effective continuity estimates concern broadcast quantities, not arbitrary adaptive networks.

**Equal pipes.** For such a law and rational $0\le q\le m$ put $L=8m+1$. Append $L$ independent common-input components. Each takes $U\in\mathbb Z/8$ to $U+N_i$ on arm $i$, with
$$
 P_{N_i}=(32,16,8,4,1,1,1,1)/64 .
$$
Call the augmented broadcast law $W^+$ and use the product of its marginals for the diamond. Write $c=(a,a)$ where $a=(L+q)/2$. Then
$$
 B(W^+)=B(W)+L,\qquad
 \lambda_{W^+}(c)=[q-B(W)]_+,\qquad
 D_{W^+}^{\rm prod}(c)=2a\ \Longleftrightarrow\ B(W)\ge q.   \tag{14a}
$$
Indeed the noise has entropy two and uniform input attains the marginal capacity one. Both receivers can decode the same stream of total rate $L$ in closure; allocate its bits between them. Conversely, **for the broadcast problem only**, couple the two padding outputs identically, calling their shared word $Z$. It conveys at most $nL$ bits about the message pair. Given $Z=z$, the base channel from its input is unchanged, since there is no feedback and the pad noise is independent. Apply (11b) to the now possibly dependent messages conditional on $z$:
$$
 H(M_1,M_2\mid Z=z)-\sum_i H(M_i\mid Y_i^n,Z=z)\le n B(W).
$$
Average over $z$ and use reliable decoding to prove the sum bound. This argument does not assume additivity of arbitrary different broadcast channels. A base point of sum $\min(q,B(W))$ has both coordinates at most $q\le a$. The two deficits to $a$ sum to at least $L$, so the extra common stream can be split within them. This attains the clipped sum allowed by the converse, proving the distance formula and then (14a) by (12).

For the **physical product** network take independent uniform pad inputs independent of the base. Each individual first-hop information is at least $L>a$. Each joint pad observation gives
$$
 I(U;U+N_1,U+N_2)=H(N_2-N_1)-1\ge9/8 .
$$
The first output is uniform independent of the difference. The noise law has a uniform mixture component of weight $1/8$. Condition on the flag of this component for $N_1$: the difference has entropy three on the uniform branch and at least two on the other by further conditioning on $N_1$. Hence the joint first-hop cut is at least $9L/8>L+q$. Both mixed cuts, each a pipe plus the other arm's information, also exceed $L+q$ at the same input. Since the last cut is constant, the optimized cut-set value is exactly $L+q$ regardless of the answer.

**Precision, integrality and promises.** Let $h=1/j$ with $j$ a positive integer, $K$ now computed for $W^+$, and $\xi=(h/K)^4$. For $q=0,h,\ldots,m$, estimate the deficit to within $\xi/4$ and retain estimates at most $\xi/2$. Every $q\le B(W)$ survives, and each survivor has $q<B(W)+h$ by (12) and (14a). Thus the largest survivor estimates $B(W)$ to within $h$ with finitely many nonadaptive queries.

Group $b$ uses of the **same** channel into one, and scale both budgets by $b$. Then
$$
 D_{V^{\otimes b}}(bc)=bD_V(c),\qquad
 \mathcal B(W^{\otimes b})=b\mathcal B(W).                    \tag{14b}
$$
Serialize grouped codes in one direction; in the other run $b$ independent ordinary codes in parallel, concatenate the relay indices and use the union bound. This preserves all stated first-hop and cut promises. Choose $b$ divisible by the budget denominator and so large that both new budgets are at least three and any proposed fixed error divided by $b$ is at most $\xi/4$; an integer upper bound for that error can be hardwired. Tables remain finite but grow.

If nonsaturation were c.e., (14a) after clearing denominators would semidecide $B(W)<q$. Together with the lower estimates this computes the sum by searching for arbitrarily short rational brackets, contradicting (B).

**A separate reduction from the region alone.** Instead of a common stream, append private ones. For a rational point $q\in[0,m]^2$ let $b$ clear both denominators, $c=bm+3$ and $a_i=c-bq_i$. To the grouped base channel append $a_i$ independent unit-channel inputs and outputs for receiver $i$ alone. For this augmented law $\widehat W$,
$$
 \mathcal B(\widehat W)=b\mathcal B(W)+[0,a_1]\times[0,a_2],\qquad
 \mathrm{dist}_1((c,c),\mathcal B(\widehat W))
       = b\mathrm{dist}_1(q,\mathcal B(W)).              \tag{14c}
$$
Parallel coding gives one inclusion. Conversely, with $Y_i^n$ the grouped base observations and $Z_i^n$ the private pads, $I(M_i;Z_i^n\mid Y_i^n)\le na_i$ by the independent pad noise and the pad capacity bound. Thus $I(M_i;Y_i^n)/n\ge R_i-a_i-o(1)$. The two messages are independent upstream auxiliaries for the base channel. By (11b), both positive parts are simultaneously feasible in the limit. Clipping gives the distance formula.

Padding this way preserves cut slack but need not produce it. For the positive dyadic base with product coupling, compute by finite simplex nets
$$
 F(q)=\max_{P_X}\min\{I(X;Y_1)-q_1,\ I(X;Y_2)-q_2,\
                       I(X;Y_1,Y_2)-q_1-q_2\}.
$$
Feasibility implies $F(q)\ge0$: pool the decoders for the sum, use the separate decoders for the individual bounds, and apply subadditivity and concavity at the same time-averaged input. On an axis, nonmembership is strict excess over a computable point-to-point capacity. For positive $q_i$ run two searches in parallel. Accept nonmembership if an upper bound on $F(q)$ is negative. Also try every rational $0<e<\min_i q_i$: at $q'=q-(e,e)$ search for a rational input making all three margins positive. **Only after finding one**, use (14c) at $q'$ and apply the hypothetical nonsaturation semidecider. The witness input repeated $b$ times, with independent uniform pads, multiplies all three margins by $b$, so the query meets the promise. Accept on a nonsaturation answer. Neither search accepts a feasible point. If $q$ is outside and $F(q)\ge0$, a small enough retreat stays outside by closedness and gives $F(q')\ge e$, so the second search succeeds. There is no test of $F(q)=0$.

This would compute the region. At each mesh point of the basic grid race the nonmembership search against the enumeration of a certified achievable point strictly within $h$ in maximum norm. Use downward rational approximations to (11b) with independent finite rational auxiliaries on all superletters. These are dense by taking reliable code messages as auxiliaries. Keep a grid point if the second search wins. Every race finishes, every feasible grid point survives, and every survivor is within $h$ of the region. Rounding down as before gives Hausdorff error at most $h$. This contradicts (BR), including the restriction to positive dyadics by the continuity estimate.

**Conclusion.** A requested-precision algorithm would semidecide nonsaturation by a strict upper estimate. A fixed-error one would give this algorithm by (14b). Saturation is in $\Pi^0_2$: for every $k$ some rational trial in (11a) has a certified lower bound exceeding $c_+-2^{-k}$. We do not assert completeness. Finally, if a procedure distinguished $\sigma=0$ from $\sigma\ge g$ on the indicated instances, run it in parallel over all integer groupings of an input and accept nonsaturation on any gap answer. A saturated input stays saturated; for every other input some $b\sigma\ge g$. This works even if the procedure diverges or errs between the promised alternatives. It contradicts the non-enumerability just proved. $\square$

**Why separation of the relays matters.** Take just one common-input unit channel as in (14a) with independent physical noises. Its broadcast region is the triangle $r_1+r_2\le1$, $r_i\ge0$: use a shared stream and, for the converse, identical observations. At $(3/4,5/16)$ the exit cut $17/16$ is strictly below the other three at uniform input, but (12) forbids saturation. Pooled observations would allow decoding at this rate by the joint information bound $9/8$ and splitting the result between the pipes. At $(3/4,1/4)$ even separate relays saturate. This example concerns vanishing error; the positive first hop rules out positive zero-error rates.

### 7.2. General memoryless networks and related models

**One unicast, four nodes.** In a memoryless network a use draws the output tuple given the input tuple. Each node uses its own messages and strictly past local outputs. With integer budgets the source receives nothing, the relays observe the product first hop, and the destination sees the two relay inputs noiselessly. The destination has no input. Strictly causal relay transcripts are functions of the respective observation words, so the rate is bounded by the primitive model. Conversely forward the preceding block's decisions while receiving the next. For $j$ data blocks there are $j+1$ epochs and error at most $jp$; first let $p$ tend to zero for fixed $j$, then let $j$ grow. The capacities agree.

We can preserve the value **exactly** with all transition probabilities positive. Replace each integer pipe of size $a$ by $a$ independently driven copies of the additive channel on $\mathbb Z/8$ in Section 7.1. The second-hop noises are independent of the first hop, and nothing at the source or relays depends on a second-hop observation. Below capacity, transmit the relay indices by reliable channel codes, dilating the epochs by an arbitrarily small fraction and pipelining as above. Conversely, keep the actual broadcast first hop. Each relay's **entire** length-$n$ input word is independent of the exit noises. Apply the simulation of Section 6.3 to these two words with independent lists. The simulation indices use at most $n(a+\epsilon)+O(1)$ bits per relay and add $o(1)$ to the error. Fix both lists and marks by averaging. Padding the first hop absorbs the excess exit bits, giving a primitive diamond code as $\epsilon\downarrow0$. The two capacities therefore agree.

The independent uniform inputs on the second hops attain $a$ on each link simultaneously with the first-hop input of Section 7.1. The exit cut is at most $2a$ for every input and the three other cuts still strictly exceed $2a$ at this product distribution. Theorem 9, including the exact and gap decisions, thus holds on fully positive dyadic four-node tables. This argument replaces **only** the independent exits; it cannot replace the broadcast input by separate pipes.

In fact any independent point-to-point exits of the specified capacities work, by the same simulation and coding proof; at capacity zero the rows are identical. Additional disjoint unicast pairs on independent links of known capacity $c_+$ preserve the symmetric value and add their capacities to the sum. The components run in parallel, and marginalizing any reliable code gives the converse.

For integer $a\ge3$ a single positive dyadic exit can even have every row entry at least $1/(4N)$, where $N=2^{2a+2}$. Use additive noise on $N$ symbols with two atoms of mass $1/4$ each. Write $2^{2a}-1=9l+v$ with $0\le v<9$ and put $t=2l$. In units of $1/N$ give the remaining atoms the following weights: $t$ groups of one $4$ and sixteen $1/4$; $v$ groups of one $2$ and four $1/4$; and $2+t-v$ ones. The last count is nonnegative (check $a=3$ separately), the number of atoms is $4+18t+4v=N$ and the light weights sum to $N/2$. Each light group contributes zero to divergence from uniform. The heavy atoms contribute exactly $a$ bits, the capacity attained by uniform shifts.

**Two other private-message embeddings.** For an X-channel, each of two senders has a message for each of two receivers. Let sender one drive $W$ and sender two drive two independent orthogonal point-to-point channels of known capacities $a_i$. Receiver $i$ sees its two components. The region in sender order is exactly $\mathcal B(W)\times[0,a_1]\times[0,a_2]$: the two experiments are independent, so the extraneous outputs do not assist the respective decodings, and independent codes attain the product. In a cognitive interference channel let one sender know both messages, the other just its own. Identify $\mathcal X$ with a cyclic group and pass the sum of their symbols through $W$. Centralization gives the broadcast converse and subtraction of the known ordinary codeword gives achievability.

Thus (B) excludes numerical computation of either sum. For the regions or symmetric values, (BR) suffices: use the equal point of (14c) and choose $a_i\ge c$ on the X-channel. Infeasibility is exactly symmetric capacity strictly below $c$. A numerical algorithm would semidecide this comparison, and a region algorithm would approximate the base region by projection. Grouping uses excludes every fixed finite additive error. These transfers concern finite tables, not Gaussian channels.

**Three encoders with generalized feedback.** Start with the equal integer budgets $a$ of (14a) after grouping, taking $a\ge3$. Put $s=2a$, $\ell=3a$. Sender zero, without feedback, sends $(x,t_1,t_2)$ with $\ell$-bit $t_i$. Sender $i=1,2$ observes arm $i$ of the broadcast strictly causally and sends an $\ell$-bit guess $u_i$ using its own independent message. On agreement of both guesses with the intended letters, the sink sees each $t_i$ through $a$ copies of the positive additive channel of Section 7.1. Otherwise it sees an independent uniform pair. The sink wants all three messages. Feedback is unaffected by the guesses and sink noise. The whole transition table is positive dyadic.

Let $\delta_*=s-C_{\rm sum}$. Broadcast feasibility of $(a,a)$ permits rate $s$ in closure: in the next epoch send the point-to-point codewords of the previous private parts and guess them using the local estimates. Leave the two extra messages constant. Conversely write $\delta=s-I(M;Z^n)/n$ for all messages $M$ and sink output $Z$. Given $M$ and both feedback words the remaining entropy is $n(2\ell-s+ps)$, with $p$ the mean probability of any disagreement. Hence $0\le p\le\delta/s$ and $H(Z^n)\ge n(2\ell-\delta)$. Couple to always-agree outputs by redrawing only on disagreements. Any subset $J$ of arms loses at most $n[h_2(p)+p|J|\ell]$ bits in this comparison. Subtract the always-agree noise entropy to obtain, for intended words $T_i$,
$$
 H(T_J^n)/n\ge |J|a-\delta-h_2(p)-p|J|\ell,\qquad
 H(T_i^n\mid Y_i^n)=H(T_i^n\mid Y_i^n,M_i)
       \le n[h_2(p_i)+p_i\ell]
$$
with individual disagreement fractions $p_i\le p$. The equality uses independence of $M_i$ from the entire broadcast experiment. The intended words are upstream auxiliaries. In either order of (11b) the first individual information is at least $a-L$ and the untruncated sum is at least $s-L$, where $L=(s+12+4\ell)\sqrt{\delta/s}\le9s\sqrt{\delta/s}$. Time sharing the two orders and clipping therefore permits $([a-L]_+,[a-L]_+)$. In the reliable limit
$$
 \lambda\le18s\sqrt{\delta_*/s},\qquad
 C_{\rm sum}=s\quad\Longleftrightarrow\quad(a,a)\in\mathcal B(W).
                                                               \tag{14d}
$$
By (14c) and (BR), a numerical algorithm would semidecide an impossible nonmembership test. Grouping still multiplies capacity: run parallel streams, or serialize the vector code with all inputs chosen before the group. Even if only **one** agreement test per use is allowed, rebuild it from the grouped first hop with budgets $ba$. Its shortfall is at least $b\lambda^2/(18^2s)$ by (14b) and (14d), or zero on feasible inputs. Thus fixed additive accuracy would also suffice. Appending a separate independent positive link of capacity $s$ from each guesser to the decoder, not fed back, gives the symmetric test $s$ versus at most $s-\delta_*/3$ since the sum increases by at most $2s$. The dense additive exits above can replace the $a$ copies in the agreement test: only the entropy and uniformity on disagreement were used, and their width $2a+2$ is at most $3a$. A different two-encoder argument is given in Appendix A.

### 7.3. A sufficient game input for (B)

For a finite Boolean test with independent uniform questions $Q_i\in\mathcal Q_i$, answers in $\mathcal A_i$ and a nonempty set $E$ of legal records, let $L_n$ count the largest number of question-word pairs won in every position by two local tables on whole words. Put
$$
 \Gamma=\sup_n n^{-1}\log L_n,\qquad
 \rho=2^\Gamma/(|\mathcal Q_1||\mathcal Q_2|).
$$
Concatenation makes the supremum a limit. A sufficient **hypothesis** is an effective map from machines to such tests with $\rho>1/64$ on halting and $\rho<1/64$ on nonhalting. A supplied computable strict cut in place of $1/64$ works as well. The existence of this map is not proved here.

For completeness, the passage from this hypothesis to (B) does not involve the diamond. For any law on legal word records $T=(Q_1,A_1,Q_2,A_2)\in E^n$,
$$
 H(T)-\sum_i H(A_i\mid Q_i)\le\log L_n.
$$
Draw local answer tables from the two conditional laws as in (2); the expected number of legal records selected is at most $L_n$. The same log-sum argument applies even if the trial questions are dependent.

Use a legal record and two $p_i$-bit payloads $B_i$ as the single-letter input. Inject each answer into a fixed binary vector. Receiver $i$ observes
$(Q_i,S_i,Z_i)$ with $Z_i=B_i\oplus S_i A_i$ and $S_i$ a fresh independent uniform binary matrix of output width $p_i$. This is a rational channel. Writing $\kappa_i=\log(1+(|\mathcal A_i|-1)2^{-p_i})$, its sum satisfies
$$
 0\le B(W)-p_1-p_2-\Gamma\le\kappa_1+\kappa_2 .               \tag{15}
$$
For the lower bound use a uniform won pair of maximizing word tables and independent uniform payload words. Each auxiliary $(Q_i,B_i)$ is decoded from its own output. The binning sum is their joint entropy, $n(p_1+p_2)+\log L_n$. The won set need not be a rectangle of independent private messages.

For the converse all variables now denote words. Conditional on message $M_i$ and question $Q_i$, sample a dictionary assigning a payload to each possible answer from its conditional law, independently of the actual answer and seeds. Looking up the actual answer preserves the marginal law. Given the dictionary and actual answer, a competitor at distance $l$ collides with probability at most $2^{-p_i l}$. Summing over competitors including the true answer gives expected list size at most $2^{n\kappa_i}$. The mean log list size bounds the remaining answer entropy. Removing the dictionary from the conditioning of the masked word therefore gives
$$
 H(Z_i\mid S_i,M_i,Q_i)\ge H(A_i\mid M_i,Q_i)-n\kappa_i.
$$
Put $D_i=(Q_i,A_i)$. The information for message $i$ is at most $n(p_i+\kappa_i)+H(Q_i)-H(D_i\mid M_i)$. Independence gives
$I(D_1;D_2)\le I(M_1,D_1;M_2,D_2)\le\sum_i H(D_i\mid M_i)$.
Summing leaves the legal-record inequality above, proving (15) by vanishing error. Increasing $p_i$ drives both errors effectively to zero. A broadcast algorithm would compute $\Gamma$, and refining intervals until strictly on one side of the given cut would decide halting. Unlike testing equality, this last search is guaranteed to finish by the two strict alternatives.

### 7.4. A conditional relative gap without a bound on answer length

**Input (W).** Use the unweighted part of [BC, (19)]: effectively from a machine obtain a Boolean test on independent uniform binary questions of widths at most $w=2^{2052}k$, for a power of sixteen $k\ge2^{48}$. Write $a=2^{-36}k$. For the maximum all-win probability $v_n$, halting gives some $v_n>2^{-2kn}$; nonhalting gives $v_n\le2^{-(2k+a)n}$ for every $n$. This is a separate quantitative input. Pad questions to width $w$ by unused bits, which can be frozen or ignored. An empty legal relation can be replaced by acceptance only on the all-zero question pair.

Use the masks of (15) with $p=4k$ bits on each arm. For the acceptance indicator $H$, let $H_\theta=\theta+(1-\theta)H$, $\theta=2^{-p}$, extending $v_n$ to the maximum mean product of site weights. The won-pair lower bound and the following upper bound give
$$
 2p+2w+n^{-1}\log v_n(H)\le J_n^*/n
 \le 2p+2w+n^{-1}\log v_n(H_\theta).                         \tag{16}
$$
For the upper bound condition on each satellite and question word $(U_i,Q_i)$ and draw an independent posterior copy of the answer and payload. With $A_i$ the actual answer and $\widehat A_i$ the copy, put $Z_i(b)=\mathbb E[\theta^{d_H(b,\widehat A_i)}\mid U_i,Q_i]$, counting unequal sites. Given the actual answer and payload, the mean collision probability over the matrices is at most $Z_i(A_i)$, even for a prescribed payload shift. Convexity of negative log bounds the conditional masked-word entropy given satellite, questions and matrices below by $-\mathbb E\log Z_i(A_i)$. Thus the score is at most
$$
 2np+\sum_i I(U_i;Q_i)-I(U_1;U_2)+\mathbb E\log(Z_1Z_2).
$$
Given the true legal records the product $Z_1Z_2$ is at most the expected product of $H_\theta$ on the independent guesses: failure requires at least one changed answer. The information terms equal $H(Q)-H(Q\mid U)-D_2(P_{U\mid Q}\Vert\prod_i P_{U_i\mid Q_i}\mid P_Q)$. Drop $-H(Q\mid U)$ and apply log-sum first over satellites using the product kernels, then over question words. The resulting mass is at most $2^{2nw}v_n(H_\theta)$ by averaging local random tables. This proves (16).

On nonhalting, expansion over subsets and freezing other questions give $v_n(H_\theta)\le(2^{-2k-a}+2^{-p})^n\le2^{-(2k+a-1)n}$. Put $R=2w+2p-2k$, add $L=10R$ common components as in (14a), and take equal integer pipes with sum $s=11R-a/2$. On halting a base sum $R$ plus the common stream fills both pipes with $a/4$ to spare on each. Otherwise $\lambda\ge a/2-1\ge a/4$. Each independent matrix row and masked bit costs at most one in (13a); each pad costs three per arm. Thus $A\le2p+6L\le61R$ and
$$
 \sigma\ge a^2/(8192R)>2^{-4197}s
$$
using $R<2^{2054}k$. This is one reduction, not a search over groupings of an unspecified strict loss.

To make rows positive, independently reset each arm to uniform with probability $\epsilon=2^{-2100}$. Hiding the reset pattern costs at most $nh_2(\epsilon)$ bits. Given the pattern, condition on retained outputs and use memorylessness to bound the loss per erased site by the marginal capacity, at most $w+p+L$ since the matrix seeds are independent. Thus the per-use loss on either arm is at most $1+\epsilon(w+p+L)<a/8$. Applying (11b) to independent messages preserves saturation on the high branch. Local degradation cannot increase diamond capacity on the low branch. The joint information on uniform pad inputs has margin greater than $R/4$ before the reset by the $9/8$ bound, and the two pad losses sum to at most $2+6\epsilon L<R/4$. The mixed cuts have larger margins. Each product row dominates $2^{-4200}$ times the uniform law; using the dense exits in Section 7.2 gives $2^{-4204}$ for the full four-node table.

The low-branch broadcast distance remains at least $a/4$ by degradation. Thus the relative shortfall in (14d) is at least $(a/(72s))^2>2^{-4202}$, even before converting to the three-sender symmetric test at a cost of a factor three. In particular relative accuracy $2^{-4212}$ would distinguish the two branches for either the diamond or that symmetric test. All of these proportional gaps use (W), not just (BR) or (B). They give no numerical gap for programmable noiseless graphs.

### 7.5. A fixed shape with a varying separation

Here the output alphabets each have just seventeen symbols. Unlike (14a), the construction cannot multiply the alphabet to adjust the desired rate. It adds one input letter whose erasure frequency differs from that of the data letters. We give the comparison hypothesis explicitly because a fixed-shape hardness statement for the **sum** alone does not place the point $(4,4)$ on the correct side of the region.

**Input (P).** Use the unweighted specialization of [BC, Section 8.1, (35)]. Questions are independent uniform three-bit strings. A report is a dummy or a three-bit answer and a mode in $[M]$, $M=7218$. Write $g=2^{-56}$ and $e_0=2^{-64}$. From a machine obtain effectively $d=49152k$ for a positive integer $k$, $\delta=2^{-d}$, a dyadic $0<r<g/16$ and computable weights $W_m\in[1-e_0,1+e_0]$ depending on the questions and answers. Define a site weight
$$
 \Phi_s=
 \begin{cases}
  1 &\text{two dummies},\\
  1-g &\text{one dummy},\\
  2^{-s}W_{m_1}(1-g)^{1_{\{m_1\ne m_2\}}} &\text{two active reports}.
 \end{cases}
$$
On nonhalting, $v_j(\Phi_{r-\delta})\le1$ at every length, with each local table free to choose its own activity pattern from its entire question word. On halting, for some length $l$ and all-active local tables with fixed common modes, $l^{-1}\log Z\ge r+4\delta$, where $Z=\mathbb E_{\rm unif}\mathcal W$ and $\mathcal W$ is the product of the unpriced weights $W_m$. We use neither a bound on $l$ nor a test recognizing that the search for it has failed.

**Theorem 10 (conditional on P).** Put $j_0=2d+16$, $L=2^{j_0}$, $\xi=2^{-L}$ and $\gamma=\delta^2\xi/256$. There is an effective reduction to positive dyadic product rows with
$$
 (|\mathcal X|,|\mathcal Y_1|,|\mathcal Y_2|)=(118259969,17,17),
 \qquad c=(4,4),\qquad
 \begin{cases}
 D=8 &\text{on halting},\\
 D\le8-\gamma^2/1024 &\text{on nonhalting}.
 \end{cases}                                                   \tag{17}
$$
The cut bound is eight with a strict witness for the other cuts. Thus exact saturation and requested-precision evaluation are impossible under (P), even at this shape. The probability precision and the requested accuracy **vary**.

**Proof: the rows.** For the broadcast analysis couple the two erasures identically; use independent erasures on the physical product hop. Each retained arm sees three question bits $Q_i$ and a bit $G_i$; the remaining output symbol is the erasure. Given the input, native bit noises and the common erasure are independent.

1. An ordinary idle input supplies both questions and two carrier bits. The reports are dummy. The native letters are sent unchanged, with erasure probability $\xi$.
2. An active input supplies the same data, both answers and **one** common mode. Index each local active report $T$ by $j\in\{0,\ldots,8M-1\}$. Flip the carrier with probability $p_T=1/4+j/(64M)$ and put $h_T=h_2(p_T)$. For $h=h_{T_1}+h_{T_2}+\log W_m-r$ choose dyadic $\widehat h\in[1,3]$ with $|\widehat h-h|\le\delta/16$. This is effective since $h_2(1/4)>3/4$ and $p_T<3/8$. Erase with probability $q=\widehat h/L$.
3. A single extra input, called the command, erases with probability $q_*$ and otherwise generates independent uniform native letters. Its reports are dummy. Its questions are fresh even given the entire input and erasure words.

This gives $4\cdot8^2+4\cdot8^4 M+1$ inputs. Write $d_2$ for binary divergence in bits. Choose dyadics $2\xi<\pi<16\xi$ and $4/L<q_*<16/L$ so that both
$$
 b_o=8(1-\xi)+d_2(\xi\Vert\pi),\qquad b_*=d_2(q_*\Vert\pi)
 \quad\text{belong to }(8-2\gamma,8-\gamma).                  \tag{18}
$$
At $\pi=2\xi$ the first divergence is at most $4\xi$; at $16\xi$ it is at least $-4\xi+15\xi$ by $\log(1+u)\ge u/(1+u)$ for $u\ge0$. Once $\pi$ is fixed the second divergence is at most $4+32\xi$ at $4/L$, and at least $15-64/L$ at $16/L$, using $L-4\le\log(1/\pi)\le L$. Continuity and enumeration of strict interval certificates suffice. No exact inversion of an entropy function is used.

**The nonhalting bound.** For upstream auxiliaries $U_1,U_2$ the score $J=H(U_1,U_2)-\sum_iH(U_i\mid Y_i^n)$ is the information of the pair in the common erasure pattern plus the mean conditional score on retained letters. The first term is at most the expected sum of row divergences to $\mathrm{Bern}(\pi)$, by data processing and the product reference law. Fix a pattern retaining $l$ sites; use conditional quantities until the pattern is averaged out. Let $b$ be the expected number of retained commands.

On arm $i$ condition further on $U_i,Q_i$ (word notation). Let $R_i$ record the true reports $T_i$, carriers and command indicators. Given the record the bit word $G_i$ has its product row, with fair bits on commands. Draw another record independently from the posterior given $G_i$ in this context, and let $\widehat T_i$ be its report part. With $B_i=I(R_i;\widehat T_i\mid U_i,Q_i)$ and $\chi=1-2^{-51}=1-32g$,
$$
 H(G_i\mid U_i,Q_i)\ge
 \mathbb E\sum h_{\rm row}+B_i
       -(\log\chi)\mathbb E d_H(T_i,\widehat T_i).             \tag{19}
$$
Here row entropy is zero on ordinary inputs, one on commands and $h_T$ on active inputs. Indeed, in each context $I(R;G)=I(R;\widehat R)+I(R;G\mid\widehat R)$. By exchangeability the last term is the mean of the two divergences of the conditional bit law given both records to their respective rows $P,Q$. Their half-sum is at least $-\log\sum_z\sqrt{P(z)Q(z)}$ by comparison with normalized $\sqrt{PQ}$. Pairs with disjoint supports never occur. Affinities multiply. At distinct reports the bit rows have total variation at least $2^{-25}$, by the active spacing and its reflection and the separation from noiseless or fair rows. Thus their affinity is at most $\chi$ by $\mathrm{TV}^2\le2(1-\mathrm{affinity})$, proving (19).

Generate the two induced report kernels independently given actual inputs, questions and auxiliaries. For $A_i=(Q_i,\widehat T_i)$,
$$
 I(A_1;A_2)\le I(U_1;U_2)+
       \sum_i[H(Q_i\mid U_i)+B_i]-6b .                       \tag{20}
$$
Enlarge each side by its auxiliary. In the subtracted $H(A_1,A_2\mid U_1,U_2)$ condition further on all true inputs. This leaves six fresh question bits per command and the sum of the two report-kernel entropies. These latter entropies subtract from $H(\widehat T_i\mid U_i,Q_i)$ to give $B_i$.

The true $\Phi_{r-\delta}$ times $\chi$ per changed report is at most the guessed factor. For a change use
$(1+e_0)(1+g/8)(1-32g)<(1-e_0)(1-g/16)(1-g)$; otherwise the factors agree. Expand the retained score, using $H(G_i\mid Q_i)\le l$, (19) and (20). Adding $h+\delta$ at active sites cancels the two row entropies there, leaving the log of the true factor, while fair command bits subtract a further $2b$. Hence
$$
 \begin{aligned}
 J_{\rm ret}+\mathbb E\sum_{\rm retained\ active}(h+\delta)
 &\le 2l-8b+\sum_i H(Q_i)-I(A_1;A_2)
              +\mathbb E\log\Phi_{r-\delta}^{[l]}(\text{guesses})\\
 &\le 8l-8b+\log v_l(\Phi_{r-\delta})\le8l-8b .
 \end{aligned}
$$
Here $[l]$ denotes the product over sites. For the second inequality write the entropy terms as $H(A_1,A_2)-\sum_iH(\widehat T_i\mid Q_i)$ and apply log-sum to the weight times $\prod_i P(\widehat T_i\mid Q_i)$. Its total mass is at most $2^{6l}v_l$ by independent random tables. This does not require the actual questions to be independent. Empty retention has score zero.

Average over patterns and add the erasure information **once**. Ordinary and command contributions are bounded by their respective numbers in (18). An active contribution is at most
$$
 (1-q)(8-h-\delta)+d_2(q\Vert\pi)
 \le8-15\delta/16+32\xi<8-2\gamma ,
$$
since $q\log(1/\pi)\le\widehat h$. Thus $J_n^*/n\le8-\gamma$ for every $n$ on nonhalting.

**A balanced high point.** Mix uniform ordinary inputs with commands of probability $\omega=(\pi-\xi)/(q_*-\xi)$. Put this choice into a common auxiliary (the cloud of Section 6.1); take independent uniform private letters on ordinary inputs and constants on commands. The erasure marginal is $\mathrm{Bern}(\pi)$. The private sum plus cloud information in the erasure is $(1-\omega)b_o+\omega b_*>8-2\gamma$. Each conditional private rate is at most $4(1-\xi)$.

For an all-active witness of length $l$ tilt uniform questions by $\mathcal W/Z$ and use the local question words and independent fair carrier words as private auxiliaries. Without erasures the private score is
$$
 H(Q_1,Q_2)+2l-\mathbb E\sum(h_{T_1}+h_{T_2}),\qquad
 H(Q_1,Q_2)+\mathbb E\log\mathcal W=6l+\log Z .
$$
The erasures cost at most $24l/L$ bits since the missing positions are known. The divergence of the active erasure law to $\mathrm{Bern}(\pi)^{\otimes l}$ is at least $\mathbb E\sum\widehat h-l(12/L+h_2(3/L))$ by cross-entropy and subadditivity. The score plus this divergence exceeds $l(8+2\delta)$: the gain is at least $4\delta$ per use, the rounding cost at most $\delta/16$, and $(3j_0+42)/L<\delta/16$ bounds the other losses. Each individual private information per use is at most $4+h_2(3/L)-(1-3/L)h_2(1/4)<4-4\xi$, by conditioning the negative entropy on the input.

Use an active block with probability $\tau=\delta\xi/16$, otherwise $l$ independent idle uses. Take many independent such blocks, permute all positions uniformly in common, and put the permutation, block choices and idle command choices into the cloud. Conditional private scores add. The erasure information of the cloud is the expected conditional divergence to the reference product minus the aggregate divergence. After permutation the erasure word is uniform given its number of ones. The entropy of the count is sublinear and its fraction tends to $(1-\tau)\pi+\tau\bar q$ by independent blocks, with $\bar q$ the active mean. Thus the aggregate divergence per use tends by binary type counting to
$d_2((1-\tau)\pi+\tau\bar q\Vert\pi)\le\tau^2(\bar q-\pi)^2/(\pi(1-\pi)\ln2)\le2\tau^2/\pi$.
This loss is independent of the witness length. The private plus splittable rate in the limit is at least
$$
 (1-\tau)(8-2\gamma)+\tau(8+2\delta)-2\tau^2/\pi\ge8+29\gamma .
$$
Each private corner before splitting has coordinates below four, so the common stream fills both deficits to $4+8\gamma$. A sum bound alone would not imply this.

**Physical cuts and smoothing.** On the product hop use command probability $t=2\xi$ and otherwise independent uniform ordinary data. For $m=1,2$ put $P_z=\mathrm{Bern}(z)^{\otimes m}$. The information to $m$ arms is
$$
 4m(1-t)(1-\xi)+tm\,d_2(q_*\Vert\xi)
         -D_2((1-t)P_\xi+tP_{q_*}\Vert P_\xi).
$$
Indeed the retained letters look independently uniform under either mode, but only ordinary inputs supply their data. The middle divergence exceeds $8-2\gamma$ since $\xi<\pi<q_*$. The last term is at most $t\,\mathbb E_{P_{q_*}}\log(1+tP_{q_*}/P_\xi)$ by concavity on the other branch. On zero, one or two erasures the logarithm is bounded by $2t,2,L+2$ respectively. Thus the expectation is at most $4\xi+4q_*+(L+2)q_*^2<1$, and the information exceeds $4m+\xi$.

Approximate each marginal by positive dyadics within total variation $\theta=(\gamma/64)^2$ and take their product. The Section 7.1 loss per arm is at most $4\sqrt\theta+5\theta<\gamma/8$. The strict cuts persist, the high point still fills both pipes, and the low broadcast sum is at most $8-\gamma/2$. Now $A\le32$ in (13a) by using one component per arm. Taking $t=\gamma/256$ gives $\sigma\ge\gamma^2/1024$ on the low branch, also bounding $u$ from below there. This proves (17). $\square$

At this same fixed shape **each fixed positive gap** at the exit cut has a decision procedure in the nonuniform existence sense. The two alternatives $\sigma=0$ and $\sigma\ge g$ imply $\lambda=0$ and $\lambda\ge g$, respectively. Broadcast continuity gives a finite rational net on which finitely many values of $\lambda$ to within $g/8$ could be hardwired. This does not generate the lists as $g$ varies. Under (P) a uniform generator for all dyadic gaps would contradict (17). The fixed-shape conclusion transfers also to a fixed four-node network shape with the positive exits of Section 7.2.

## 8. Boundaries and open questions

**Noiseless graphs.** Theorems 6 and 7 distinguish non-enumerability of AE from the unresolved enumerability of its complement. The latter, numerical computability on all distributed noiseless DAGs, and any unconditional fixed-gap impossibility for those DAGs are not settled here. The two-session threshold grows; the many-session power construction does not give a two-session relative gap. A reduction taking halting to the existence of an AE member of a finite list and nonhalting to none would suffice even without a displayed gap: enumerating non-AE for every member would enumerate nonhalting. The reduction in Theorem 6 has the other polarity.

**Why a finite action does not immediately give a noiseless gap.** In Appendix A the tested branch can vary from vertex to vertex. For example, with $a=(12)$ and $g=(13)(24)$ exactly one of $a,g^{-1}ag$ fixes each of the four points; neither word is globally the identity. Also, swapping two disjoint $r$-bit chunks of an $r^2$-bit word ($r\ge2$) has normalized rank distance $1/r$ from identity but moves a fraction $1-2^{-r}$ of words. A normalized entropy or dimension error does not bound the fraction of whole symbols changed.

There is a useful one-way translation of the aligned tests of [G1, Section 6]. Suppose a finite permutation action has a central fixed-point-free involution $J$, and each readable involution preserves every pair $\{x,Jx\}$. Over a finite field of odd characteristic restrict to the negative eigenspace of $J$, of dimension $N$ for $2N$ points, and write $P_g$ for the restricted action. For independent uniform vectors $X_1,X_2,X_3$ in that space set $g_{ij}=X_i-P_gX_j$, measuring entropy in units of $N\log |F|$. Then $P_J=-I$ and $(gh)_{13}=g_{12}+P_g h_{23}$. If $\theta=\mathrm{rank}(P_s-I)/N$ for an involution $s$, subtraction of rows and complementary eigenspaces give
$$
 H(e_{12},s_{12})=1+\theta,\quad H(J_{12},s_{12})=2-\theta,\quad
 I(e_{12};J_{12}\mid s_{12})=0 ,
$$
where $e$ is the identity. For readable $s_a$ a sign pattern specifies $g_a=J^{\gamma_a}s_a$. In the basis of pair differences these actions are diagonal. If a word $w$ fixes each point of each selected pair, then $\bigcap_a\ker(P_{g_a}-I)\subseteq\ker(P_w-I)$. Equivalently $H(w_{12}\mid e_{12},((g_a)_{12})_a)=0$, by subtracting $e_{12}$ and factoring the last linear map through the others.

These equalities alone do not reconstruct an aligned action. For instance
$$
 A=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
 B=\begin{pmatrix}1&1\\0&-1\end{pmatrix}
$$
are involutions with the same positive eigenspace, so the corresponding positive-branch recoveries hold in both directions. But $\mathrm{rank}(A-B)/2=1/2$, $(AB-I)^2=0\ne AB-I$, and their negative eigenspaces differ. This refutes the **one-branch inference**, not a test imposing all branches. Nor does acting on all nonzero vectors restore alignment: for eigenspace dimensions $c_0,c_1$ over $q$ letters, the fraction with both components nonzero is $(q^{c_0}-1)(q^{c_1}-1)/(q^{c_0+c_1}-1)$. On all of them the involution sends the vector to neither itself nor its negative. A converse giving an effective separation for unrestricted entropies is missing.

**A four-choice reader is not determined by its entropy table.** Let $S$ be uniform on four letters, independent of four independent fair bits $D_i$, and $Y=D_S$. Binary linear block maps can approximate the normalized entropies of **all** subsets of these six variables without approximating the read. For $|A|=a$ put
$$
 m_a=H(Y\mid D_A)-(1-a/4),\qquad \delta_a=m_a-m_{a-1}\quad(1\le a\le4).
$$
Here $m_0=0$. The increments are nonincreasing by submodularity and symmetry, and nonnegative because $I(Y;D_i\mid D_A)\le I(Y,S;D_i\mid D_A)=1/4$ for $i\notin A$. With $\delta_5=0$, $c_j=\delta_j-\delta_{j+1}$, one has $m_a=\sum_j c_j\min(a,j)$, $m_1\le1/4$, $m_4\le1$.

For $4\mid n$ use fresh selector bits as coefficients of $\lfloor nc_j/2\rfloor$ independent polynomials of degree below $j$ over the four-element field for each $1\le j\le4$. Form four masks $M_i$ by evaluation at the four field points, padded with zeros to $n/4$ bits. This uses at most $nm_4$ bits, and $a$ evaluations have rank $\min(a,j)$ per polynomial. Thus $0\le nm_a-H(M_A)\le20$. Concatenate the first quarter of each $D_i^n$ XOR its mask. Given $S^n,D_A^n$ the output entropy is $n(1-a/4)$; given just $D_A^n$ it increases by $H(M_A)$. These are all the entries needed.

Yet the data dependence factors through an $n$-bit word $L(D)$ formed before seeing the selector, even with arbitrary separate block relabelings. Four cyclic shifts of a selector word read the whole table. For the genuine read this gives $4H(Y^n\mid L,S^n)\ge H(D\mid L)\ge3n$. A prediction with mean bit error $p$ would give $h_2(p)\ge3/4>h_2(1/5)$, the strict inequality following from $5^{20}<2^{47}$. Thus the limiting profile alone does not force even mean bit error at most $1/5$. This does not exclude constructions with further coupled reads.

**Noisy networks.** The numerical conclusions concern uniform algorithms, not a particular table with a noncomputable value. The converse in Section 6 uses separate relay decisions: pooling observations before compression, making one relay the destination, or allowing feedback changes the model. Theorem 9 alone gives neither a fixed-alphabet theorem nor a multiplicative impossibility for diamonds. Appendix A gives a separate sum-rate obstruction. It does not supply the broadcast theorem, and the random observations there cannot be replaced by programmable unit edges.

## Appendix A. Two encoders with strictly causal generalized feedback

**Input (FA).** From a machine one can effectively obtain a finite list of words in permutation generators and their inverses, a Boolean predicate of the bits saying which words fix the current vertex, and a rational $0<\eta\le1$. On halting there is a finite nonempty permutation action passing at every vertex; otherwise in **every** such action at least an $\eta$ fraction of vertices fail.

The precise external route to this input is [G2, Theorem 1.1] and [G1, Definitions 6.5 and 7.1, Theorem 7.3 and proof of Corollary 7.5]. The former supplies a perfect aligned permutation strategy commuting along edges versus synchronous quantum value at most $1/2$. The latter converts this to perfect success for a finitely described subgroup strategy versus loss at least $1/(2C\Lambda^4 2^{6\Lambda})$ in sofic value, with positive game width $\Lambda$ and a universal constant $C$. A fixed integer upper bound on $\max(1,C)$ suffices for existence of a computable rational loss. Unroll the finite sampler and its adaptive word queries; take the union of the queried words and conjoin the tests on all positive-probability branches of the sampler, respecting the decision trees. Stabilizer membership at a uniform vertex of a finite action is fixation. Perfect finite success therefore gives the conjunction at every vertex; its failure probability dominates the original average loss. We use exactly (FA), independently of (B).

**Theorem A.1 (conditional on FA).** There is a computable map to finite dyadic two-encoder memoryless channels with a common decoder and a printed positive integer $B$ such that
$$
 \begin{array}{ll}
 \text{halting:}& C_{\rm sum}^{(0)}=C_{\rm sum}=B,\\
 \text{nonhalting:}& C_{\rm sum}^{(0)}\le C_{\rm sum}\le B-1 .
 \end{array}                                                   \tag{A1}
$$
Here the superscript denotes zero error and the other value uses vanishing average error. The same alternatives hold for the first axis: on the high branch the second message can be constant. Hence the obstruction includes a one-message network with a source and helper receiving different correlated observations. Each encoder uses only its independent message and its **past** local observations. The converse must charge any information sent by the helper's own message; fixing it would prove only an axis bound.

### A.1. Encoding word tests by matching labels

Write words in traversal order. Add a clock generator $c$ and replace each positive letter $a$ by $ac^{-1}$, each inverse by $ca^{-1}$. Any model now induces the old permutations $c^{-1}\circ a$, preserving the negative alternative. In the positive alternative make $q\ge2$ layers of the old model. Every generator advances a layer cyclically, applying its old permutation, and $c$ only advances. The substituted words act as before within each layer. Let $\mathcal W$ be the substituted list, $g$ the new generator count, and put
$$
 s=1+|\mathcal W|+\sum_{v\in\mathcal W}|v|,\qquad
 \alpha=\eta/(32gs),\qquad b=\lceil8s(g+2)/\eta\rceil .
$$

Each use represents a vertex with a positive and a negative port per generator. Encoder 1 supplies a $b$-bit challenge $z$, a registry $R(v)$ of (challenge, color) pairs for all suffixes including the empty suffix, and proposed fixation bits. There are $2|\mathcal W|+1$ colors. Require the empty challenge to equal $z$, the proposed bits to pass, each claimed fixed endpoint to have the root challenge, and each claimed moving endpoint to have a different color from the root.

On success the two labels for generator $a$ contain its name and the following lists in a fixed suffix order. For a link from $i$ to $j$, the entries compared are
$$
 \begin{array}{c|cc}
 \text{suffix}&\text{positive at }i&\text{negative at }j\\ \hline
 av&R_i(av)&R_j(v)\\
 a^{-1}v&R_i(v)&R_j(a^{-1}v).
 \end{array}
$$
Failure gives special labels distinguished by sign and generator, so no link incident to a failure agrees. Number all labels $1,\ldots,L$, padding to $L\ge2$. In a perfect model, greedily color the graph joining distinct tested endpoint pairs: each word is a permutation, so the degree is at most $2|\mathcal W|$. Recording the genuine endpoints makes all labels agree along the action links, for **every** challenge word.

**Matching bound.** Let $Z$ be the $n$ challenges and $X$ any random tape with $H(Z\mid X)\ge nb-(1+g)n$. Repeat each port $P$ times with its label; put $Q=gn$ and $N=PQ$. On the negative branch, every bijection of the $N$ positive to the $N$ negative ports chosen as a function of $X$ alone has expected mismatch count at least $16\alpha N$.

First take $P=1$. Given $X=x$, retain the same-generator links and complete the partial bijections separately by generator. This cannot increase mismatches. With $D_{\rm bad}$ mismatched links in the resulting permutations, at most $sD_{\rm bad}$ roots fail locally or traverse a mismatched link: each fixed prefix is bijective. At all remaining roots suffix propagation gives the true endpoint entries. A fixed endpoint cannot be called moving. A moved endpoint called fixed forces equal challenges at distinct vertices.

For one tested permutation fixed by $x$, record the $n$ indicators of moved equalities. If $k$ are marked, at least $k/2$ coordinates are redundant: the selected edges form paths and cycles of length at least two, or single edges. Hence
$$
 H(Z\mid X)\le n+b(n-\mathbb E k/2),\qquad
 \mathbb E k\le 2(g+2)n/b .
$$
Summing over the words costs at most $\eta n/4$. Thus $\mathbb E D_{\rm bad}\ge\eta n/(2s)=16\alpha Q$. For replication, collapse the copies to a $P$-regular bipartite multigraph. A perfect matching exists by the neighbor-set criterion for bipartite matching; remove it and repeat. Choose the decomposition deterministically from $x$. Summing the $P$ bounds proves the assertion. Dependence on the tape is allowed; free dependence on the realized messages is not.

### A.2. Probes, channel and perfect code

Use integers and positive rational parameters
$$
 \begin{aligned}
 \ell&=\lceil\log L\rceil,\quad w=4L,\quad \tau=\alpha/(64w),
   \quad \rho=2^{-68}\tau^2,\quad m=\lceil(w+2)/\rho\rceil,\\
 J&=\lceil128/\alpha\rceil,\quad \zeta=\alpha/[8(m+w)],
   \quad P=\lceil(2+2\ell)/\zeta^2\rceil,\\
 F&=J(4m+2w),\quad h=J(m+w),\quad d=PF,\quad e=64d^2 .
 \end{aligned}                                                 \tag{A2}
$$
An $F$-bit table starts with four disjoint $Jm$-bit private chunks, one for each symbol $0,1,2,3$. For label $l$ assign weights $(0,l,w-l)$ to the three pairings $01|23,02|13,03|12$. Partition the remaining positions in order into two chunks per pairing, each of length $J$ times its weight, one per pair. Symbol $a$ reads its private chunk and all pair chunks containing $a$, hence $h$ bits. At the same label the union of two reads has size $h+Jd_l(a,a')$, where
$$
 d_l(a,a')=m\,1_{a\ne a'}+t_l(a,a')
$$
and $t_l$ is zero on the diagonal and has values $(w,w-l,l)$ on the three pairings. For different labels on the same table the union is still between $h+Jm\,1_{a\ne a'}$ and that number plus $Jw$, by the fixed private chunks. For labels $l,l'$ and a symbol permutation $\pi$, some pairing satisfies, on both of its pairs,
$$
 t_l(a,a')-t_{l'}(\pi(a),\pi(a'))\ge 1_{l\ne l'} .            \tag{A3}
$$
Indeed permutations permute the pairings; the triples have equal sum and distinct multisets for distinct labels.

In one use encoder 1 supplies the registry data, positive and negative selectors $S,R$ of $gP$ four-valued entries each, $gPh$ payload bits $U$, two lists $K^+,K$ of $g$ binary rows of length $d$, $g$ answer bits $a_j$, and $e$ data bits $W$. Hereafter $R$ denotes a selector list, not the registry. Encoder 2 supplies $g$ bundles $T_j$ of $d$ bits, each containing $P$ negative tables.

The channel generates $g$ independent uniform positive bundles $X_j$ of $d$ bits. Encoder 2 observes the bundles and encoder 1 observes only the bits $K^+_j X_j$ over the binary field, **after** the use. The channel reads positive probes $A$ from $X$ at the positive labels and selectors $S$, and negative probes $D$ from $T$ at the negative labels and selectors $R$. The decoder observes
$$
 Y=(z,S,K,D,C,W_*),\quad C=U\oplus A,\qquad
 B=b+2gP+gd+gPh+e .
$$
If $a_j=K_jT_j$ for all $j$, then $W_*=W$; otherwise $W_*$ is a fresh uniform $e$-bit word. This randomness is not fed back. All fresh draws are independent across uses.

For the positive branch order the layered model by layers. Use arbitrary $Z,S,K,W$ as data, truthful registries, and negative selectors copied along the known matching, respecting copy indices. Encoder 2 forwards each positive bundle to the matched later negative port, sending zeros in layer one. On a nonwrapping edge the tail's $K^+$ is the head's intended $K$, already known to encoder 1. The earlier observed bit answers the head's check; in layer one use zero answers. The decoder permutes the negative reads back to cancel every positive mask except those in the last layer, where payloads are fixed. This zero-error code has rate $B-gPh/q$ on the first axis. Repetition and $q\to\infty$ prove achievability in closure without changing the channel.

### A.3. Entropy accounting for both messages

Use whole-word notation for a length-$n$ code. Write $M=(M_1,M_2)$, let $X$ denote the uniform tape of $NF=Qd$ bits independent of both messages and let $E_1$ be the first encoder's $Q$ feedback bits. The two input words are determined by $(M_1,E_1)$ and $(M_2,X)$, respectively. Conditional on the messages and the tape past, each current $C$ is uniform by the distinct fresh positive bits. Thus $H(C\mid M)=Nh$. The output has $nB+Nh$ bits, so $I(M;Y)\le nB$ always.

Suppose on the negative branch that $I(M;Y)\ge n(B-1)$. Each output sublist then loses at most $n$ bits of entropy from full size and $H(Y\mid C,M)\le n$. In particular $H(D\mid C,M)\le n$. If $p$ is the mean probability a use fails a row check, conditioning additionally on $(M,X)$ leaves $nep$ fresh bits in $W_*$ on average, so $p\le1/e$. Any function of encoder 1's input word has mutual information at most $Q$ with $X$, by $M_1\perp X$. Thus
$$
 H(K\mid X)\ge Qd-2Q,\qquad H(Z\mid X)\ge nb-(1+g)n .
$$

**Bounding the helper's private information.** Given $X$, resample $2d$ independent first messages. The resulting rows and guesses form a family $\mathcal H$ of $2d$-by-$d$ binary matrices and answer columns, one per bundle position, independent of $T$ given $X$. Let the nullities be $r_j$. At most $2^{2d^2-dr}$ such matrices have nullity $r$: choose $r$ independent kernel vectors in at most $2^{dr}$ ways and place each row in their orthogonal complement. The rows alone have conditional entropy $2dH(K\mid X)$. Recording the nullities and bounding the remaining entropy gives
$$
 2d(Qd-2Q)\le Q\log(d+1)+2Qd^2-d\sum_j\mathbb E r_j .
$$
Hence $\sum_j\mathbb E r_j\le5Q$. With matrices, guesses and answer errors given, each $T_j$ lies in a fiber of size at most $2^{r_j}$. The $2dQ$ error bits have average probability at most $p$ since each bundle failure implies failure of its use. Their entropy is at most $2dQ\cdot4/\sqrt e=Q$. This proves $H(T\mid X)=H(T\mid X,\mathcal H)\le6Q$.

The negative reads are determined by $T,R$ and the $Q$ negative labels. Thus $I(M;D)\le6Q+2N+Q\ell$ by first revealing $X$. Since $H(D)\ge Nh-n$ and $P\ge\ell$,
$$
 \beta_*:=H(C\mid D,M)
 =Nh+H(D\mid C,M)-H(D\mid M)
 \le 2n+6Q+2N+Q\ell\le11N .                                 \tag{A4}
$$

### A.4. Comparing adaptive choices on a common tape

Write $\Lambda$ for the $2Q$ labels before replication. Then $2N-H(S\mid\Lambda,X)\le n+Q+2Q\ell$. At each $(X,\Lambda)$ couple $S$ to a uniform product word $V$ on four symbols by the sequential argument of (13), now with divergence from the uniform law. Attach $M_1$ from its conditional distribution. This fixes a one-copy law with
$$
 V\perp(X,\Lambda),\qquad
 \mathbb E d_H(S,V)\le\sqrt{N(2N-H(S\mid\Lambda,X))}\le\zeta N . \tag{A5}
$$
Here $d_H$ counts unequal positions. In both comparisons below take the same $X$ and the same independent $M_2$ for the two trials.

1. Given $X=x$, choose any coupling of uniform words $V,V'$. Draw the first messages independently from the corresponding kernels given $(x,V)$ and $(x,V')$.
2. Given $X=x$, first draw a common $\Lambda$ from its conditional law. Couple uniform words at $(x,\Lambda)$ and use the message kernels conditioned also on the common labels.

Both preserve the one-copy laws. A tape-dependent coupling generally destroys uniformity of the tape given the message pair. Nevertheless the two first messages are separately independent of $X$, and their conditional dependence passes through $V$ or $(V,\Lambda)$. Hence
$$
 I(X;M_1,M'_1)=I(M_1;M'_1\mid X)-I(M_1;M'_1)\le2N+2Q\ell .
$$
Condition on $\mathcal F=(M_1,M'_1,M_2,E_1,E'_1)$. The tape loses at most $2N+2Q\ell+2Q\le6N$ bits. Labels, selectors and payloads are fixed; the two trials use the same negative tables. Write $U_+,U_-$ for the numbers of distinct positions read by the two trials on the respective signs. Then
$$
 \mathbb E U_+-6N\le H(A,A'\mid\mathcal F)
 \le H(D,D'\mid\mathcal F)+2\beta_*\le\mathbb E U_-+22N .      \tag{A6}
$$
Indeed, complete the positive reads to the tape by specifying the unread bits. For the middle bound use the fixed payloads and condition each trial's cipher on its own negative read and messages as in (A4). The negative reads reveal at most their union size, with no independence assumption.

Cancel $Nh$, divide by $J$ and replace $S,S'$ by $V,V'$ using (A5). The error per coordinate is at most $28/J+2(m+w)\zeta\le\alpha$. The coarse union bounds in comparison 1 and exact same-label sizes in comparison 2 give, respectively,
$$
 \begin{aligned}
 m\,\mathbb E d_H(V,V')&\le m\,\mathbb E d_H(R,R')+(w+\alpha)N,\\
 \mathbb E\sum_i d_{l_i}(V_i,V_i')&\le
       \mathbb E\sum_j d_{l'_j}(R_j,R'_j)+\alpha N ,
 \end{aligned}                                                 \tag{A7}
$$
where $l_i,l'_j$ are the replicated positive and negative labels.

### A.5. Extracting a matching

We give the needed four-symbol estimate. From a uniform word $V$ of positive length obtain $V'$ by changing every coordinate independently to a uniform different symbol. Let $C,C'$ be independent conditional draws from the same four-valued kernel at $V,V'$, and set $p=\Pr(C=C')$. For some coordinate $i$ and permutation $\pi$,
$$
 \Pr(C\ne\pi(V_i))\le 2^{32}\sqrt p .                         \tag{A8}
$$
It suffices to treat $p<2^{-64}$. For color $a$ write $F_a=1_{C=a}$, $f_a=\mathbb E(F_a\mid V)$ and $\mu_a=\mathbb E f_a$. Decompose functions in the product of the constant and mean-zero spaces on each coordinate, writing $f^{=j}$ for the component using $j$ mean-zero factors. The transition has eigenvalue $-1/3$ on a single mean-zero factor, hence $(-1/3)^j$ on degree $j$. Eliminating degree one by $\sum_a\mathbb E F_a^2=1$ gives
$$
 p=\tfrac43\sum_a(\mu_a-1/4)^2+
   \tfrac13\sum_a\mathbb E\mathrm{Var}(F_a\mid V)+
   \sum_a\sum_{j\ge2}(1/3+(-1/3)^j)\|f_a^{=j}\|_2^2 .
$$
The last coefficients are at least $1/4$. For one color put $G=\mu_a+\sum_i G_i(V_i)$, its projection through degree one, $v_i=\mathbb E G_i^2$, $v=\sum_i v_i$. Then $\mathbb E(F_a-G)^2\le4p$, $|\mu_a-1/4|\le\sqrt p$ and $1/8\le v\le1$. The independent centered $G_i$ are bounded by one. In the sixth moment of their sum, singleton blocks vanish; the contribution for each partition with $r$ blocks of size at least two is bounded by $v^r$. Thus $\mathbb E(1+|G|)^6\le2^5(2^6+6^6)<2^{24}$. Factoring $G^2-G=(G-F_a)(G+F_a-1)$ and using the second and sixth moment bounds gives $\mathbb E(G^2-G)^2\le2^{13}\sqrt p$. Its degree-two component has squared norm $4\sum_{i<j}v_iv_j\ge2v(v-\max_i v_i)$.

It follows that the conditional expectation on a best single coordinate predicts $F_a$ in mean square within $2^{16}\sqrt p$. Rounding at $1/2$ costs at most $2^{17}\sqrt p$ in probability, since $\min(x,1-x)\le2x(1-x)$. The rounded class has mass a multiple of $1/4$ within $(2^{17}+1)\sqrt p$ of $1/4$, so it selects one symbol. Two classes on distinct coordinates would overlap by $1/16$, more than their combined errors; identical classes on one coordinate are likewise impossible. This proves (A8).

Use comparison 1 with every letter changed as in (A8). For $p_j(x)=\Pr(R_j=R'_j\mid X=x)$, the first line of (A7) gives
$$
 \sum_j\mathbb E p_j(X)\le (w+\alpha)N/m\le\rho N .
$$
Apply (A8) separately at each $x$ to the kernels of $R_j$ given $V,x$. By concavity the predictions $\pi_{x,j}(V_{i_x(j)})$ make at most $2^{32}\sqrt\rho N\le\tau N$ errors in expectation. These choices depend only on $x$ and the kernels. At each $x$ now change exactly the unreferenced positive coordinates by fixed derangements, still using comparison 1. The predictions do not change. The first line of (A7) therefore bounds the expected number of omitted coordinates by $(2\tau+\rho)N\le3\tau N$. Keep one representative of each used coordinate and reassign duplicates to missed ones. The resulting tape-dependent bijection makes at most $4\tau N$ expected prediction errors.

Finally use comparison 2. At each $(x,\Lambda)$ choose the pairing in (A3) for every matched pair of labels and its predicting permutation. Replace each $V_i$ by its partner to form $V'_i$. Both conditional marginals are uniform product words. All positive distances in (A7) include the entire $m$ term; the negative ones include at most that much. Replace only the negative $t$ terms by their predictions at cost at most $8w\tau N$ in expectation, by the two one-copy error bounds. By (A3) the expected number of mismatched labels is at most
$$
 (\alpha+8w\tau)N<2\alpha N .
$$
This contradicts the matching bound of Section A.1. The error-indicator inequality now gives (A1). Grouping as in Section 7.2 excludes any fixed finite additive accuracy under (FA), for either error convention. If positive rates at both encoders are desired on the high branch, append a separate noiseless bit from encoder 2 to the decoder, not fed back. The pair $(B,1)$ is then achievable in closure, and the sum upper bound increases by at most one bit by the chain rule. $\square$

### A.6. Positive tables for vanishing error

Independently replace each encoder's feedback vector and the sink letter by a uniform redraw with dyadic probability $p>0$. For sink width $b_Y$ choose $(1+2g)p\le[32(b_Y+1)]^{-2}$. The resulting joint law has full support. Simulating these local resets on the old channel and conditioning on the independent simulation tapes preserves the low-branch sum converse.

In the layered high-branch code each sink position depends on at most $g$ earlier raw parity bits and $g$ earlier raw bundles, not on a chain of estimates. Couple to the unperturbed code with the same messages and original tape. A mismatch requires a current sink reset or one of those earlier feedback resets. The mean mismatch $r\le(1+2g)p$ costs at most $h_2(r)+rb_Y<1/4$ bit per use to describe the original output given the new one. Since the former identifies the message, repeating this code as a point-to-point superchannel with histories restarted gives first-axis rate at least $B-1/4$ in closure. The low sum is at most $B-1$. Appending an independent positive capacity-$B$ link from encoder two, using $B$ copies of the unit channel of Section 7.1, gives symmetric rate at least $B-1/4$ versus at most $B-1/2$. Its noise is not fed back, so even conditional on the original sink output it adds at most $B$ bits per use to the sum bound. These full-support assertions concern vanishing error only.

## Appendix B. Reproducibility and formalization scope

**Finite checks.** The following files are standalone Python programs in the accompanying `verify/` directory. Run each with `python3 -B -I -O FILE --replay`. The checks use integers or exact fractions and outward Q80 bounds with native 256-bit MPFR (`libmpfr.so.6`) for nonintegral logarithms. They do not establish an asymptotic theorem or an undecidability premise.

- `nc-companion manuscript-r1-forward.py` and `nc-companion manuscript-r1-fibers.py` independently simulate the panel and reconstruct successful fibers, including lossy first edges and distinct downstream recodings. For the rank-one matroid on three parallel elements, $v=9$, $k=5$, $A_1=16$; the simple graph has 79 vertices and 136 edges.
- `nc-companion manuscript-r2-wires.py` and `nc-companion manuscript-r2-tiles.py` compare directed wiring with determining lists and tilings. They check the depth reductions, the two incompatible seven-element arrays, and the anchored powers.
- `nc-companion manuscript-r3-gates.py` and `nc-companion manuscript-r3-paths.py` compare sparse circuits with path and cut certificates and test unequal message lengths and the common helper.
- `nc05-r1-direct.py` and `nc05-r1-dual.py` test (9a), (10) and the separate block in (10b) by exhaustive gates versus linear spans and partitions. On $D_5$ the exact binary code has 256 winning pairs; replacing the three active XORs at the second output by ORs leaves 108. The two weight sums are then $1024$ and $125/8$. The programs also check the resampling inequality and a sequential coupling. With uniform two-bit input, independent flip probability $1/4$ and old parity index, the mean mismatch fraction is $9/32$ and the block conditional entropies given the input and given the fresh observation are $h_2(3/8)$ and $h_2(15/32)$.
- `nc02-r1-rank.py` and `nc02-r1-fibers.py` check the five-track padding, clones, characteristic obstruction, pricing, four-choice reader, masks and pooled parity by elimination versus fiber counts. For $f(1)=f(2)=0$, $f(12)=1$, subadditivity gives $d_f\ge1/3$, attained by the profile of two independent bits scaled by $1/3$. With $R=1,k=2$ and both forms retained for all four subsets, the example has $v=424$, $b=263$ and $\beta=b+1/3$.
- `nc-companion manuscript-r1-direct.py` and `nc-companion manuscript-r1-dual.py` check the simplex and the fractional-rank examples of Section 8 by exact matrices and probability histograms. The bounds used for the separate block are (10b), not a time-sharing estimate that would exceed its panel budget.
- `nc-companion manuscript-r1-coupling.py` and `nc-companion manuscript-r1-counts.py` compare couplings to prefix counts and verify the positive pad, grid, edge simulation and Appendix A examples. `nc-companion manuscript-r2-laws.py` and `nc-companion manuscript-r2-fibers.py` check selected laws against inverse cells, including a noninjective encoder, and independently check product predictors and positive exits.

**Lean 4 cross-reference.** The following record distinguishes reported kernel checks of named declarations from the mathematical proofs in this paper. The build and axiom reports for the checked declarations list no `sorry` and only `propext`, `Classical.choice`, `Quot.sound`. This is a cross-reference to the supplied reports, not a new build of the project.

| Module | Reported result | Extent of the correspondence |
|---|---|---|
| `IndexCoding.StorageDuality`, `CircuitGraph`, `TypeAchievability` | `storage_duality`, `quantitative_sandwich_nullity`, `beta_eq_circuitK_iff_almostEntropic`, `zeroErrorBeta_eq_circuitK_iff_almostEntropic` | (1) and the zero-deficit equivalence of Proposition 3. The checked sandwich uses $d/(m-r)$ and $(r+1+2a)d/(1+d)$, not the strengthened constants of (4). |
| `NetworkCoding.Defs` (companion manuscript) | `NetAchievableWithError`, `DiamondCapacity`, `diamond_capacity_le_sum`, `diamondCapacity_achievable`, `isValidRawDiamond_iff` | Operational definitions, raw input encoding and exit cut. A defined impossibility predicate is not a proof of it. |
| `NetworkCoding.IndexToDAG` (companion manuscript) | `computable_rawDagOfIndex`, `rawDagOfIndex_spec`, `symmetricNetCapacity_dagOfIndex`, `zeroErrorSymmetricNetCapacity_dagOfIndex`, `dagOfIndex_unit_iff`, `IndexDAG.success_le_of_gap` | Effective construction, (6)'s two capacity formulas and a finite success upper bound. Not the full finite optimum or (7). |
| `NetworkCoding.DiamondCoupling`, `DiamondSaturation` (companion manuscript) | `Diamond.sequential_pinsker`, `Diamond.fresh_entropy_sublinear`, `diamond_saturation` | Two-receiver product first hop, rational link budgets, both directions of the equality in (12). Not the selected-success or many-arm refinements. |
| `NetworkCoding.DiamondRelay` (companion manuscript) | `Diamond.near_broadcast`, `Diamond.no_grid_approximation`, `diamond_saturation_undecidable`, `diamond_numerical_uncomputable` | Direct integer-grid reduction to `K2.K2_capacity_region_uncomputable`, with no extra broadcast hypothesis in the declaration. The numerical predicate excludes a uniform dyadic scheme at requested precision. |
| `NetworkCoding.GapBridge` (companion manuscript), `NetworkCoding.MainTheorem` | Amplification and integration interfaces | No completed checks of these modules are assumed in this record. |

In particular, the fixed-error conclusion here follows by grouping in Section 7.1, not by reading a requested-precision predicate as a fixed-error predicate. The positive equal-pipe restriction, two-session constructions, recognition imports [E, W], enumeration results and Appendix A are not claimed as consequences of the listed Lean declarations.

## References and precise imports

- **[E]** G. Yashfe, [On the recognition problem for limits of entropy functions](https://arxiv.org/html/2509.06302v1#S7), Theorem 1, Lemma 40 and Section 7.2. Matroid recognition and the reverse direction for the finite disjunction.
- **[W]** L. Kühne and G. Yashfe, [On entropic and almost multilinear representability of matroids](https://arxiv.org/html/2206.03465v3), Problem 1.1, Theorems 1.2 and 2.11, Definitions 9.1, 9.4 and 9.15, Theorems 9.11 and 9.16. Finite representability, word-problem input and approximate representations.
- **[S]** F. Arbabjolfaei and Y.-H. Kim, [Three stories on a two-sided coin](https://arxiv.org/abs/1511.01050). Background on storage and index coding; (1) is proved above.
- **[P]** F. Arbabjolfaei and Y.-H. Kim, [Generalized lexicographic products and the index coding capacity](https://arxiv.org/html/1608.03689v2#S3.SS4), Section III-D, (7). Product identity.
- **[K]** A. Kupavskii and N. Terekhov, [Almost entropic matroids and $(k,L)$-systems](https://arxiv.org/html/2610.27892v1#S10), Sections 3 and 10, Theorem 10.3. Equivalence of approximation and semidecision conjectures.
- **[F]** C. T. Li, [Undecidability of network coding, conditional information inequalities, and conditional independence implication](https://arxiv.org/html/2205.11461v3#S4), Section IV, Theorems 22–23. Finite solvability, for comparison.
- **[C]** T. H. Chan and A. Grant, [Network coding capacity regions via entropy functions](https://arxiv.org/html/1201.1062v1#S3), Sections II–III. Closure order and the colocated-source theorem, for comparison.
- **[A]** R. Dougherty, C. Freiling, and K. Zeger, [Unachievability of network coding capacity](https://ieeexplore.ieee.org/document/1638532), IEEE Transactions on Information Theory 52 (2006), 2365–2372. Incompatible alphabets; the transfer in Section 5.1 is proved here.
- **[T]** S. Kamath, V. Anantharam, D. Tse, and C.-C. Wang, [The two-unicast problem](https://arxiv.org/abs/1506.01105), two-unicast reduction and exact-solvability comparison. Motivation for Section 4, not an import of either asymptotic converse.
- **[I]** M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo, and D. Suciu, [Decision problems in information theory](https://arxiv.org/html/2004.08783v2#S4.SS3), Sections 3 and 4.3. Linear and maximum-of-linear inequality problems.
- **[Bin]** A. A. Gohari, A. El Gamal, and V. Anantharam, [Two-receiver achievable region](https://arxiv.org/html/0904.4541v3#S1), (1)–(4), specialized to private messages. The needed binning argument is included in Section 6.1.
- **[BC]** [Uncomputability of the capacity region and sum capacity of the two-receiver discrete memoryless broadcast channel](../../broadcast-channel/manuscript/PAPER-BROADCAST-CHANNEL.md), Theorem 1. The import in Section 7 concerns growing finite alphabets, independent private messages and rational tables.
- **[D]** D. Gündüz, Y. Liu, and Y. Liu, [An improved upper bound on the capacity of the primitive diamond relay channel](https://arxiv.org/abs/2610.12034). Model background only, not an import of (12).
- **[N]** R. Koetter, M. Effros, and M. Médard, [A theory of network equivalence, Parts I and II](https://arxiv.org/abs/1007.1033v2), Part I. Independent point-to-point edges.
- **[G1]** L. Bowen, M. Chapman, A. Lubotzky, and T. Vidick, [Subgroup tests](https://arxiv.org/html/2408.00110v1#S7), Definitions 6.5 and 7.1, Theorem 7.3 and proof of Corollary 7.5. Finite actions and the quantitative comparison in Appendix A.
- **[G2]** L. Bowen, M. Chapman, and T. Vidick, [Undecidability for tailored games](https://arxiv.org/html/2501.00173v1#S1.Thmtheorem1), Theorem 1.1. The aligned strategy versus synchronous-value alternatives used in the route to (FA).
