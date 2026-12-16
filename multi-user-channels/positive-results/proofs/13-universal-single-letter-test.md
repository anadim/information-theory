# Polynomial-Time Up-Set Cut Test for Single-Letter Optimality and Exact Refinement-Chain Caps

This note proves two constructive structural criteria for multi-terminal entropy optimization problems:

1. **Exact polynomial-time up-set cut test (Theorem 1):** a sharp necessary and sufficient condition for replacing any joint block distribution by the product of its unchanged block marginals never to lower an unconstrained rational linear combination of joint entropies plus an additive per-letter reward, computable in polynomial time by a single maximum-weight closure (minimum s–t cut).
2. **Exact auxiliary alphabet cap for nested deterministic refinements (Theorem 2):** whenever all unbounded finite auxiliary variables in a rational linear entropy program form a deterministic refinement chain, an explicit computable finite alphabet cap preserves every feasible rate vector exactly before taking any convex hull.
3. **Independent-innovations single-letter formula (Proposition 3):** for acyclic factorized tapes with ideal-observing deterministic processors and nonnegative entropy credits, the asymptotic optimum admits an exact single-letter formula.

Finite-instance exact XOR-share indicator realizations ($d = 3$, 19 realizable up-sets including $\varnothing$, 18 nonempty) and sampled numerical sanity checks of Theorem 1 are replayed in [`../verify/check_single_letter_test.py`](../verify/check_single_letter_test.py); the Picard min-cut reduction, Theorem 2, and Proposition 3 are proved analytically below.

---

## 1. Exact up-set cut test without redesign

Let $`X = (X_1, \ldots, X_d)`$ range freely over all joint laws on $`n`$-letter words in a full $`d`$-fold finite product alphabet $`\mathcal{X}_1 \times \cdots \times \mathcal{X}_d`$ with $`|\mathcal{X}_j| \ge 2`$ for every coordinate $`j \in \{1, \ldots, d\}`$. Consider a linear combination of joint block entropies plus an additive per-letter reward,

```math
\Phi_n(P_{X^n}) \;=\; \sum_{\varnothing \neq S \subseteq [d]} a_S \, H(X_S^n) \;+\; \sum_{t=1}^n \mathbb{E}\bigl[g(X_t)\bigr],
```

where $`(a_S)_{\varnothing \neq S \subseteq [d]}`$ is an explicit list of rational coefficients and $`g : \prod_{j=1}^d \mathcal{X}_j \to \mathbb{R}`$ is any per-letter reward.

A **marginal-preserving cut** splits the block $`X^n`$ into two disjoint coordinate blocks $`(Y, Z)`$ (for example $`Y = X^m`$ and $`Z = X_{m+1}^n`$) and replaces the joint law $`P_{Y,Z}`$ by the product $`P_Y \otimes P_Z`$ of its unchanged block marginals. The additive reward $`\sum_{t=1}^n \mathbb{E}[g(X_t)]`$ depends only on single-letter marginals and is invariant under every cut, while the entropy change equals

```math
\Phi_n(P_Y \otimes P_Z) - \Phi_n(P_{Y,Z})
\;=\; \sum_{\varnothing \neq S \subseteq [d]} a_S \, I(Y_S; Z_S).
```

A family $`\mathcal{U}`$ of nonempty subsets of $`[d]`$ is **upward closed** (an **up-set**) if $`S \in \mathcal{U}`$ and $`S \subseteq T \subseteq [d]`$ imply $`T \in \mathcal{U}`$. Notice that the empty family $`\mathcal{U} = \varnothing`$ is upward closed and has sum $`\sum_{S \in \varnothing} a_S = 0`$.

### Theorem 1 (Sharp up-set cut criterion and polynomial-time test)

1. **Exact worst-case loss per bit of cut information.** Over all finite product alphabets with $`|\mathcal{X}_j| \ge 2`$, all blocklengths $`n \ge 2`$, all non-product cuts $`(Y, Z)`$ with $`I(Y; Z) > 0`$, and allowing zero loss,
   ```math
   \sup_{P_{Y,Z}:\, I(Y;Z) > 0} \max\!\left(0,\; \frac{\Phi_n(P_{Y,Z}) - \Phi_n(P_Y \otimes P_Z)}{I(Y; Z)}\right)
   \;=\; \max_{\mathcal{U}\text{ upward closed}} \left(-\sum_{S \in \mathcal{U}} a_S\right).
   ```
2. **Necessary and sufficient single-letter condition.** Replacing $`P_{Y,Z}`$ by $`P_Y \otimes P_Z`$ never decreases $`\Phi_n`$ if and only if
   ```math
   \sum_{S \in \mathcal{U}} a_S \ge 0
   \qquad \text{for every upward-closed family } \mathcal{U} \subseteq 2^{[d]} \setminus \{\varnothing\}.
   ```
   When this condition holds, $`\max_{P_{X^n}} \Phi_n(P_{X^n}) = n \max_{P_X} \Phi_1(P_X)`$ for every $`n \ge 1`$, attained by i.i.d. repetitions of an optimal single-letter law.
3. **Polynomial-time decision algorithm.** Given the explicit list of nonzero coefficients $`(S, a_S)`$, evaluating $`\max_{\mathcal{U}} \bigl(-\sum_{S \in \mathcal{U}} a_S\bigr)`$ reduces to a single maximum-weight closure problem (Picard's s–t minimum cut) on the vertex set of nonzero terms, and therefore runs in time polynomial in the size of the explicit coefficient list.

### Proof

**Upper bound (sufficiency).** Fix any joint law $`P_{Y,Z}`$ and put $`x_S = I(Y_S; Z_S)`$ for each nonempty $`S \subseteq [d]`$. By the data-processing inequality for deterministic projections, $`0 \le x_S \le x_T \le x_{[d]} = I(Y; Z)`$ whenever $`\varnothing \neq S \subseteq T \subseteq [d]`$. For every $`u \in (0, x_{[d]}]`$, the upper level set

```math
\mathcal{U}(u) \;=\; \bigl\{ S \in 2^{[d]} \setminus \{\varnothing\} : x_S \ge u \bigr\}
```

is upward closed. Writing $`x_S = \int_0^{x_{[d]}} \mathbf{1}_{S \in \mathcal{U}(u)}\,du`$ and integrating term by term gives

```math
\Phi_n(P_{Y,Z}) - \Phi_n(P_Y \otimes P_Z)
\;=\; \sum_{S \neq \varnothing} (-a_S)\, x_S
\;=\; \int_0^{x_{[d]}} \left(-\sum_{S \in \mathcal{U}(u)} a_S\right) du
\;\le\; I(Y; Z) \max_{\mathcal{U}\text{ upward closed}} \left(-\sum_{S \in \mathcal{U}} a_S\right).
```

If $`\sum_{S \in \mathcal{U}} a_S \ge 0`$ for every upward-closed $`\mathcal{U}`$, then $`\Phi_n(P_Y \otimes P_Z) \ge \Phi_n(P_{Y,Z})`$ for every cut. Splitting $`X^n`$ letter by letter yields $`\Phi_n(P_{X^n}) \le \sum_{t=1}^n \Phi_1(P_{X_t}) \le n \max_{P_X} \Phi_1(P_X)`$, while i.i.d. repetition attains equality.

**Tightness (necessity via secret-sharing indicator laws).** Let $`\mathcal{U}`$ be any nonempty upward-closed family of nonempty subsets of $`[d]`$, and let $`M_1, \ldots, M_r`$ be its inclusion-minimal elements (an antichain). Because each $`|\mathcal{X}_j| \ge 2`$, choose two distinct symbols $`\{0,1\} \subseteq \mathcal{X}_j`$ in every coordinate and take a blocklength $`n = 2r`$ split into two equal halves $`Y`$ and $`Z`$ of $`r`$ binary positions each (one dedicated binary slot per minimal set $`M_\ell`$).

Draw one uniform common bit $`B \in \{0,1\}`$. Conditioned on $`B`$, generate the two halves $`Y`$ and $`Z`$ independently as follows: for each minimal set $`M_\ell = \{j_1, \ldots, j_s\}`$, fill slot $`\ell`$ of coordinates $`j_1, \ldots, j_{s-1}`$ with independent fair bits and set slot $`\ell`$ of coordinate $`j_s`$ to their XOR with $`B`$; fill all coordinates outside $`M_\ell`$ in slot $`\ell`$ with the constant symbol $`0`$.

- If $`S \in \mathcal{U}`$, then $`S`$ contains some minimal set $`M_\ell`$, so both $`Y_S`$ and $`Z_S`$ deterministically recover $`B`$ from slot $`\ell`$; since $`Y`$ and $`Z`$ are conditionally independent given $`B`$, $`I(Y_S; Z_S) = H(B) = 1`$.
- If $`S \notin \mathcal{U}`$, then for every $`\ell \in [r]`$ the intersection $`S \cap M_\ell`$ is a proper subset of $`M_\ell`$, so its shares in slot $`\ell`$ are uniform and mutually independent of $`B`$ in both $`Y_S`$ and $`Z_S`$. Hence $`Y_S`$ and $`Z_S`$ are independent, giving $`I(Y_S; Z_S) = 0`$.

Therefore $`I(Y_S; Z_S) = \mathbf{1}_{S \in \mathcal{U}}`$ for every nonempty $`S`$, and $`I(Y; Z) = 1`$ (since $`[d] \in \mathcal{U}`$ whenever $`\mathcal{U} \neq \varnothing`$). Substituting into the cut gain gives

```math
\frac{\Phi_n(P_{Y,Z}) - \Phi_n(P_Y \otimes P_Z)}{I(Y; Z)} \;=\; -\sum_{S \in \mathcal{U}} a_S,
```

matching the upper bound exactly. (When $`\mathcal{U} = \varnothing`$ maximizes the right-hand side, the maximum is $`0`$, and any positive-information cut—such as copying one fair bit into both halves so $`I(Y; Z) = 1 > 0`$—attains $`0`$ after clipping at zero by the upper bound above.)

**Polynomial-time reduction (Picard maximum-weight closure).** Restrict the poset to the vertex set $`V = \{S \neq \varnothing : a_S \neq 0\}`$ of explicitly listed nonzero terms, assigning each $`S \in V`$ weight $`w(S) = -a_S`$ and adding a directed implication arc $`S \to T`$ whenever $`S \subsetneq T`$ in $`V`$. Construct an s–t flow network on $`V \cup \{s, t\}`$:

- for each $`S \in V`$ with $`w(S) > 0`$, add arc $`s \to S`$ of capacity $`w(S)`$;
- for each $`S \in V`$ with $`w(S) < 0`$, add arc $`S \to t`$ of capacity $`-w(S)`$;
- for each implication arc $`S \to T`$, assign capacity $`C_\infty = 1 + \sum_{R \in V} |w(R)|`$.

Because the empty selection $`A = \varnothing`$ has cut capacity $`W_+ = \sum_{S \in V : w(S) > 0} w(S) < C_\infty`$, any **minimum** s–t cut $`(A \cup \{s\}, \bar{A} \cup \{t\})`$ crosses no implication arc leaving $`A`$, so $`A`$ is upward closed in $`V`$ and its capacity equals $`W_+ - \sum_{S \in A} w(S)`$. Conversely, every upward-closed subset $`A \subseteq V`$ extends to an upward-closed family $`\mathcal{U} = \{T \subseteq [d] : \exists S \in A,\; S \subseteq T\}`$ with identical weight $`\sum_{S \in \mathcal{U}} (-a_S) = \sum_{S \in A} w(S)`$ because all sets outside $`V`$ have coefficient $`0`$. Thus the maximum closure weight equals $`\sum_{w(S) > 0} w(S) - \operatorname{mincut}(s, t)`$, computable in polynomial time in $`|V|`$ and the bit-length of the rational coefficients. Note that failing this universal cut test does not by itself prove hardness: for example, $`-H(X^n)`$ fails the cut test while still having maximum value $`0`$. $`\square`$

---

## 2. Exact auxiliary alphabet cap for nested deterministic refinements

Consider an entropy program with:

- a bounded tuple $`V = (V_1, \ldots, V_v)`$ of joint alphabet size $`D`$, possibly with a prescribed bounded marginal $`P_V`$;
- unbounded **finite** auxiliary variables $`U_1, \ldots, U_\ell`$ forming a deterministic refinement chain $`U_0 \preceq U_1 \preceq \cdots \preceq U_\ell`$, where $`U_0`$ is constant and $`U \preceq W`$ means $`H(U \mid W) = 0`$;
- a bounded rate box $`[0, B]^d`$; and
- a finite disjunction of systems of weak rational linear inequalities in the rates, joint entropies of subtuples of $`(V, U_1, \ldots, U_\ell)`$, and rational constants (with no other predicates on the unbounded alphabets).

### Theorem 2 (Computable exact alphabet cap before convexification)

Under the chain constraint $`U_0 \preceq U_1 \preceq \cdots \preceq U_\ell`$, there is an explicit computable alphabet cap $`N_i`$ for each auxiliary $`U_i`$ that preserves **every feasible rate vector exactly before taking any convex hull**, even with signed entropy coefficients and without assuming strict feasibility.

### Proof

Write $`h_i = H(U_i \mid U_{i-1})`$ and $`t_{i,S} = H(V_S \mid U_i)`$ for $`1 \le i \le \ell`$ and $`S \subseteq [v]`$. Because $`U_0 \preceq U_1 \preceq \cdots \preceq U_\ell`$, every joint entropy whose finest auxiliary variable is $`U_i`$ expands linearly as

```math
H(U_{i_1}, \ldots, U_i, V_S) \;=\; \sum_{j=1}^i h_j \;+\; t_{i,S}.
```

**Step 1 (Top-down Carathéodory pruning without raising entropy).** Represent the chain $`(U_1, \ldots, U_\ell)`$ as a rooted probability tree of depth $`\ell`$. Work top down from level $`i = 1`$ to $`\ell`$. At each parent node of level $`i - 1`$, fix the conditional subtrees below its children and preserve:

- the conditional distribution of $`V`$ (at most $`D - 1`$ equations plus normalization $`= D`$),
- the mean of every descendant conditional entropy $`t_{j,S}`$ for $`j \ge i`$ and $`S \subseteq [v]`$ (at most $`(\ell - i + 1)2^v`$ equations), and
- the mean of every deeper local branching entropy $`h_j`$ for $`j > i`$ (at most $`\ell - i`$ equations).

This is a system of at most

```math
b_i \;=\; D + (\ell - i + 1)2^v + \ell - i
```

linear equations in the child probability weights. Whenever a parent has more than $`b_i`$ children with positive weight, pick a nonzero vector in the null space of the constraint matrix and move the child weights to a boundary point where one child reaches weight $`0`$. Because Shannon entropy is concave on the simplex, at least one of the two boundary directions along the line segment does not increase the parent's local branching entropy $`h_i`$. Delete the zero-weight child and repeat until every parent at level $`i - 1`$ has at most $`b_i`$ children. Subsequent pruning at deeper levels preserves all ancestor node marginals and earlier weights. Relabeling nodes by root-to-node paths yields a pruned tree preserving the exact marginal of $`V`$, all $`t_{i,S}`$, and producing pruned increments

```math
0 \;\le\; h_i^0 \;\le\; \min\bigl(h_i,\, \log_2 b_i\bigr).
```

**Step 2 (Restoring signed inequalities via bounded independent padding).** Reducing $`h_i`$ to $`h_i^0`$ could violate inequalities with negative entropy coefficients. Fixing the feasible rate vector and all preserved values $`t_{i,S}`$, write the original weak rational inequalities in the increment vector $`y = (y_1, \ldots, y_\ell)`$ as $`A_0 y \le b_0`$, and explicitly adjoin the lower-bound inequalities $`-y \le -h^0`$ to form the augmented linear system

```math
\widetilde{A} y \le \widetilde{b}, \qquad
\widetilde{A} = \begin{pmatrix} A_0 \\ -I_\ell \end{pmatrix}, \qquad
\widetilde{b} = \begin{pmatrix} b_0 \\ -h^0 \end{pmatrix}.
```

The rational matrix $`\widetilde{A}`$ has full column rank $`\ell`$ and depends only on the program syntax, and every entry of $`\widetilde{b}`$ satisfies $`|\widetilde{b}|_\infty \le M`$ for an explicit computable integer $`M`$ determined by the rational coefficients, the rate-box ceiling $`B`$, $`\lceil \log_2 D \rceil`$, and $`\lceil \log_2 b_i \rceil`$.

The original increment vector $`h = (h_1, \ldots, h_\ell)`$ is feasible for $`\widetilde{A} y \le \widetilde{b}`$, and the sublevel set $`\{y : \widetilde{A} y \le \widetilde{b},\; \sum_i y_i \le \sum_i h_i\}`$ is compact and nonempty. Minimize $`\sum_{i=1}^\ell y_i`$ over the feasible polyhedron $`\{y : \widetilde{A} y \le \widetilde{b}\}`$ and pick an extreme point $`y^*`$ of the compact minimizing face (which is also a vertex of $`\{y : \widetilde{A} y \le \widetilde{b}\}`$, determined by $`\ell`$ linearly independent active rows of $`\widetilde{A}`$—not by the compactifying objective level). By Cramer's rule on that invertible $`\ell \times \ell`$ submatrix $`\widetilde{A}_I`$,

```math
0 \;\le\; y_i^* - h_i^0 \;\le\; y_i^* \;\le\; L
\;=\; \left\lceil M \max_{I :\, \widetilde{A}_I \text{ invertible}} \|\widetilde{A}_I^{-1}\|_\infty \right\rceil,
```

where $`\|\cdot\|_\infty`$ is the maximum absolute row sum. For each level $`i`$, let $`Z_i`$ be an independent discrete random variable on at most $`2^L`$ symbols with $`H(Z_i) = y_i^* - h_i^0`$ (which exists by intermediate-value continuity between a point mass of entropy $`0`$ and the uniform distribution on $`2^L`$ symbols of entropy $`L`$). Replace each pruned variable $`U_i^0`$ by $`(U_i^0, Z_1, \ldots, Z_i)`$. The deterministic refinement chain is preserved, $`P_V`$ and all $`t_{i,S}`$ are unchanged, and the new conditional entropies equal $`H(U_i^0 \mid U_{i-1}^0) + H(Z_i) = h_i^0 + (y_i^* - h_i^0) = y_i^*`$, satisfying every original inequality at the exact same rate vector with alphabet size at most

```math
N_i \;=\; 2^{i L} \prod_{j=1}^i b_j.
```

Maximizing over the finite disjunction branches (and over the finite choices of chain order when specified disjunctively) gives one computable cap. The same proof covers auxiliaries mutually recoverable with pairs $`(S_i, D_i)`$ where $`(S_i)`$ forms a refinement chain and each $`D_i`$ has a prescribed bounded alphabet size, by absorbing all $`D_i`$ into $`V`$. $`\square`$

---

## 3. Single-letter formula for independent innovations at observable nodes

Let $`U = (U_v)_{v \in V}`$ be an i.i.d. finite tape per column whose single-letter law factorizes over a finite DAG $`G = (V, E)`$ as $`\prod_{v \in V} p(u_v \mid u_{\mathrm{pa}(v)})`$. Call $`S \subseteq V`$ an **ideal** (ancestral set) if $`v \in S \implies \mathrm{pa}(v) \subseteq S`$. Processor $`i`$ observes the $`n`$-letter words $`U_{I_i}^n`$ of an ideal $`I_i \subseteq V`$ and outputs a deterministic response word $`R_i^n = f_i^{(n)}(U_{I_i}^n)`$ with no inter-processor communication. Gate symbols $`G_j`$ and reward $`r`$ are deterministic functions of the tape and responses (possibly depending on hidden nodes).

### Proposition 3 (Independent-innovations optimum)

For any nonnegative entropy credits $`c_j \ge 0`$, the asymptotic optimum $`\sup_{n, f^{(n)}} \bigl(\sum_j c_j H(G_j^n)/n + \mathbb{E}[\bar{r}]\bigr)`$ equals

```math
\sup_{Q, L, f} \left\{ \mathbb{E}[r] \;+\; \sum_j c_j \min_{S \text{ ideal}} \bigl[ H(U_S) + H(G_j \mid U_S, L_S, Q) \bigr] \right\},
```

where $`Q`$ is an independent finite time-sharing variable, the finite seeds $`(L_v)_{v \in V}`$ are conditionally mutually independent given $`Q`$ and independent of $`U`$ given $`Q`$, responses are single-letter functions $`f_i(U_{I_i}, L_{I_i}, Q)`$, and the minimum over ideals $`S`$ is taken **after** averaging over $`Q`$.

### Proof sketch

**Converse.** Draw a uniform time index $`Q \in \{1, \ldots, n\}`$. For each vertex $`v \in V`$, simulate the remaining $`n - 1`$ columns independently by defining $`L_v`$ to be a lookup table assigning to each possible ancestor tuple $`(u_{\mathrm{pa}(v)}^{(t)})_{t \neq Q}`$ an independent draw of $`U_v^{(t)}`$ from $`p(\cdot \mid u_{\mathrm{pa}(v)}^{(t)})`$. Then $`(L_v)_{v \in V}`$ are conditionally mutually independent given $`Q`$ and independent of $`U_Q`$, and for every ideal $`S`$, knowing $`(U_{S,Q}, L_S, Q)`$ reconstructs the full word $`U_S^n`$ without leaking anything beyond $`U_S^n`$ about the remaining simulated coordinates. Revealing $`U_S^n`$ in $`H(G_j^n) \le H(U_S^n) + H(G_j^n \mid U_S^n)`$ and applying conditional subadditivity yields the upper bound for every ideal $`S`$.

*(Here gate outputs $`G_j`$ and reward $`r`$ are evaluated letterwise at each time coordinate $`t \in [n]`$.)*

**Achievability.** Given any $`(Q, L, f)`$, choose a deterministic time-sharing sequence $`q^n`$ whose empirical type converges to $`P_Q`$. Let $`\mathrm{anc}^+(v) \subseteq V`$ denote the ancestral ideal of $`v`$ (consisting of $`v`$ together with **all** its ancestors in $`G`$, not only its immediate parents). For each vertex $`v \in V`$ and each possible $`n`$-letter realization of the entire ancestral tape $`u_{\mathrm{anc}^+(v)}^n`$, independently draw a random product seed word $`T_v(u_{\mathrm{anc}^+(v)}^n)`$ whose coordinate $`t`$ follows $`P_{L_v \mid Q = q_t}`$ independently across $`t = 1, \ldots, n`$. Because every processor $`i`$ observes an ideal $`I_i`$, whenever $`v \in I_i`$ we have $`\mathrm{anc}^+(v) \subseteq I_i`$, so processor $`i`$ knows the exact address $`u_{\mathrm{anc}^+(v)}^n`$ and can evaluate $`L_v^n = T_v(u_{\mathrm{anc}^+(v)}^n)`$ and its single-letter response $`f_i(U_{I_i,t}, L_{I_i,t}, q_t)`$ without communication.

Fix an actual tape realization $`u = U^n`$, its accessed seed rows $`l = (T_v(u_{\mathrm{anc}^+(v)}^n))_{v \in V}`$, and a gate output word $`g`$ for gate $`j`$. Under the same random table $`T`$, draw an independent copy $`\tilde{U}^n`$ from the tape law. Because addresses use full ancestral histories, the set $`S = \{v \in V : \tilde{U}_{\mathrm{anc}^+(v)}^n = u_{\mathrm{anc}^+(v)}^n\}`$ of vertices whose accessed table addresses match $`u`$ is always an **ideal** of $`G`$! Conditioned on $`(u, l)`$, on the event that the agreement set equals an ideal $`S`$, all seeds in $`S`$ reuse $`l_S`$, while every seed outside $`S`$ is accessed at a distinct address and is therefore a fresh independent draw from the product seed law. Dropping the non-agreement constraint outside $`S`$ bounds the expected collision mass by

```math
\mathbb{E}_T\bigl[P_T(G_j^n = g) \mid u, l\bigr]
\;\le\; \sum_{S \text{ ideal}} P(U_S^n = u_S)\, P\bigl(G_j^n = g \mid U_S^n = u_S, L_S^n = l_S, q^n\bigr),
```

where the right-hand side is evaluated under the independent-column single-letter law. On the finite-alphabet jointly typical event $`\mathcal{T}_n`$ (whose probability approaches $`1`$ by the law of large numbers), every term in the sum is at most $`2^{-n(H(U_S) + H(G_j \mid U_S, L_S, Q) - o(1))}`$ simultaneously across all finitely many ideals $`S`$ and gates $`j`$. Applying conditional Jensen's inequality to $`-\log_2(\cdot)`$ (and using nonnegativity of $`-\log_2 P_T(G_j^n = g)`$ off $`\mathcal{T}_n`$) yields

```math
\mathbb{E}_T\bigl[H(G_j^n \mid T)\bigr]
\;\ge\; n \min_{S \text{ ideal}} \bigl[H(U_S) + H(G_j \mid U_S, L_S, Q)\bigr] - \log_2 |\mathcal{I}(G)| - o(n),
```

where $`|\mathcal{I}(G)|`$ is the finite number of ideals in $`G`$. The expected average reward converges to $`\mathbb{E}[r]`$ by construction. Because all entropy credits $`c_j \ge 0`$, summing over $`j`$ and selecting a single deterministic table collection $`T`$ achieving at least the expectation over $`T`$ attains the stated optimum (with the minimum over ideals taken after time averaging over $`Q`$). $`\square`$
