# K2.MainTheorem — adversarial Lean 4 statement and soundness audit

**Verdict: PALOMAR-CERTIFIED for the eight statements at `K2/MainTheorem.lean:551–592`.** I found no material statement bug, hidden premise, or unapproved axiom. An independent consumer checked all eight types. A fresh Lean kernel at trust level 0 accepted the selected transitive proof closure, and all **124,593** declaration records matched afterward. The only axioms were **`propext`, `Classical.choice`, `Quot.sound`**. This is my audit verdict on the pinned evidence below, not an official Palomar submission, registry decision, or second implementation of Lean's kernel.

**REFUTED as a source-tree claim:** the upstreams are not globally free of `sorry`. MIPRE contains **10** actual holes and PFR **6**. None of the four affected modules is even imported by `K2.MainTheorem`, including private imports. **A separate tooling limitation is real:** stock whole-module `leanchecker` and `leanexport` run into conflicting private PFR/Mathlib names. I would not describe this snapshot as passing an unmodified whole-module export pipeline.

**What the theorem rules out.** Fix any positive finite additive tolerance, even a very large one. There is no single computable method that meets it on **every** finite rational two-receiver discrete memoryless broadcast channel as the alphabet sizes vary. The capacity is operational, in bits per use, for **independent private messages, no feedback, and vanishing average probability that either decoder errs**. The result is not that a particular channel has noncomputable capacity, that some particular alphabet triple has no algorithm, or that the Marton formula is always tight. In fact I proved in Lean that every individual input and positive tolerance admits all the requested kinds of answers.

## 1. Evidence and scope

Paths below are relative to `multi-user-channels/broadcast-channel/lean4/` unless otherwise specified. `D`, `M`, `T` and `A` in line citations stand for `K2/Defs.lean`, `K2/MainTheorem.lean`, `K2/TransferBridge.lean` and the successful `K2/DefsAudit.lean` snapshot, respectively. Other bare `K2` subpaths are relative to `K2/`. Upstream source citations start at the relevant package root. Appendix program lines count from the first line in each code block.

I read **all** of `D:1–3765`, `M:1–650` and `T:1–376`, including the helper definitions, alternative conditional reductions and final audit commands. I inspected supporting sources at the interfaces identified below. The full transitive proof check was mechanical; I do not claim a manual reading of every upstream proof.

| Reproducibility item | Observed value |
|---|---|
| Lean / Lake | Lean **4.35.0-rc3**, x86_64 Linux, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`; Lake `5.0.0-src+470d5ce` |
| `D` SHA-256 | `727c58089588482ad6f911a6707ce6748f452f4262653a4c5c0697b0745ab0a1` |
| `M` SHA-256 | `5863e2d09f8463ef379646332772988df667207ffe0f22027b4396e4dc85254a` |
| `T` SHA-256 | `bbdc58cdb55a80a1220c240e2e0ed8d26d837e99a6a8f213ad19b4e1fa535b8b` |
| Main import graph, including `M` | **45 K2 files, 28,225 lines**; manifest `d7e2493ea824886371188f8b60d07aad9634eb59472b7fd381929bd80b34d0b2` |
| Successful 46-file snapshot, including `A` | **31,218 lines**; manifest `ec6136c466a0d3b74c511a11ddc74a4127195009edfa0cb79163bb11e8f2759a` |
| MIPRE, both `pinned MIPRE checkout` and `.lake/packages/MIPRE` | `5926bdff5db621f44682a101007ef2fe3ae8d970`; 1,608 Lean files, 515,433 lines; identical source manifests `78d44fad473c285a60984e8a8f5490094a675e377dbd30c37fa158292665d755` |
| **PFR used by Lean**, `.lake/packages/PFR` | `3dc4c45214d4fc62391a9250b6d6cea41adbe9e9`; 76 files, 21,975 lines; manifest `2052d018f3c5f90a0ba2df816e070cae38e8405494c4a28df577248757e5a937` |
| Sibling `local PFR checkout`, **not** the selected build | `33488bffbe72da5f8939701e89d1ccc0d6954ce6`; 74 files, 21,605 lines; manifest `0601a8f37fbc5d3acd92e415f292a9995aef2e6a0aec6701ba7f06fae61068ac` |
| Additional selected dependencies | MIPStarRE `5fc363bc8b77b1a6bbdaaeea634f1b0f3ff0ad79`; Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` |

`lakefile.toml:5–14` copies MIPRE and pins the PFR revision. I checked the resolved object paths as well as the sibling trees. K2 was not a Git checkout; the source hashes, not a presumed commit, identify the audited code. The manifest hashes are over sorted `sha256sum` output including paths, as reproduced below.

**The advertised 29,492 lines were not reproducible here.** The first frozen 46-file snapshot had 30,920 lines (manifest `252e18d6cde8e349df80ef82b9b0f6c99094796f54a7beb71a690fb1d676a124`). Only the auxiliary file changed across the snapshots compared. It is included in the default library glob `K2.+` (`lakefile.toml:16–18`), **not** in the main theorem's imports.

| `K2/DefsAudit.lean` SHA-256 | Lines | Independent result against the rebuilt core |
|---|---:|---|
| `5d7d9b2b0207467b571ea0ee2cded361ae2289eb57cb7156ed6206d9a8667b66` | 2,695 | Failed; first type mismatches at **1444:4, 1447:4**. |
| `1ba3f17beb1fc3b0c8a57f6ecd75a334d8eebf9a71608f2841722a6f1937bb38` | 2,884 | Failed; rewrite at **1867:8**, unsolved goals at **1918:2**. |
| `ba7d1d6387de876bd661dc0e6fdf801a5e70d93870ab8c79f8ba4d85db2db5ae` | 2,993 | **Passed** elaboration, separate stock kernel replay, and a joint consumer of `M` and `A`. This is the `A` used below. |

Thus all 46 files of the successful snapshot were independently elaborated, the 45 main files first and `A` separately. The transient failures are not defects in the 45-file proof or a claim that the final auxiliary still fails. No audited source, shared build, toolchain or dependency was changed for this audit.

## 2. The eight exact targets

I used a new `module` file importing `K2.MainTheorem`, not just the project's own commands at `M:596–650`. Each row below passed `#check`, `#print axioms`, an expanded proposition ascription (`Check.lean:23–52`), a private-record theorem/type check, and fresh kernel replay. **S** means exactly `[propext, Classical.choice, Quot.sound]`, not just a subset. The types in the third column are in namespace `K2`.

| `M` line | Fully qualified theorem | Type | Definition | Axioms |
|---:|---|---|---:|---|
| 551 | `K2.K2_sum_capacity_uncomputable` | `SumCapacityUncomputable` | D:2829–2832 | S |
| 556 | `K2.K2_capacity_region_uncomputable` | `CapacityRegionUncomputable` | D:2839–2842 | S |
| 561 | `K2.K2_capacity_region_uncomputable_L2` | `CapacityRegionUncomputableL2` | D:3111–3114 | S |
| 567 | `K2.no_computable_alphabet_family_algorithm` | `NoComputableAlphabetAlgorithmFamily` | D:2850–2857 | S |
| 572–573 | `K2.no_computable_max_alphabet_algorithm_family` | `NoComputableMaxAlphabetAlgorithmFamily` | D:3153–3160 | S |
| 578–579 | `K2.no_computable_sum_capacity_alphabet_algorithm` | `NoComputableSumCapacityAlgorithmFamily` | D:2865–2872 | S |
| 585 | `K2.no_sum_capacity_approximation_scheme` | `NoSumCapacityApproximationScheme` | D:3123–3127 | S |
| 591 | `K2.no_capacity_region_approximation_scheme` | `NoCapacityRegionApproximationScheme` | D:3137–3141 | S |

Each root is a theorem with **no universe parameters and no premise before the named proposition**. I also checked the axioms of the arbitrary-coupling lemma, both sides of the channel bridge, both printers, the tailored and finite-action reductions, enumeration, the partition bound and Mathlib's non-r.e. theorem. The outputs of the original and rebuilt module consumers matched byte-for-byte.

<details><summary>Independent module consumer output</summary>

```text
K2.K2_sum_capacity_uncomputable : K2.SumCapacityUncomputable
'K2.K2_sum_capacity_uncomputable' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.K2_capacity_region_uncomputable : K2.CapacityRegionUncomputable
'K2.K2_capacity_region_uncomputable' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.K2_capacity_region_uncomputable_L2 : K2.CapacityRegionUncomputableL2
'K2.K2_capacity_region_uncomputable_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.no_computable_alphabet_family_algorithm : K2.NoComputableAlphabetAlgorithmFamily
'K2.no_computable_alphabet_family_algorithm' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.no_computable_max_alphabet_algorithm_family : K2.NoComputableMaxAlphabetAlgorithmFamily
'K2.no_computable_max_alphabet_algorithm_family' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.no_computable_sum_capacity_alphabet_algorithm : K2.NoComputableSumCapacityAlgorithmFamily
'K2.no_computable_sum_capacity_alphabet_algorithm' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.no_sum_capacity_approximation_scheme : K2.NoSumCapacityApproximationScheme
'K2.no_sum_capacity_approximation_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
K2.no_capacity_region_approximation_scheme : K2.NoCapacityRegionApproximationScheme
'K2.no_capacity_region_approximation_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.inCapacityRegion_iff_anyCoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.TransferBridge.sumCapacity_eq_toBATDMBC' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.TransferBridge.chanDefs_benchDefs_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.TransferBridge.computable_chanDefs' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.TransferBridge.computable_benchDefs' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.FA.halting_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'TailoredGameValue.tailored_halting_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.Catalogue.enumeration' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.PartitionSum.source_no_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'ComputablePred.halting_problem_not_re' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## 3. Does the proposition describe textbook broadcast capacity?

**Yes, for the private-message, no-feedback, average-error model.** The comparison standard is the private-message specialization (no common message to deliver) of El Gamal & Kim, *Network Information Theory*, [ch. 5, pp. 104–130](https://doi.org/10.1017/CBO9781139030687.007) and [ch. 8, pp. 197–226](https://doi.org/10.1017/CBO9781139030687.010). For the common-auxiliary Marton expression see also [Theorem 1 in *A Conjecture Regarding the Optimizers of Marton's Inner Bound*](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/BC/Mar-Con.pdf). The comparisons below concern the actual formulae, not the file headings.

### Channel, encoder, error

* `D:469–481` requires positive finite `a,b,c`. Both tables have rational nonnegative entries and sum to **one for each input**. This implies entries at most one. The remaining fields are proofs, not extra data about capacity. `D:485–582` casts to reals, uses a product coupling and multiplies over all time coordinates. It does not reuse one random draw throughout a block.
* `D:1290–1293` has one `enc : Fin A → Fin B → (Fin n → Fin a)` and two decoders on their **own entire** output words. No decoder sees the other message, the other output, or the channel input. The encoder gets no output history. The codes need not be coordinatewise, linear, injective, or computably constructible.
* `D:1308–1310,1334–1361` sums the simultaneous success event over both output words, then over all pairs of messages, dividing once by `A·B`. Equivalently, for `x = enc(i,j)`,

  ```text
  Pe = 1 − (1/(AB)) Σᵢ Σⱼ Σ_yⁿ Σ_zⁿ
         1{decY(yⁿ)=i AND decZ(zⁿ)=j} ∏ₜ [W_Y(yₜ|xₜ) W_Z(zₜ|xₜ)].
  ```

  This is independent uniform messages and error on **either** wrong answer. It is neither a maximum over messages, both-wrong probability, nor a product of two already averaged success probabilities. `D:1412–1448` bounds error and relates it to the two marginal errors. In `Raw.lean:9–20` I wrote out this probability and the rate quantifiers independently; the predicate and the resulting supremum agree with K2 by `rfl`.

### The apparent restriction to a product coupling

This was a serious candidate for `STATEMENT-BUG`: an arbitrary broadcast law need not make its receivers conditionally independent. **Finite-block joint error can change.** For any fixed code, however, each marginal error is unchanged by recoupling the same single-letter marginals memorylessly, and

```text
max(PeY, PeZ) ≤ Pe(either wrong) ≤ PeY + PeZ.
```

Thus asking for half the tolerance suffices to transfer a vanishing-error code sequence. `D:1946–1970` handles the marginal criterion; `D:1975–2008,2009–2119` defines the general product over time and proves the bounds; `D:2125–2154` proves the equivalence for **every nonnegative real joint law** with those marginals. The two row-sum hypotheses already imply normalization. `D:2156–2212` handles alphabet bijections.

I tested the distinction directly. With binary fair-noise marginals use the nonproduct law that gives probability `1/2` to each output pair with `y XOR z = x`. Send `i XOR j` and let each decoder report its received bit. At `n=1, A=B=2`, the product error is **3/4** and the coupled error is **1/2**. Both capacity regions are exactly the origin (`Coupling.lean:10–51`). This would refute a claim of equal finite-block errors. K2 only needs equality of the *vanishing-error regions*.

There is also a check at the input-representation level. `A:57–174,179–203` uses a **single rational joint tensor** and its own code/error, and proves equality with the region and sum capacity of its marginals. `A:206–218,255–280,333–419` gives the joint raw encoding; `A:430–481,607–617` proves the product embedding is primitive recursive and preserves the target. That direction alone suffices: any approximator on arbitrary joint tensors works on the embedded product tensors. The explicit joint transfer lemmas at `A:650–682` concern sum, sup-metric region and alphabet family. `Joint.lean:9–38` checks raw encoding by `rfl` and derives unconditional joint-tensor results, including **no ordinary program on the raw tensor returning a signed integer fraction within the specified uniform error**.

### Rates, closure, supremum

`D:1624–1632` says exactly

```text
R₁ ≥ 0 ∧ R₂ ≥ 0 ∧
∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
  ∃ A B : ℕ, ∃ C : Code W n A B,
    0 < A ∧ 0 < B ∧
    R₁ − δ ≤ log₂(A)/n ∧ R₂ − δ ≤ log₂(B)/n ∧ Pe(C) ≤ δ.
```

The **same code** must support both rates and the error bound. `N` precedes `n`, so sparse good lengths do not suffice. There are positive naturals past every `N`; there is no empty tail, log of an empty message set, or division by zero. One slack for three constraints is equivalent to separate positive slacks by taking their minimum. `D:1833` also proves a padding lemma for fixed-step lengths. Mathlib's `Real.logb` is `log x / log b` (`Mathlib/Analysis/SpecialFunctions/Log/Base.lean:43–44`), checked independently by `rfl`.

“Within ε” in `D:1620–1623` is informal: the inequalities are **lower bounds** on delivered rates, not two-sided constraints. This is the right downward-closed convention. One can delete a worst row or column of the message-pair success matrix, remapping removed decoder outputs, without increasing average error. `A:932–940,942–1141,1205–1272` formalizes exact `⌈2^(nRᵢ)⌉` message sizes, shrinking, and equality of `CapacityRegion` with the closure of exact-rate achievability. It does not require every boundary point to be achievable at the exact rounded sizes. `A:686–718,735–865,899–926` also checks that stochastic encoding and local randomized decoding cannot improve the region: optimize the encoder and each decoder in succession for the specified law.

`D:1635–1640` is the set of these rates and `sSup` of **their sums**, not the sum of separate suprema. The one-message code supplies `(0,0)` (`D:1642–1660`); downward closure is `D:1662`; decoding volume and the two rate converses give `R₁ ≤ log₂ b`, `R₂ ≤ log₂ c` (`D:1451–1505,1672,1725`). `D:1778–1801` proves nonempty, bounded sums and starts closedness. No default value of `sSup` on an empty or unbounded set is exploited. `A:1277,1287,1445` independently gives compactness, attainment and convexity. The main proof does not assume attainment.

### Marton is not substituted for capacity

`D:2217–2291` uses finite base-2 entropy (zero mass contributes zero), the entropy identities for mutual and conditional mutual information, and normalized nonnegative **real** `p(q,u,v,x)` on arbitrary positive finite auxiliaries. Summing against the channel implements `(Q,U,V) → X → (Y,Z)`; no independence of `U,V` is imposed. The score is

```text
min{I(Q;Y), I(Q;Z)} + I(U;Y|Q) + I(V;Z|Q) − I(U;V|Q).
```

`Q` is the common auxiliary, not a third demanded message. `MartonOneUse` is the supremum of this single-use score. A trivial trial and bounds prevent a degenerate supremum (`D:2587–2665,2795–2809`; sharper bound and invariance `A:1716–1722`). **No main proof reaches `K2.MartonOneUse`.** Matching it on the examples below does not establish general equality. In particular `A:2983–2990` defines `MartonTight` and `MartonOptimalityUndecidable`; it does **not** prove the latter.

## 4. Computability, quantifiers and possible encoding cheats

### No oracle in the input or output

`Primcodable.ofEquiv` alone would not settle this: an arbitrary equivalence could permute the intended inputs noncomputably while retaining a decidable set of codes. See `Mathlib/Computability/Primrec/Basic.lean:121–150,810–818`. I checked the actual maps and then removed the typeclass encodings from two impossibility statements.

1. **Input.** `D:907–918` uses `(a,b,c,flatY,flatZ)`, lengths `a·b` and `a·c`, entries `(numerator,denominator)` in naturals. Dimensions and denominators must be positive, fractions reduced, and **each row** must sum to one by exact arithmetic (`D:592–605,728–734,785–795,828–905`). The Boolean validator is primitive recursive (`D:923–959`). `D:961–968,1028–1074,1076–1107` serializes row-major, decodes in bounds and proves both inverses. `q.num.toNat` loses no sign on these nonnegative entries. Row-major indices are `x·b+y` and `x·c+z`.
2. **Nothing extra in proof fields.** The subtype and equivalence at `D:1109–1133` yield `encode W = encode W.toRaw` **definitionally**. Projection and dimensions are effective. GCD reduction and construction from unreduced valid fractions are covered at `D:1187–1229,1236–1284`. There is no semantic requirement to recognize an undecidable set of channel descriptions.
3. **Outputs.** `D:77–130` uses `(neg,num,denPred)` with value `±num/(denPred+1)`, not the input denominator convention. Every rational is representable. Signed zero and nonreduced outputs make `toRat` non-injective despite the word “embedding”; this does not restrict accuracy. See `D:153,198,218,302–308,390,441` for effective arithmetic, threshold and list maximum, and `A:2734–2769,2883–2944` for surjectivity and equivalences with `ℤ × ℕ` signed fractions for sums and lists.
4. **Computational model.** `Mathlib/Computability/Partrec.lean:156–168,231–248,371,388` is ordinary partial recursion after decode, evaluate, encode. `PartrecCode.lean:76–85,460–474,532,1013` gives the program constructors, evaluation, representation theorem and partial-recursive universal evaluator. This includes composition, primitive recursion and unbounded minimization; it is **not** a ban merely on primitive-recursive approximators. The non-r.e. complement is `Halting.lean:61–69`. `D:2875–2876` uses `(c.eval 0).Dom`.

**Independent numeral-level test.** `Raw.lean:23–44` derives the impossibility directly for `Nat.Partrec.Code` on raw channel codes returning signed triples. `Numerals.lean:7–73` goes further. It writes the pairing polynomial `j(a,b) = b²+a` if `a<b`, `a²+a+b` otherwise, codes `[]` as 0 and a cons as `1+j(head,tail)`, and packs the channel and outputs using only these operations. I proved equality with the actual encodings, including **lists of pairs**. I then proved `noNumberEstimate` and `noNumberNet`, excluding an ordinary `F : ℕ →. ℕ` satisfying `Nat.Partrec F` with the requested output on each valid raw input. No behavior is required on invalid numbers. This closes both a possible hidden-encoding loophole and a possible over-demand for totality on malformed data. Compare `Mathlib/Data/Nat/Pairing.lean:38–45`, `Mathlib/Logic/Encodable/Basic.lean:121,265–269,340,352–353` and `Mathlib/Logic/Equiv/List.lean:44–46,71–77`.

### Correct approximation problem

* `D:2817–2823` requires **coverage and soundness**. For each rate pair there must be one list element close in **both** coordinates; for each list element there must be one achievable pair close in **both** coordinates. No separate witnesses for the axes, no unlimited extraneous points. Duplicate points are immaterial. The origin rules out an empty list. `D:3075–3088` verifies the product metric. `D:3092–3119` uses squared Euclidean distance and proves the implication to the sup metric. Squaring a negative radius would be misleading in isolation; **all target radii are positive**.
* `D:2936–2960` uses the computable maximum of pair sums on the nonempty list. Soundness gives `max ≤ CΣ + 2ε`, coverage gives `CΣ ≤ max + 2ε` by the supremum property. This is the correct factor two. An upper cover alone would not suffice.
* `D:2829–2842,3111–3114` has **`∀ ε > 0, ¬ ∃ f, Computable f ∧ ∀ W, good ε W (f W)`**. The algorithm may depend on the fixed tolerance. It is not handed an arbitrary real as oracle input. The negation is outside `∃ f`; there is no claim of `∀ W, ¬∃ f`. For example, a sufficiently coarse tolerance on bounded alphabets admits the constant zero estimate by the log bounds. Unbounded dimensions matter.
* `D:2850–2857,2865–2872` requires a **computable generator** of program codes from the dimensions, then successful evaluation on the valid channel input. `D:2971–3006` uses choice to *name* the output, not to provide an oracle: it is the value of a single-valued partial-recursive evaluation that terminates on every required input. `Partrec.of_eq_tot` and `Computable.encode_iff` force computability. This does not exclude an arbitrary nonuniform assignment of programs. `Joint.lean:36–38` also instantiates the table-only-input version of `A:2945–2979`.
* **Wording discrepancy, not a statement failure:** `D:3149–3152` discusses a program for sizes `≤ M`; `D:3153–3160` actually tests `gen (max a (max b c))` for each channel. A hypothetical family correct for **every** larger bound in particular works at that exact maximum. Nonexistence for the weaker demand therefore implies the advertised negative conclusion. I proved this implication with the explicit `∀ M W, a≤M → b≤M → c≤M → …` quantifiers in `Joint.lean:40–49`.
* `D:3123–3147` excludes a single `Computable₂` approximation scheme with error `1/(m+1)` on every `(W,m)`. Already the `m=0` slice contradicts fixed-error impossibility. This does not exclude convergent sequences without an effective error guarantee.

## 5. Independent non-vacuity tests

These are Lean proofs about the exact infinite-block predicates, not numerical experiments, decoder simulations, or checks of a few block lengths. `Channels`, `Boundary`, `Broadcast`, `Coupling` and `Nonvacuity` use the rebuilt `K2.Defs` and Mathlib, **not** `DefsAudit` or the uncomputability proofs. `Joint` subsequently imports the auxiliary for cross-checks.

| Channel | Entire region proved | `SumCapacity` | `MartonOneUse` checked | Evidence |
|---|---|---:|---|---|
| One symbol at input and both outputs | `{(0,0)}` | 0 | 0 | `Boundary:9–35` |
| Binary input; both outputs independent fair noise | `{(0,0)}` | 0 | Not needed | `Channels:153–195` |
| One bit copied to both receivers, `Y=Z=X` | `R₁,R₂≥0`, `R₁+R₂≤1` | 1 | 1 | `Channels:97–151`, `Broadcast:10–114` |
| `Y` constant, `Z=X` a noiseless bit | `{0} × [0,1]` | 1 | 1 | `Boundary:37–106` |
| `X` a pair of bits, `Y=X₁`, `Z=X₂` | `[0,1] × [0,1]` | 2 | 2 via `A:2587` | `Broadcast:116–161`, `Joint:10–11` |

**Converse check.** In `Channels:16–74` I reindexed total simultaneous success mass by the decoded output pair. For each output pair only one message pair contributes. Bounding that term by the sum over **all input words**, then normalizing for each input, gives mass `≤ aⁿ` for any code. More generally mass `≤ dⁿ` and error `≤ 1/2` imply `AB ≤ 2dⁿ`; the rate quantifiers force `R₁+R₂ ≤ log₂ d`. For the fair-noise channel the mass is exactly **1**, even with arbitrary encoder and decoders. In particular every `n=1, A=B=2` code has error `3/4`. This checks the normalization and the error event independently.

**Achievability check.** On the copied bit choose `k = ⌊nR₁⌋`, biject the `2^k · 2^(n−k)` pairs with input words, and decode the appropriate inverse projection. This works with zero error at all sufficiently large lengths, including the tradeoff boundary. `(1/2,1/2)` succeeds; `(1,1)` and negative rates fail. On split bits both receivers simultaneously get rate one. Thus the definitions distinguish a shared bottleneck from parallel links. The one-sided case would catch an accidental receiver swap.

**Marton check.** For the copied bit `Broadcast:10–86` bounds every trial by `H(X) ≤ 1` using nonnegativity of `I(U;V|X,Q)` and an entropy projection inequality. The uniform `Q=X`, constant `U,V` trial attains one. For the one-sided bit take `V=X` uniform and the other auxiliaries constant. For the split channel my independently defined law is definitionally the same as `A:2452`; I checked the project's separate Marton proof and its axioms, rather than counting it as my own optimization proof. Compare `A:2194,2211,2220,2561,2575,2587`.

**Adversarial controls.** `Boundary:108–147` accepts a legal half/half row and checks raw orientation and the signed value `−3/2`. It rejects zero input size, missing entries, denominator zero, unreduced input `2/2`, wrong totals and a table with the correct *global* total but wrong rows. The validator tests use ordinary kernel `decide`; `Test.rawTests` is axiom-free. The list tests reject `[]`, an unsupported extra point, and an origin-only list missing the copied-bit endpoint. The exact singleton list succeeds at radius zero on fair noise.

**Feasibility on every input.** `Nonvacuity.lean:27–62` proves, without using a main theorem,

```text
∀ W ε, 0 < ε →
  (∃ q, |q.toReal − SumCapacity W| ≤ ε) ∧
  ∃ L, ApproximatesCapacityRegion W L ε ∧ ApproximatesCapacityRegionL2 W L ε.
```

Round down on a rational grid of mesh below `ε/2`, bounded by the two output log bounds. Downward closure keeps rounded points achievable. Filter the finite grid by actual membership for soundness. The **same** list works for both metrics. This last filter is classical, deliberately not a decision algorithm. The impossibility is uniform computable selection, not a logically impossible output specification.

## 6. Where the contradiction actually comes from

The wording “from `K2.Defs` alone” at `M:41–46` is defensible only about the **statement vocabulary and absence of extra hypotheses**, not about proof dependencies. `D:3–12` imports Mathlib only. `M:3–15` also needs the tailored-game reduction and private PFR branch. I followed the proof terms rather than treating adjacent conditional lemmas as main hypotheses.

### The two interfaces are discharged

1. `M:81–92,101–110` defines pointwise channel transfer and catalogue enumeration. `M:483–489,537–542` supplies both. `EffectiveCatalogueSelection` at `M:137` and the direct `HaltingGapReduction` route (`D:2882–2932`, `M:201,281,303–337,545`) are **not** required. `channelTransfer` at `M:545` proves an implication, not a standalone single-instance halting gap. The unconditional path uses `M:344–456`.
2. `MIPRE/TailoredGameValue.lean:79–94,213,227–231` specifies a computable map from program codes to finite tailored games, perfect ZPC strategy on halting and value at most `1/2` otherwise. The actual theorem at `MIPRE/TailoredMIP.lean:42–44` supplies a proof, not a challenge stub. See `MIPRE/HaltingGameValue.lean:184` and `MIPRE/SubgroupTestValue.lean:60–83,109–135` for the halting, finite-action and weighted-value conventions. `ZPCtoFA.lean:27–44,203,295,402,529,958–995` gives a primitive-recursive compiler, well-formedness, completeness and soundness. The reduction supplies positive generator count and total weight, and finite actions have positive size. There is no perfect empty action or zero-weight pass.
3. `Catalogue/Source.lean:23–59` establishes width bounds and the **existence** of a source book. `Catalogue/Effective.lean:32–35,79–96` gives a computable positive denominator, a power of two. `Catalogue.lean:107–166` constructs the primitive-recursive family and proves universal YES and coverage. `Catalogue/Enumeration.lean:22–40` gives **`∀ C, ∃ i, ∀ n`**, not `∀ n, ∃ i`. `PartitionSum.lean:3415–3424` gives the NO estimate `(u/4)ⁿ` for every positive length for that book. One index works simultaneously for all lengths. No test for which index is good is assumed.
4. `BinaryPFR.lean:8–10,19–26` invokes `PFR_conjecture'`, proved at the selected `PFR/Main.lean:319–340`, not `PFRChallenge.Challenge`. `FourierPFR.lean:8` keeps the import private. The dependency traversal actually reached this PFR theorem, the tailored reduction, enumeration and the partition bound.

### Does transfer preserve the operational target?

`D:3178–3337,3341–3423` gives finite rational free games, a raw encoding, **uniform independent** questions, products of payoffs and strategies mapping each party's **whole own word** to its answer word. The supremum is over a finite nonempty set and is attained; the root uses `n+1`, never a zeroth root. The Boolean games ultimately use the rational definitions (`D:3750–3759`). No coordinatewise-strategy restriction is substituted.

* `T:27–70` translates codes in both directions preserving normalized joint error, the rate predicate and `sSup`; `T:72–74` checks the constant channel. `T:77–135,138–221` supplies a winning-quadruple bijection and preserves both marginal tables under relabeling. See also `BoolAndTransfer/Converse.lean:95–114,351–364`. There is no change from average error to zero-error capacity in the converse.
* `TransferBridgeRaw.lean:478,705–805,899–921,1098–1137,1325–1363,1365–1509` connects game values, explicitly enumerates winning tuples without duplication, constructs rational tables and proves computability of the **channel and benchmark**. In `BoolAndTransfer/Converse.lean:835–910` the input consists of a winning tuple and two payloads. Each receiver sees its own question, a uniform finite hash table and its corresponding masked payload. The conditional weights are rational reciprocal cardinalities, normalized by row.
* `BoolAndTransfer/Achievability.lean:643,802–804,999–1030,1192,1218–1263` constructs the lower bound by zero-error coding and passing from repeated levels to the operational quantity. `BoolAndTransfer/Converse.lean:1879–1908,1939–1942,2201–2228,2326–2386` bounds **arbitrary** achievable pairs via whole-word information and decoding bounds, not just those constructive codes.

**Gap arithmetic, `T:238–370`.** Write `g` for the requested gap and `k` for the Boolean block size, not the enumeration index. `BoolAndTransfer/Booleanization.lean:900–914,946–960,1262–1289` ensures `k ≥ 4`, `k ≥ g` and the bin-count inequality. YES gives Boolean root `ρ ≥ uᵏ`; NO gives `ρ ≤ 2^(−3k/2) uᵏ`. In the nonempty case put

```text
P = b₁ + b₂ + log₂(qA·qB),    X = P + k log₂ u.
P + log₂ ρ ≤ CΣ ≤ P + log₂ ρ + κ₁ + κ₂.
```

The combined slack is strictly below one. The integer benchmark `B` satisfies `B ≤ X < B+1` via the floor log of the positive rational `(qA·qB·uNumᵏ)/uDenᵏ`. Padding makes `B ≥ k` and prevents truncated natural subtraction from changing a negative log contribution (`TransferBridgeRaw.lean:254–285`; `BoolAndTransfer/Transfer.lean:60–74,108`; `T:268–304,338–350`). Thus YES gives `CΣ ≥ B`; NO gives `CΣ < B+2−3k/2 ≤ B−g`. `T:324–337` proves positivity of the root before taking the logarithm. If the winning list is empty, `T:351–370` uses a constant channel, `B=g`, and rules out the YES antecedent; NO reduces to `0 ≤ 0`. No log-zero convention or empty input alphabet supplies a false gap.

### Quantifier audit of the final search

For a putative uniform approximator `f` at fixed `ε>0`, `M:344–380` takes `m=⌈ε⌉`, `g=max(4,2m+2)`. These are **hardwired naturals for a fixed ε**, not an algorithm computing a ceiling from arbitrary real input. The candidate channel `W(c,i)` and natural benchmark `B(c,i)` are computable. The tested predicate is the exact rational comparison

```text
fails(c,i)  ⇔  f(W(c,i)).toReal + m < B(c,i) − 1/2 .
```

`RatRep.geNatSubHalf` and addition implement it without comparing unknown reals. If `c` halts, a positive-length perfect action gives the YES bound for **every** index, so the left side of the inequality is at least `B`. Otherwise a source book exists; for **some fixed** index the all-length NO bound gives `f(W)+m ≤ B−g+ε+m ≤ B−2`. That index fails. These are precisely the two directions needed, not a promise that every nonhalting candidate is good.

`M:381–456` uses `Nat.rfind` on a **total Boolean** predicate; all earlier tested indices terminate. Its domain is exactly `¬(c.eval 0).Dom`. This would enumerate the complement of halting on input 0, contradicting `ComputablePred.halting_problem_not_re 0`. Neither a selector for good books nor a computable supremum is smuggled into the search. The other seven targets follow by the reductions in §4 and `M:491–534,555–592`.

## 7. Source hygiene: actual exceptions, with lines

I scanned Lean sources, excluding `.git`, `.lake` and `.elan` **within** each tree, and scanned the resolved Lake package roots explicitly. Counts below distinguish proof syntax from prose, examples in strings, and tactic classifications. Repeated checkouts of the same hole are not additional logical holes.

| Tree | `sorry` proofs | `admit` proofs | New `axiom` declarations | Lean `unsafe` declarations | `implemented_by` / `extern` / `native_decide` uses |
|---|---:|---:|---:|---:|---:|
| K2, including successful `A` | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| MIPRE, sibling and selected copy | **10** | 0 | 0 | 0 | 0 / 0 / 0 |
| PFR, either revision | **6** | 0 | 0 | 0 | 0 / 0 / 0 |

| File, relative to the indicated upstream | Real `sorry` sites and affected declarations |
|---|---|
| MIPRE `Palomar/Challenge.lean` | **225, 233, 240, 443** — `halting_reduces_to_value`, `syncValue_uncomputable`, `quantumValue_uncomputable`, `mipstar_eq_re` (start at 218, 229, 236, 442). |
| MIPRE `MIPRE/TM/Universal/Spec.lean` | **85, 104** — `exists_universalCode`, `exists_boundedUniversalCode` (start at 74, 95). |
| MIPRE `MIPRE/Background/Orthonormalization/Orthogonalization/Basic.lean` | **97, 112, 302, 319** — `povm_orthogonalization`, `povm_orthogonalization_hilbert`, `pvm_almost_commute`, `almost_commuting_unitaries` (start at 92, 105, 296, 311). |
| Selected PFR `PFRChallenge/Challenge.lean` | **69, 84, 99, 115, 126, 140** — `pfr_conjecture`, `pfr_conjecture_nine`, `torsion_pfr_conjecture`, `weak_pfr_int`, `homomorphism_pfr`, `approx_hom_pfr`. |
| Sibling `local PFR checkout/PFRChallenge/Challenge.lean` | Same six, at **73, 88, 103, 119, 130, 144**. |

The PFR `lakefile.toml:16` sets `warn.sorry = false` in both revisions. Silence from that build would not establish cleanliness. The four module names above were absent from the full import walk, and **`sorryAx` was absent from the proof closure**.

**False positives and boundary of this count.** K2's two singular `axiom` tokens are prose at `M:22`, `T:13`. Its explicit options concern heartbeat limits, typeclass search size, exponentiation and unused-section-variable linting. MIPRE's raw scan has 20 `sorry` tokens, five `admit`, 18 `axiom`, one `native_decide` and 12 `sorryAx` tokens, not that many proof uses. `MIPRE/TM/Code/Examples.lean:20–21` says native decision is **not** used; `MIPRE/Foundations/GuardSorryFree.lean:40–41` inspects a quoted name; `MIPRE/Background/Orthonormalization/Axioms.lean:79,83,87,91` records expected diagnostics. PFR's `PFR/ForMathlib/Entropy/RuzsaSetDist.lean:126` is `aesop (add unsafe Set.sub_mem_sub, simp not_or)` — an Aesop search-rule category, not an unsafe definition. The distinct transitive package MIPStarRE has unsafe *tools* at `scripts/Checkdecls.lean:48` and `scripts/comparator/extract_closure.lean:116`, not unsafe proof dependencies. No assertion is made that every tool or all of Lean and Mathlib are free of native code.

## 8. Kernel check, conflicts and trust boundary

**Why a separate check was necessary.** Imported `#print axioms` can read a precomputed per-module extension (`Lean/Util/CollectAxioms.lean:29–54,108–143` in the installed Lean sources). Public views of proofs need not expose bodies. I therefore used three different checks:

1. **Fresh K2 elaboration.** In the Lake-resolved `LEAN_PATH` I **replaced**, rather than shadowed, the installed K2 library path with an empty private build directory. I compiled a frozen dependency-ordered snapshot using `lean -Dwarn.sorry=true`. All 45 main modules passed; the core logs had 199 warning diagnostics, zero error diagnostics, 263 axiom reports and no `sorryAx`. `Compare.lean` read the private records, checked imports, and compared the fresh modules to the installed K2 build. **4,111 constants, zero unequal records, zero unequal or missing types** under Lean `ConstantInfo` equality, including stored values. This is not a claim of identical binary `.olean` files.
2. **Private dependency reconstruction.** `Recheck.lean` walks all imports including private ones, checks the most complete module-data parts, checks names against records, follows types and values including opaque bodies, inductive families, constructors and recursor rules, and checks the roots are theorem records of precisely the requested types. It rejects reachable unsafe or partial declarations and compares every reachable axiom against the corresponding declaration from `Init`, not just a spelling whitelist. The scans on installed and freshly elaborated K2 agreed. `Inventory.lean` additionally follows **all** bodies for duplicate names, not only the choices used for replay.
3. **Empty-kernel replay.** I ran `Lean.Kernel.Environment.replay` on the selected closure from the installed objects whose K2 records were matched above, starting from `mkEmptyEnvironment 0`, **not** an environment already trusting Mathlib, MIPRE, PFR or K2. `Init` was used separately for axiom identity, not as the replay base. I seeded the quotient primitives, omitted only `Quot.mk`, `Quot.lift`, `Quot.ind` as separate additions because `Quot` generates them, and compared **every** final record including those three to the input. Lean regenerates inductives' constructors and recursors. See `Lean/Util/FoldConsts.lean:67–76`, `Lean/Replay.lean:56–64,76–136,142–189`, `LeanChecker.lean:65–94`. The harness rejects partial/unsafe inputs before the stock replay code could skip them. **Exit 0; all eight accepted; 124,593 matched**, in 25m31s on this host.

| Module prefix | Imported modules incl. private | Modules supplying selected declarations | Selected declarations |
|---|---:|---:|---:|
| K2 | 45 | 41 | 2,823 |
| MIPRE | 1,053 | 945 | 31,426 |
| PFR | 44 | 39 | 661 |
| MIPStarRE | 322 | 311 | 4,702 |
| Mathlib | 8,564 | 2,423 | 76,280 |
| Init | 653 | 149 | 8,487 |
| Other prefixes | 1,864 | 14 | 214 |
| **Total** | **12,545** | **3,922** | **124,593** |

The import inventory contained **860,393 distinct names**. There were no direct sorry-bearing records or new axioms in the imported K2, MIPRE, PFR or MIPStarRE modules. Of the selected declarations **94,914** were theorems. The import-only `K2.BoolAndTransfer` and `K2.Catalogue.Counts`, `.Certificate`, `.Hardness` did not supply selected records. The traversal reached the two printers and `K2.sumCapacityUncomputable_of_enumerated`; it did **not** reach `K2.EffectiveCatalogueSelection`, `K2.HaltingGapReduction`, `K2.MartonOneUse` or `sorryAx`.

**Generated helpers.** There were zero unsafe records in those four imported package groups. There were respectively **6, 120, 3, 2** partial records; all were compiler-generated `_unsafe_rec` helpers, none selected. The K2 ones correspond to `D:1594`, `Catalogue/Colour.lean:84,109`, `Catalogue/Action.lean:19`, `Catalogue/Numbering.lean:57`, `Catalogue/Counts.lean:23`. See `Lean/Elab/PreDefinition/Basic.lean:279–296` and `Lean/Compiler/Old.lean:47–52`. A search for an unsafe-looking substring in object names would misclassify them.

### Stock checker/export failure

`leanchecker --verbose K2.MainTheorem` and `leanexport K2.MainTheorem --` encounter:

```text
import PFR.Mathlib.Probability.IdentDistrib failed, environment already contains
'ProbabilityTheory.IdentDistrib.prodMk' from Mathlib.Probability.IdentDistribIndep
```

I reproduced the `leanchecker` failure with the independently rebuilt K2 objects. Stock branch replays of `K2.Defs`, `K2.BinaryPFR`, `K2.ZPCtoFA` and the successful `K2.DefsAudit` passed. The full failure is at **import assembly**, not a reported rejection of the theorem term. Normal Lean `module` visibility keeps private branches apart (`M:3–15,26–29`; `BinaryPFR.lean:8–10`). In the stock checker the import walk defaults to private level, which propagates `importAll` down the graph; merging the resulting private constant maps rejects non-subsuming duplicates (`LeanChecker.lean:17–45,95–140`; `Lean/Environment.lean:2108–2119,2178–2185,2308–2352`).

There were 1,001 duplicate names in the complete inventory, **127 reached**. For 122 the records matched. One, `MIPRE.Tailored.Sofic.wordPerm_genW` (`MIPRE/Tailored/Sofic/Passes.lean:52`, `AssocValue.lean:153`), had the same type and universe parameters with different proofs. Four were genuinely distinct:

| Name | PFR source | Mathlib source |
|---|---|---|
| `MeasureTheory.Measure.support` | `PFR/ForMathlib/Entropy/Measure.lean:61` | `Mathlib/MeasureTheory/Measure/Support.lean:59` |
| `ProbabilityTheory.CondIndepFun` | `PFR/ForMathlib/ConditionalIndependence.lean:105` | `Mathlib/Probability/Independence/Conditional.lean:155` |
| `ProbabilityTheory.condIndepFun_iff` | `PFR/ForMathlib/ConditionalIndependence.lean:108` | `Mathlib/Probability/Independence/Conditional.lean:358` |
| `ProbabilityTheory.IdentDistrib.prodMk` | `PFR/Mathlib/Probability/IdentDistrib.lean:125` | `Mathlib/Probability/IdentDistribIndep.lean:39` |

For example, PFR uses a common codomain and two finite measures; Mathlib permits different codomains and assumes finiteness of one measure. These are **not** interchangeable signatures. For incompatible records the harness requires a unique definition on the referring branch and rejects conflicting choices. All four were needed on the PFR side only. No custom axiom, renaming of a target, or replacement proof was introduced. The resulting single consistent declaration map passed kernel checking. The conservative all-alternatives traversal covered **124,626 names** with no forbidden axiom, unsafe or partial dependency; that traversal was an additional dependency check, not a simultaneous replay of incompatible definitions.

**Residual trust.** This checks the mathematical statements and existence of kernel-valid proof terms with the specified axioms. It relies on the local Lean runtime, kernel, object reader, standard primitives and the audit code below. I rebuilt K2, not every upstream source file; I rechecked the reachable upstream **terms**. This is not a reproducible-build attestation for every binary, a separate foundational consistency proof, or a pass from a stock whole-project comparator. For a pipeline requiring flat private imports, the colliding declarations need disambiguation or a module-aware export step before claiming such a pass.

<details><summary>Full private closure and fresh replay output</summary>

```text
imports incl. private & root: 12545, names: 860393, duplicate names: 1001, direct holes (four packages): 0
modules K2 = 45
modules MIPRE = 1053
modules PFR = 44
modules MIPStarRE = 322
modules Mathlib = 8564
modules Init = 653
imported MIPRE.TM.Universal.Spec = false
imported MIPRE.Background.Orthonormalization.Orthogonalization.Basic = false
imported Palomar.Challenge = false
imported PFRChallenge.Challenge = false
imported K2.DefsAudit = false
resolved MeasureTheory.Measure.support from PFR.ForMathlib.Entropy.Measure to PFR.ForMathlib.Entropy.Measure
resolved ProbabilityTheory.CondIndepFun from PFR.ForMathlib.Entropy.Basic to PFR.ForMathlib.ConditionalIndependence
resolved ProbabilityTheory.condIndepFun_iff from PFR.ForMathlib.Entropy.Basic to PFR.ForMathlib.ConditionalIndependence
resolved ProbabilityTheory.IdentDistrib.prodMk from PFR.Mathlib.Probability.IdentDistrib to PFR.Mathlib.Probability.IdentDistrib
closure 124593, theorems 94914, modules 3922, duplicate names reached 127, axioms [Quot.sound, Classical.choice, propext]
reached K2 = 2823 constants in 41 modules
reached MIPRE = 31426 constants in 945 modules
reached PFR = 661 constants in 39 modules
reached MIPStarRE = 4702 constants in 311 modules
reached Mathlib = 76280 constants in 2423 modules
reached Init = 8487 constants in 149 modules
reached K2.binaryPFR = true
reached PFR_conjecture' = true
reached ProbabilityTheory.IdentDistrib.prodMk = true
reached TailoredGameValue.tailored_halting_reduction = true
reached K2.FA.halting_reduction = true
reached K2.Catalogue.enumeration = true
reached K2.PartitionSum.source_no_val = true
reached K2.TransferBridge.chanDefs_benchDefs_gap = true
reached K2.TransferBridge.computable_chanDefs = true
reached K2.TransferBridge.computable_benchDefs = true
reached K2.HaltingGapReduction = false
reached K2.EffectiveCatalogueSelection = false
reached K2.MartonOneUse = false
reached K2.sumCapacityUncomputable_of_enumerated = true
reached ComputablePred.halting_problem_not_re = true
reached sorryAx = false
Starting fresh kernel replay at trust level 0
kernel accepted K2.K2_sum_capacity_uncomputable
kernel accepted K2.K2_capacity_region_uncomputable
kernel accepted K2.K2_capacity_region_uncomputable_L2
kernel accepted K2.no_computable_alphabet_family_algorithm
kernel accepted K2.no_computable_max_alphabet_algorithm_family
kernel accepted K2.no_computable_sum_capacity_alphabet_algorithm
kernel accepted K2.no_sum_capacity_approximation_scheme
kernel accepted K2.no_capacity_region_approximation_scheme
fresh kernel replay passed, 124593 constants matched
```

</details>

## 9. Reproduction

The appendix embeds the exact checked audit programs, not pointers into a temporary directory. These commands assume the pinned local toolchain, selected dependency objects and original K2 build already exist. Start Bash at the repository root with `lean` and `lake` on `PATH`. `A` in the commands is a **new scratch directory**, not the source-file abbreviation above.

```bash
set -eu -o pipefail
export LEAN_NUM_THREADS=2
cd multi-user-channels/broadcast-channel/lean4/
lean --version | grep -F '4.35.0-rc3'
BIN=$(lean --print-prefix)/bin
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
report="$PWD/KERNEL-AUDIT-1.md"
A=$(mktemp -d)
export A
mkdir -p "$A/src" "$A/build"
cp -R K2 "$A/src/"
python3 - "$report" "$A" <<'PY'
import hashlib, pathlib, re, sys
doc = pathlib.Path(sys.argv[1]).read_bytes()
out = pathlib.Path(sys.argv[2])
files = re.findall(rb'(?ms)^<!-- audit-source: ([A-Za-z.]+) ([a-f0-9]{64}) -->\n'
                   rb'```(?:lean|makefile)\n(.*?)^```$', doc)
assert len(files) == 13
for name, sha, data in files:
    assert hashlib.sha256(data).hexdigest().encode() == sha
    with (out / name.decode()).open("xb") as f:
        f.write(data)
PY
(cd "$A/src" && find K2 -type f -name '*.lean' -print0 |
  LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
(cd "$A/src" && find K2 -type f -name '*.lean' ! -name DefsAudit.lean -print0 |
  LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
for p in pinned MIPRE checkout .lake/packages/MIPRE local PFR checkout .lake/packages/PFR; do
  git -C "$p" --no-pager rev-parse HEAD
  (cd "$p" && find . \( -name .git -o -name .lake -o -name .elan \) -prune -o \
    -type f -name '*.lean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
done
for p in "$A/src/K2" pinned MIPRE checkout .lake/packages/MIPRE local PFR checkout .lake/packages/PFR; do
  grep -rnwE --include='*.lean' --exclude-dir=.git --exclude-dir=.lake --exclude-dir=.elan \
    'sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|sorryAx' "$p"
done
```

Do not silently treat a different manifest as the same audit. The main build and proof replay do not need `DefsAudit`; the last two auxiliary checks do. This order uses the original K2 records for trust-zero replay and compares those records with a fresh build, as in the audit.

```bash
ulimit -s 65536
lean -j2 -R "$A" "$A/Check.lean" > "$A/original-check.log"
lean -j2 -s65536 -R "$A" --run "$A/Recheck.lean" | tee "$A/replay.log"
orig="$PWD/.lake/build/lib/lean"
case ":$LEAN_PATH:" in
  *":$orig:"*) LEAN_PATH=${LEAN_PATH/"$orig"/"$A/build"} ;;
  *) echo 'Project path not found; refusing a non-isolated build' >&2; exit 1 ;;
esac
make -f "$A/Makefile" -j2 "$A/build/K2/MainTheorem.olean"
lean -j2 -R "$A" "$A/Check.lean" | tee "$A/fresh-check.log"
cmp "$A/original-check.log" "$A/fresh-check.log"
lean -j2 -R "$A" --run "$A/Compare.lean" "$orig"
lean -j2 -R "$A" -o "$A/build/Recheck.olean" "$A/Recheck.lean"
lean -j2 -s65536 -R "$A" "$A/Inventory.lean"
for f in Channels Boundary Broadcast Coupling Nonvacuity Raw Numerals; do
  lean -j2 -Dwarn.sorry=true -R "$A" -o "$A/build/$f.olean" "$A/$f.lean"
done
LEAN_NUM_THREADS=1 "$BIN/leanchecker" --verbose K2.ZPCtoFA K2.BinaryPFR K2.Defs
make -f "$A/Makefile" -j2 "$A/build/K2/DefsAudit.olean"
LEAN_NUM_THREADS=1 "$BIN/leanchecker" --verbose K2.DefsAudit
lean -j2 -Dwarn.sorry=true -R "$A" -o "$A/build/Joint.olean" "$A/Joint.lean"
```

The two **expected failing** portability probes are separate: `"$BIN/leanchecker" --verbose K2.MainTheorem` and `"$BIN/leanexport" K2.MainTheorem -- >/dev/null`. They are not a substitute for the successful replay above.

## Appendix: executable evidence

Each collapsible block contains a complete file. The SHA-256 comments are consumed by the extraction command. `Check` is a module consumer; `Recheck`, `Compare` and `Inventory` are external inspection tools, not axioms or imports of K2. The toy-channel proofs run without MIPRE or PFR. `Raw`, `Numerals` and `Joint` are additional **consequences** of the audited results, not purported second proofs of the deep reduction.

<details><summary><code>Makefile</code></summary>

<!-- audit-source: Makefile e6239d5011ba0ae63c221d9ef5e6307e44b25b905da533d0ef87f054d758ebaf -->
```makefile
src := $(A)/src
build := $(A)/build
imports = $(addprefix $(build)/,$(addsuffix .olean,$(subst .,/,$(shell sed -nE 's/^(public )?import (K2[.][A-Za-z0-9.]+)$$/\2/p' $(src)/$(1).lean))))
sources := $(wildcard $(src)/K2/*.lean $(src)/K2/*/*.lean)
targets := $(patsubst $(src)/%.lean,$(build)/%.olean,$(sources))
all: $(build)/K2/MainTheorem.olean $(build)/K2/DefsAudit.olean $(targets)
.DELETE_ON_ERROR:
.SECONDEXPANSION:
$(targets): $(build)/%.olean: $(src)/%.lean $$(call imports,$$*)
	@mkdir -p "$(@D)" "$(dir $(A)/log/$*.log)"
	@echo "Checking $*"
	@lean -j2 -Dwarn.sorry=true -R "$(src)" -o "$@" "$<" > "$(A)/log/$*.log" 2>&1 || { tail -35 "$(A)/log/$*.log"; exit 1; }
```

</details>

<details><summary><code>Check.lean</code></summary>

<!-- audit-source: Check.lean 25741c3a7673d18d50d74f56954099be855c1b4aa18b20c33a4f60c27177990f -->
```lean
module
import K2.MainTheorem

#check K2.K2_sum_capacity_uncomputable
#print axioms K2.K2_sum_capacity_uncomputable
#check K2.K2_capacity_region_uncomputable
#print axioms K2.K2_capacity_region_uncomputable
#check K2.K2_capacity_region_uncomputable_L2
#print axioms K2.K2_capacity_region_uncomputable_L2
#check K2.no_computable_alphabet_family_algorithm
#print axioms K2.no_computable_alphabet_family_algorithm
#check K2.no_computable_max_alphabet_algorithm_family
#print axioms K2.no_computable_max_alphabet_algorithm_family
#check K2.no_computable_sum_capacity_alphabet_algorithm
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm
#check K2.no_sum_capacity_approximation_scheme
#print axioms K2.no_sum_capacity_approximation_scheme
#check K2.no_capacity_region_approximation_scheme
#print axioms K2.no_capacity_region_approximation_scheme

open K2

example : ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalDMBC → RatRep,
    Computable f ∧ ∀ W, |(f W).toReal - SumCapacity W| ≤ ε :=
  K2_sum_capacity_uncomputable
example : ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalDMBC → List (RatRep × RatRep),
    Computable f ∧ ∀ W, ApproximatesCapacityRegion W (f W) ε :=
  K2_capacity_region_uncomputable
example : ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RationalDMBC → List (RatRep × RatRep),
    Computable f ∧ ∀ W, ApproximatesCapacityRegionL2 W (f W) ε :=
  K2_capacity_region_uncomputable_L2
example : ∀ ε : ℝ, 0 < ε → ¬ ∃ g : ℕ × ℕ × ℕ → Nat.Partrec.Code,
    Computable g ∧ ∀ W : RationalDMBC, ∃ L : List (RatRep × RatRep),
      Encodable.encode L ∈ (g (W.a, W.b, W.c)).eval (Encodable.encode W.toRaw) ∧
      ApproximatesCapacityRegion W L ε :=
  no_computable_alphabet_family_algorithm
example : ∀ ε : ℝ, 0 < ε → ¬ ∃ g : ℕ → Nat.Partrec.Code,
    Computable g ∧ ∀ W : RationalDMBC, ∃ L : List (RatRep × RatRep),
      Encodable.encode L ∈ (g (max W.a (max W.b W.c))).eval (Encodable.encode W.toRaw) ∧
      ApproximatesCapacityRegion W L ε :=
  no_computable_max_alphabet_algorithm_family
example : ∀ ε : ℝ, 0 < ε → ¬ ∃ g : ℕ × ℕ × ℕ → Nat.Partrec.Code,
    Computable g ∧ ∀ W : RationalDMBC, ∃ q : RatRep,
      Encodable.encode q ∈ (g (W.a, W.b, W.c)).eval (Encodable.encode W.toRaw) ∧
      |q.toReal - SumCapacity W| ≤ ε :=
  no_computable_sum_capacity_alphabet_algorithm
example : ¬ ∃ f : RationalDMBC → ℕ → RatRep, Computable₂ f ∧ ∀ W m,
    |(f W m).toReal - SumCapacity W| ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
  no_sum_capacity_approximation_scheme
example : ¬ ∃ f : RationalDMBC → ℕ → List (RatRep × RatRep), Computable₂ f ∧ ∀ W m,
    ApproximatesCapacityRegion W (f W m) ((1 : ℝ) / ((m : ℝ) + 1)) :=
  no_capacity_region_approximation_scheme

example (W : RationalDMBC) : Encodable.encode W = Encodable.encode W.toRaw := rfl
example (q : RatRep) : Encodable.encode q = Encodable.encode (q.neg, q.num, q.denPred) := rfl
example (W : RationalDMBC) (R : ℝ × ℝ) : R ∈ CapacityRegion W ↔ InCapacityRegion W R := Iff.rfl
example (W : RationalDMBC) :
    SumCapacity W = sSup {s | ∃ R ∈ CapacityRegion W, s = R.1 + R.2} := rfl
example (W : RationalDMBC) (R : ℝ × ℝ) :
    InCapacityRegion W R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (A B : ℕ) (C : Code W n A B), 0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 A / n ∧ R.2 - ε ≤ Real.logb 2 B / n ∧ C.avgJointError ≤ ε := Iff.rfl

#print axioms K2.inCapacityRegion_iff_anyCoupling
#print axioms K2.TransferBridge.sumCapacity_eq_toBATDMBC
#print axioms K2.TransferBridge.chanDefs_benchDefs_gap
#print axioms K2.TransferBridge.computable_chanDefs
#print axioms K2.TransferBridge.computable_benchDefs
#print axioms K2.FA.halting_reduction
#print axioms TailoredGameValue.tailored_halting_reduction
#print axioms K2.Catalogue.enumeration
#print axioms K2.PartitionSum.source_no_val
#print axioms ComputablePred.halting_problem_not_re
```

</details>

<details><summary><code>Compare.lean</code></summary>

<!-- audit-source: Compare.lean 2368de33c5fc365c2c42192b4f786f75ca2f974ef8b5e5f6c066539572642147 -->
```lean
import Lean
open Lean

def readData (f : System.FilePath) : IO ModuleData := do
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  let some (md, _) := parts.back? | throw <| IO.userError s!"no data {f}"
  unless md.constants.size == md.constNames.size do throw <| IO.userError s!"index size error {f}"
  return md

def main (args : List String) : IO Unit := do
  let [original] := args | throw <| IO.userError "expected original lib directory"
  initSearchPath (← findSysroot)
  let mut todo := [`K2.MainTheorem]
  let mut seen : NameHashSet := {}
  let mut total := 0
  let mut mismatch := 0
  let mut types := 0
  let mut uns := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let fresh ← findOLean m
    let old := (System.FilePath.mk original) / ((m.toString.replace "." "/") ++ ".olean")
    if fresh == old then throw <| IO.userError "same file"
    let md ← readData fresh
    let omd ← readData old
    if md.imports != omd.imports then throw <| IO.userError s!"imports differ: {m}"
    for i in md.imports do
      if i.module.getRoot == `K2 then todo := i.module :: todo
    let index := Std.HashMap.ofList (omd.constants.toList.map fun c => (c.name, c))
    if index.size != md.constants.size then
      IO.println s!"{m} original {index.size} constants; new {md.constants.size}"
    let mut changes := 0
    for c in md.constants do
      total := total + 1
      if c.isUnsafe || c.isPartial then
        uns := uns + 1
        IO.println s!"unsafe={c.isUnsafe}, partial={c.isPartial}: {c.name}"
      if c.isAxiom || c.type.hasSorry ||
          (c.value? (allowOpaque := true)).any (·.hasSorry) then
        throw <| IO.userError s!"broken fresh declaration {c.name}"
      if index[c.name]? != some c then
        changes := changes + 1
        if changes ≤ 2 then IO.println s!"{m}: non-identical record {c.name}"
        if (index[c.name]?.map (·.type)) != some c.type then types := types + 1
    mismatch := mismatch + changes
    if changes > 0 then IO.println s!"{m}: {changes} differences"
  IO.println s!"{seen.size} modules, {total} constants, unsafe or partial: {uns}, unequal records: {mismatch}, unequal or missing types: {types}"
```

</details>

<details><summary><code>Recheck.lean</code></summary>

<!-- audit-source: Recheck.lean e9ddc02b1c4f91374aefe8cebd3929d9a3d5a9550057cccda1b183b5111b7deb -->
```lean
import Lean
import Lean.Replay

open Lean

def roots : List (Name × Name) := [
  (`K2.K2_sum_capacity_uncomputable, `K2.SumCapacityUncomputable),
  (`K2.K2_capacity_region_uncomputable, `K2.CapacityRegionUncomputable),
  (`K2.K2_capacity_region_uncomputable_L2, `K2.CapacityRegionUncomputableL2),
  (`K2.no_computable_alphabet_family_algorithm, `K2.NoComputableAlphabetAlgorithmFamily),
  (`K2.no_computable_max_alphabet_algorithm_family, `K2.NoComputableMaxAlphabetAlgorithmFamily),
  (`K2.no_computable_sum_capacity_alphabet_algorithm, `K2.NoComputableSumCapacityAlgorithmFamily),
  (`K2.no_sum_capacity_approximation_scheme, `K2.NoSumCapacityApproximationScheme),
  (`K2.no_capacity_region_approximation_scheme, `K2.NoCapacityRegionApproximationScheme)]

abbrev Entry := Name × ConstantInfo
abbrev Store := Std.HashMap Name Entry
abbrev Clashes := Std.HashMap Name (List Entry)

def watched := [`K2, `MIPRE, `PFR, `MIPStarRE, `Mathlib, `Init]

def readAll : IO (Store × Clashes) := do
  let mut todo := [`K2.MainTheorem]
  let mut seen : NameHashSet := {}
  let mut defs : Store := Std.HashMap.emptyWithCapacity 1600000
  let mut extras : Clashes := {}
  let mut directHoles := 0
  while !todo.isEmpty do
    let mod := todo.head!
    todo := todo.tail!
    if seen.contains mod then continue
    seen := seen.insert mod
    let f ← findOLean mod
    let s := OLeanLevel.server.adjustFileName f
    let p := OLeanLevel.private.adjustFileName f
    let fs := if ← p.pathExists then #[f, s, p] else #[f]
    let parts ← readModuleDataParts fs
    let some (md, _) := parts.back? | throw <| IO.userError s!"missing: {mod}"
    if md.isModule && fs.size != 3 then throw <| IO.userError s!"no private data: {mod}"
    if md.constants.size != md.constNames.size then throw <| IO.userError s!"index: {mod}"
    for imp in md.imports do todo := imp.module :: todo
    let focus := [`K2, `PFR, `MIPRE, `MIPStarRE].contains mod.getRoot
    for n in md.constNames, c in md.constants do
      if c.name != n then throw <| IO.userError s!"wrong name: {mod}:{n}"
      if focus then
        if c.isAxiom then IO.println s!"AXIOM IN MODULE {mod} {n}"
        if c.type.hasSorry || (c.value? (allowOpaque := true)).any (·.hasSorry) then
          directHoles := directHoles + 1
          IO.println s!"DIRECT SORRY {mod} {n}"
      let (prev, defs') := defs.getThenInsertIfNew? n (mod, c)
      defs := defs'
      if prev.isSome then extras := extras.insert n ((mod, c) :: extras.getD n [])
  IO.println s!"imports incl. private & root: {seen.size}, names: {defs.size}, duplicate names: {extras.size}, direct holes (four packages): {directHoles}"
  for m in watched do
    IO.println s!"modules {m} = {(seen.toList.filter (·.getRoot == m)).length}"
  for m in [`MIPRE.TM.Universal.Spec, `MIPRE.Background.Orthonormalization.Orthogonalization.Basic,
      `Palomar.Challenge, `PFRChallenge.Challenge, `K2.DefsAudit] do
    IO.println s!"imported {m} = {seen.contains m}"
  return (defs, extras)

def pfrSide (m : Name) : Bool := m.getRoot == `PFR || m == `K2.BinaryPFR

def compatible (a b : ConstantInfo) : Bool :=
  a == b || (a.isTheorem && b.isTheorem && a.type == b.type && a.levelParams == b.levelParams)

def deps (c : ConstantInfo) : NameSet := Id.run do
  let mut ds := c.getUsedConstantsAsSet
  match c with
  | .inductInfo v => for n in v.all do ds := ds.insert n
  | .ctorInfo v => ds := ds.insert v.induct
  | .recInfo v => for r in v.rules do ds := ds ++ r.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return ds

def closeRoots (defs : Store) (extras : Clashes) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := (roots.map (·.1) ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]).map (·, `K2.MainTheorem)
  let mut keep : Std.HashMap Name ConstantInfo := {}
  let mut reached : NameHashSet := {}
  let mut dups : NameHashSet := {}
  let mut axs : NameHashSet := {}
  let mut numThm := 0
  let mut counts : Std.HashMap Name Nat := {}
  let ref ← importModules #[{module := `Init}] {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while !todo.isEmpty do
    let (n, parent) := todo.head!
    todo := todo.tail!
    if keep.contains n && !extras.contains n then continue
    let some e := defs[n]? | throw <| IO.userError s!"missing constant {n} from {parent}"
    let mut chosen := e
    if let some es := extras[n]? then
      dups := dups.insert n
      if !(es.all fun x => compatible x.2 e.2) then
        let [one] := (e :: es).filter (fun x => pfrSide parent == pfrSide x.1) |
          throw <| IO.userError s!"ambiguous {n} from {parent}: {(e :: es).map Prod.fst}"
        chosen := one
        if !keep.contains n then IO.println s!"resolved {n} from {parent} to {one.1}"
    let (m, c) := chosen
    if let some old := keep[n]? then
      if !compatible old c then throw <| IO.userError s!"conflicting dependencies on {n}"
      continue
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe/partial {m}:{n}"
    if c.isAxiom then
      unless allowed.contains n && ref.find? n == some c do
        throw <| IO.userError s!"unapproved axiom {m}:{n}"
      axs := axs.insert n
    if c.isTheorem then numThm := numThm + 1
    keep := keep.insert n c
    counts := counts.insert m.getRoot (counts.getD m.getRoot 0 + 1)
    reached := reached.insert m
    for d in deps c do
      if !keep.contains d || extras.contains d then todo := (d, m) :: todo
  unless allowed.all axs.contains do throw <| IO.userError "unexpectedly missing axiom"
  IO.println s!"closure {keep.size}, theorems {numThm}, modules {reached.size}, duplicate names reached {dups.size}, axioms {axs.toList}"
  for m in watched do
    IO.println s!"reached {m} = {counts.getD m 0} constants in {(reached.toList.filter (·.getRoot == m)).length} modules"
  for n in [`K2.binaryPFR, `PFR_conjecture', `ProbabilityTheory.IdentDistrib.prodMk,
      `TailoredGameValue.tailored_halting_reduction, `K2.FA.halting_reduction, `K2.Catalogue.enumeration,
      `K2.PartitionSum.source_no_val, `K2.TransferBridge.chanDefs_benchDefs_gap,
      `K2.TransferBridge.computable_chanDefs, `K2.TransferBridge.computable_benchDefs,
      `K2.HaltingGapReduction, `K2.EffectiveCatalogueSelection, `K2.MartonOneUse,
      `K2.sumCapacityUncomputable_of_enumerated, `ComputablePred.halting_problem_not_re, `sorryAx] do
    IO.println s!"reached {n} = {keep.contains n}"
  return keep

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (defs, extras) ← readAll
  let map ← closeRoots defs extras
  for (n, t) in roots do
    let some (.thmInfo th) := map[n]? | throw <| IO.userError s!"not theorem: {n}"
    unless th.type == mkConst t && th.levelParams.isEmpty do throw <| IO.userError s!"type: {n}"
  if args == ["scan"] then return
  IO.println "Starting fresh kernel replay at trust level 0"
  (← IO.getStdout).flush
  let q := [`Quot.mk, `Quot.lift, `Quot.ind]
  let replayMap := q.foldl (init := map) (·.erase ·)
  let env ← (← mkEmptyEnvironment 0).toKernelEnv.replay replayMap
  for (n, c) in map do
    unless env.find? n == some c do throw <| IO.userError s!"post-check failed for {n}"
  for (n, _) in roots do IO.println s!"kernel accepted {n}"
  IO.println s!"fresh kernel replay passed, {map.size} constants matched"
```

</details>

<details><summary><code>Inventory.lean</code></summary>

<!-- audit-source: Inventory.lean 628e1b6a7e06192d4d999c46633338a5af712201660dfc9dc2b7e41ff9968b15 -->
```lean
import Recheck
open Lean

def profile : IO Unit := do
  let (defs, extras) ← readAll
  let keep ← closeRoots defs extras
  let focus := [`K2, `MIPRE, `PFR, `MIPStarRE]
  for m in [`K2.Defs,`K2.MainTheorem,`MIPRE.TailoredMIP,`PFR.Main,`Mathlib.Computability.Halting] do
    IO.println s!"resolved object {m}: {← findOLean m}"
  let mut mods : NameHashSet := {}
  let mut reached : NameHashSet := {}
  let mut duplicates := 0
  let mut equiv := 0
  let mut ns : Std.HashMap Name Nat := {}
  let mut ps : Std.HashMap Name Nat := {}
  let mut todo := keep.toList.map Prod.fst
  let mut done : NameHashSet := {}
  for (n,(m,c)) in defs do
    if m.getRoot == `K2 then
      mods := mods.insert m
      if keep.contains n then reached := reached.insert m
    for (mod,ci) in (m,c) :: extras.getD n [] do
      let pack := mod.getRoot
      if !focus.contains pack then continue
      if ci.isUnsafe then ns := ns.insert pack (ns.getD pack 0 + 1)
      if ci.isPartial then
        ps := ps.insert pack (ps.getD pack 0 + 1)
        if (Compiler.isUnsafeRecName? ci.name).isNone then
          IO.println s!"other partial: {mod} {ci.name}"
    if keep.contains n then
      if let some es := extras[n]? then
        if es.all (fun e => e.2 == c) then duplicates := duplicates + 1
        else if es.all (fun e => compatible e.2 c) then
          equiv := equiv + 1
          IO.println s!"equivalent theorem {n} in {m :: es.map Prod.fst}"
        else IO.println s!"distinct types/definitions: {n} in {m :: es.map Prod.fst}"
  for m in mods.toList do
    if !reached.contains m then IO.println s!"no selected K2 record: {m}"
  IO.println s!"exact matches: {duplicates}; only theorem-compatible: {equiv}"
  for m in focus do
    IO.println s!"imported {m}, unsafe {ns.getD m 0}; partial {ps.getD m 0}"
  let std ← importModules #[{module := `Init}] {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if done.contains n then continue
    done := done.insert n
    let some e := defs[n]? | throw <| IO.userError s!"missing {n}"
    for (m,c) in e :: extras.getD n [] do
      if c.isAxiom && (![`propext,`Classical.choice,`Quot.sound].contains n || std.find? n != some c)
          || c.isPartial || c.isUnsafe then
        throw <| IO.userError s!"unapproved alternative {m} {n}"
      for d in deps c do
        if !done.contains d then todo := d :: todo
  IO.println s!"all-alternatives name closure: {done.size}; all approved"

#eval profile
```

</details>

<details><summary><code>Channels.lean</code></summary>

<!-- audit-source: Channels.lean c6bbb7b74d4d09b4d32cb963817d30d28622ac48378f2d5ae2e5cf6eb5e0a51c -->
```lean
module

public import K2.Defs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Test
open K2
open scoped BigOperators

abbrev Out (W : RationalDMBC) (n : ℕ) := (Fin n → Fin W.b) × (Fin n → Fin W.c)

variable {W : RationalDMBC} {n A B : ℕ} {R : ℝ × ℝ}

def mass (C : Code W n A B) := ∑ i, ∑ j, C.jointSuccessProb i j

lemma count (C : Code W n A B) :
    mass C = ∑ o : Out W n, W.blockProbJoint (C.enc (C.decY o.1) (C.decZ o.2)) o.1 o.2 := by
  let f (m : Fin A × Fin B) (o : Out W n) :=
    if (C.decY o.1, C.decZ o.2) = m then W.blockProbJoint (C.enc m.1 m.2) o.1 o.2 else 0
  calc
    _ = ∑ m, ∑ o, f m o := by
      simp only [mass, Code.jointSuccessProb, Fintype.sum_prod_type, f, Prod.mk.injEq]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ => by simp [f]

lemma total (x : Fin n → Fin W.a) :
    ∑ o : Out W n, W.blockProbJoint x o.1 o.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp [RationalDMBC.blockProbJoint_eq_mul, ← Finset.mul_sum, W.sum_blockProbZ, W.sum_blockProbY]

lemma nn (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) :
    0 ≤ W.blockProbJoint x y z := by
  rw [W.blockProbJoint_eq_mul]
  exact mul_nonneg (W.blockProbY_nonneg x y) (W.blockProbZ_nonneg x z)

theorem inputMass (C : Code W n A B) : mass C ≤ (W.a : ℝ)^n := by
  rw [count]
  calc
    _ ≤ ∑ o : Out W n, ∑ x : Fin n → Fin W.a, W.blockProbJoint x o.1 o.2 :=
      Finset.sum_le_sum fun o _ => Finset.single_le_sum (fun x _ => nn x o.1 o.2)
        (Finset.mem_univ (C.enc (C.decY o.1) (C.decZ o.2)))
    _ = _ := by rw [Finset.sum_comm]; simp [total (W := W)]

theorem sumLimit (d : ℕ) (hd : 0 < d)
    (cap : ∀ {n A B : ℕ} (C : Code W n A B), mass C ≤ (d : ℝ)^n)
    (hr : InCapacityRegion W R) : R.1 + R.2 ≤ Real.logb 2 d := by
  by_contra! h
  let δ := R.1 + R.2 - Real.logb 2 d
  have hδ : 0 < δ := sub_pos.mpr h
  let e := min (1/2 : ℝ) (δ/4)
  obtain ⟨N,H⟩ := hr.2.2 e (lt_min (by norm_num) (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (2/δ))
  have hN : N < n := Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hgap := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨A,B,C,hA,hB,h1,h2,herr⟩ := H n hN.le hn0
  have hsucc : (1/2 : ℝ) ≤ C.avgJointSuccess := by
    unfold Code.avgJointError at herr
    linarith [show e ≤ 1/2 from min_le_left _ _]
  change (1/2 : ℝ) ≤ ((A*B : ℕ):ℝ)⁻¹ * mass C at hsucc
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < ((A*B : ℕ):ℝ))] at hsucc
  push_cast at hsucc
  have hab : (A:ℝ) * B ≤ 2 * (d:ℝ)^n := by linarith [cap C]
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hab
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  rw [le_div_iff₀ hn'] at h1 h2
  have he := mul_le_mul_of_nonneg_right (show e ≤ δ/4 from min_le_right _ _) hn'.le
  dsimp only [δ] at he hgap
  linarith

theorem perfect (C : Code W n A B) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ i j, ∃ y z, C.decY y = i ∧ C.decZ z = j ∧ W.blockProbJoint (C.enc i j) y z = 1) :
    C.avgJointError = 0 := by
  have hm (i : Fin A) (j : Fin B) : 1 ≤ C.jointSuccessProb i j := by
    obtain ⟨y,z,hy,hz,hp⟩ := h i j
    let f (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) :=
      if C.decY y = i ∧ C.decZ z = j then W.blockProbJoint (C.enc i j) y z else 0
    have hf (a b) : 0 ≤ f a b := by unfold f; split; exact nn _ _ _; exact le_rfl
    have hy' := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, f a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hf a b) (Finset.mem_univ y)
    have hz' := Finset.single_le_sum (s := Finset.univ) (f := f y)
      (fun b _ => hf y b) (Finset.mem_univ z)
    exact le_trans (by simp [f, hy, hz, hp] : 1 ≤ f y z) (hz'.trans hy')
  have hmass : ((A * B : ℕ):ℝ) ≤ mass C := by
    simpa [mass] using (Finset.sum_le_sum (s := Finset.univ)
      fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => hm i j)
  refine le_antisymm ?_ C.avgJointError_nonneg
  unfold Code.avgJointError Code.avgJointSuccess
  rw [sub_nonpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < ((A*B : ℕ):ℝ)), one_mul]
  exact hmass

def copyBit : RationalDMBC where
  a := 2
  b := 2
  c := 2
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y x y := if x = y then 1 else 0
  W_Z x z := if x = z then 1 else 0
  W_Y_nonneg := by intros; split <;> norm_num
  W_Z_nonneg := by intros; split <;> norm_num
  W_Y_sum_one := by intro x; simp
  W_Z_sum_one := by intro x; simp

lemma logTwo (k : ℕ) : Real.logb 2 ((2^k : ℕ):ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem triangle (R : ℝ × ℝ) :
    InCapacityRegion copyBit R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 + R.2 ≤ 1 := by
  constructor
  · intro hr
    refine ⟨hr.1, hr.2.1, ?_⟩
    have h := sumLimit copyBit.a copyBit.a_pos inputMass hr
    rw [show copyBit.a = 2 from rfl, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at h
    exact h
  rintro ⟨h1,h2,h12⟩
  refine ⟨h1,h2,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N, fun n hn hn0 => ?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hl := (div_lt_iff₀ he).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
  let k := ⌊R.1 * n⌋₊
  have hk : (k:ℝ) ≤ R.1 * n := Nat.floor_le (by positivity)
  have hk' : R.1 * n < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := Nat.cast_le (α := ℝ) |>.mp (by nlinarith)
  let E : Fin (2^k) × Fin (2^(n-k)) ≃ (Fin n → Fin 2) :=
    Fintype.equivOfCardEq (by simp [← pow_add, Nat.add_sub_of_le hkn])
  let C : Code copyBit n (2^k) (2^(n-k)) :=
    ⟨fun i j => E (i,j), fun y => (E.symm y).1, fun z => (E.symm z).2⟩
  refine ⟨2^k, 2^(n-k), C, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [logTwo, le_div_iff₀ hn']; linarith
  · rw [logTwo, le_div_iff₀ hn', Nat.cast_sub hkn]; nlinarith
  · rw [perfect C (by positivity) (by positivity) (by
      intro i j
      refine ⟨E (i,j), E (i,j), by simp [C], by simp [C], ?_⟩
      simp [C, RationalDMBC.blockProbJoint, RationalDMBC.probJoint, RationalDMBC.probY,
        RationalDMBC.probZ, copyBit])]
    exact he.le

theorem copyCapacity : SumCapacity copyBit = 1 := by
  apply le_antisymm
  · apply csSup_le (sumCapacity_nonempty copyBit)
    rintro s ⟨R,h,rfl⟩
    exact ((triangle R).mp h).2.2
  · simpa using le_sumCapacity ((triangle (1,0)).mpr (by norm_num))

def coins : RationalDMBC where
  a := 2
  b := 2
  c := 2
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y _ _ := 1/2
  W_Z _ _ := 1/2
  W_Y_nonneg := by intros; norm_num
  W_Z_nonneg := by intros; norm_num
  W_Y_sum_one := by intro x; norm_num [Fin.sum_univ_two]
  W_Z_sum_one := by intro x; norm_num [Fin.sum_univ_two]

theorem coinMass (C : Code coins n A B) : mass C = 1 := by
  rw [count]
  exact total (W := coins) (fun _ : Fin n => ⟨0,coins.a_pos⟩)

theorem point (R : ℝ × ℝ) : InCapacityRegion coins R ↔ R = (0,0) := by
  constructor
  · intro h
    have hi := sumLimit 1 Nat.one_pos (W := coins) (fun C => by simp [coinMass C]) h
    simp only [Nat.cast_one, Real.logb_one] at hi
    exact Prod.ext (by simpa using le_antisymm (by linarith [h.2.1] : R.1 ≤ 0) h.1)
      (by simpa using le_antisymm (by linarith [h.1] : R.2 ≤ 0) h.2.1)
  · rintro rfl; exact zero_mem_capacityRegion _

theorem coinCapacity : SumCapacity coins = 0 := by
  apply le_antisymm _ (sumCapacity_nonneg _)
  apply csSup_le (sumCapacity_nonempty coins)
  rintro s ⟨R,h,rfl⟩
  rw [(point R).mp h]
  norm_num

example (C : Code coins 1 2 2) : C.avgJointError = 3/4 := by
  change 1 - (((2*2 : ℕ):ℝ)⁻¹ * mass C) = _
  rw [coinMass]
  norm_num

example : (1/2,1/2) ∈ CapacityRegion copyBit := (triangle _).mpr (by norm_num)
example : ¬ InCapacityRegion copyBit (1,1) := by rw [triangle]; norm_num
example : ¬ InCapacityRegion copyBit (-1,0) := by rw [triangle]; norm_num
example : ¬ InCapacityRegion coins (0,1/1000) := by rw [point]; norm_num

#print axioms triangle
#print axioms copyCapacity
#print axioms point
#print axioms coinCapacity

end Test
end
end
```

</details>

<details><summary><code>Boundary.lean</code></summary>

<!-- audit-source: Boundary.lean 2ceb577b7c4c5da86791a78096bbd64827d471ffe11eb5ed3acb2614024255c9 -->
```lean
module
public import Channels

@[expose] public section
noncomputable section
namespace Test
open K2

def singleton : RationalDMBC where
  a := 1
  b := 1
  c := 1
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y _ _ := 1
  W_Z _ _ := 1
  W_Y_nonneg := by intros; norm_num
  W_Z_nonneg := by intros; norm_num
  W_Y_sum_one := by intros; simp
  W_Z_sum_one := by intros; simp

theorem singletonRegion (R : ℝ × ℝ) : InCapacityRegion singleton R ↔ R = (0,0) := by
  constructor
  · intro h
    have h1 := inCapacityRegion_le_logb_left h
    have h2 := inCapacityRegion_le_logb_right h
    simp [singleton] at h1 h2
    exact Prod.ext (h1.antisymm h.1) (h2.antisymm h.2.1)
  · rintro rfl; exact zero_mem_capacityRegion _

theorem singletonValues : SumCapacity singleton = 0 ∧ MartonOneUse singleton = 0 := by
  constructor
  · exact le_antisymm (by simpa [singleton] using sumCapacity_le singleton) (sumCapacity_nonneg _)
  · exact le_antisymm (by simpa [singleton] using martonOneUse_le singleton) (martonOneUse_nonneg _)

def rightBit : RationalDMBC where
  a := 2
  b := 1
  c := 2
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y _ _ := 1
  W_Z x z := if z = x then 1 else 0
  W_Y_nonneg := by intros; norm_num
  W_Z_nonneg := by intros; split <;> norm_num
  W_Y_sum_one := by intros; simp
  W_Z_sum_one := by intros; simp

theorem rightOne : InCapacityRegion rightBit (0,1) := by
  refine ⟨le_rfl, zero_le_one, fun ε he => ⟨1, fun n _ hn => ?_⟩⟩
  let e : Fin (2^n) ≃ (Fin n → Fin 2) := finFunctionFinEquiv.symm
  let C : Code rightBit n 1 (2^n) :=
    ⟨fun _ j => e j, fun _ => 0, fun z => e.symm z⟩
  refine ⟨1,2^n,C,Nat.one_pos,by positivity,?_,?_,?_⟩
  · simpa using he.le
  · rw [logTwo, div_self (by positivity : (n:ℝ) ≠ 0)]
    exact sub_le_self _ he.le
  · rw [perfect C Nat.one_pos (by positivity) (by
      intro i j
      refine ⟨fun _ => ⟨0,rightBit.b_pos⟩,e j,Subsingleton.elim _ _,e.symm_apply_apply j,?_⟩
      simp [C, RationalDMBC.blockProbJoint, RationalDMBC.probJoint, RationalDMBC.probY,
        RationalDMBC.probZ, rightBit])]
    exact he.le

theorem rightRegion (R : ℝ × ℝ) :
    InCapacityRegion rightBit R ↔ R.1 = 0 ∧ 0 ≤ R.2 ∧ R.2 ≤ 1 := by
  constructor
  · intro h
    have h1 := inCapacityRegion_le_logb_left h
    have h2 := inCapacityRegion_le_logb_right h
    simp [rightBit] at h1 h2
    exact ⟨h1.antisymm h.1,h.2.1,h2⟩
  · rintro ⟨h1,h2,h3⟩
    exact inCapacityRegion_downward rightOne h1.ge h2 h1.le h3

theorem rightCapacity : SumCapacity rightBit = 1 := by
  refine le_antisymm ?_ (by simpa using le_sumCapacity rightOne)
  simpa [rightBit, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using sumCapacity_le rightBit

def trial : MartonTrial rightBit where
  q := 1
  u := 1
  v := 2
  q_pos := by decide
  u_pos := by decide
  v_pos := by decide
  pmf t := if t.2.2.1.val = t.2.2.2.val then 1/2 else 0
  pmf_nonneg := by intros; split <;> norm_num
  pmf_sum_one := by
    change (∑ t : Fin 1 × Fin 1 × Fin 2 × Fin 2,
      if t.2.2.1.val = t.2.2.2.val then (1:ℝ)/2 else 0) = 1
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
theorem rightMarton : MartonOneUse rightBit = 1 := by
  apply le_antisymm
  · simpa [rightBit, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using martonOneUse_le rightBit
  refine le_csSup (martonOneUse_bddAbove rightBit) ⟨trial, ?_⟩
  unfold MartonTrial.score MartonTrial.jointQY MartonTrial.jointQZ MartonTrial.jointUYQ
    MartonTrial.jointVZQ MartonTrial.jointUVQ RationalDMBC.probY RationalDMBC.probZ trial rightBit
  dsimp only
  norm_num [mutualInfo, condMutualInfo, shannonEntropy, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem rawTests :
    IsValidRawDMBC (1,2,1,[(1,2),(1,2)],[(1,1)]) ∧
    ¬ IsValidRawDMBC (0,1,1,[],[]) ∧
    ¬ IsValidRawDMBC (1,1,1,[],[(1,1)]) ∧
    ¬ IsValidRawDMBC (1,1,1,[(1,0)],[(1,1)]) ∧
    ¬ IsValidRawDMBC (1,1,1,[(2,2)],[(1,1)]) ∧
    ¬ IsValidRawDMBC (1,1,1,[(1,1)],[(1,2)]) ∧
    ¬ IsValidRawDMBC (2,2,1,[(1,1),(1,1),(0,1),(0,1)],[(1,1),(1,1)]) := by decide

theorem orientation :
    rightBit.toRaw = (2,1,2,[(1,1),(1,1)],[(1,1),(0,1),(0,1),(1,1)]) := by decide

example : ((⟨true,3,1⟩ : RatRep).toReal = -3/2) := by
  norm_num [RatRep.toReal, RatRep.toRat, RatRep.den]

example (W : RationalDMBC) (ε : ℝ) : ¬ ApproximatesCapacityRegion W [] ε := by
  intro h
  obtain ⟨_,hmem,_⟩ := h.1 _ (zero_mem_capacityRegion W)
  exact List.not_mem_nil hmem

example : ApproximatesCapacityRegion coins [(RatRep.zero,RatRep.zero)] 0 := by
  constructor
  · intro R h
    rw [(point R).mp h]
    simp
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨_, zero_mem_capacityRegion coins, by simp⟩

example : ¬ ApproximatesCapacityRegion coins
    [(RatRep.zero,RatRep.zero),(RatRep.ofNat 1,RatRep.zero)] (1/2) := by
  intro h
  obtain ⟨R,hR,hx,_⟩ := h.2 (RatRep.ofNat 1,RatRep.zero) (by simp)
  rw [(point R).mp hR] at hx
  norm_num at hx

example : ¬ ApproximatesCapacityRegion copyBit [(RatRep.zero,RatRep.zero)] (1/2) := by
  intro h
  obtain ⟨p,hp,hx,_⟩ := h.1 (1,0) ((triangle _).mpr (by norm_num))
  obtain rfl := List.mem_singleton.mp hp
  norm_num at hx

#print axioms singletonRegion
#print axioms singletonValues
#print axioms rightRegion
#print axioms rightCapacity
#print axioms rightMarton
#print axioms rawTests
#print axioms orientation
end Test
end
end
```

</details>

<details><summary><code>Broadcast.lean</code></summary>

<!-- audit-source: Broadcast.lean db750033a572b05db33a51bf86c273e347d30990e7a3dce8e301e897e7ed8a63 -->
```lean
module
public import Channels

@[expose] public section
noncomputable section
namespace Test
open K2

set_option maxHeartbeats 900000 in
lemma singleOutput {U V X Q : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Q] [Nonempty X]
    (p : U × V × X × Q → ℝ) (hn : ∀ t, 0 ≤ p t) (hs : ∑ t, p t = 1) :
    let r := fun s : X × Q => ∑ u, ∑ v, p (u,v,s.1,s.2)
    let a := fun s : U × X × Q => ∑ v, p (s.1,v,s.2)
    let b := fun s : V × X × Q => ∑ u, p (u,s.1,s.2)
    let c := fun s : U × V × Q => ∑ x, p (s.1,s.2.1,x,s.2.2)
    mutualInfo (fun s : Q × X => r (s.2,s.1)) + condMutualInfo a +
        condMutualInfo b - condMutualInfo c ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  intro r a b c
  have i := condMutualInfo_nonneg hn
  change 0 ≤ shannonEntropy a + shannonEntropy b - shannonEntropy p - shannonEntropy r at i
  let e : (U × V × Q) × X ≃ U × V × X × Q :=
    ⟨fun t => (t.1.1,t.1.2.1,t.2,t.1.2.2),
     fun t => ((t.1,t.2.1,t.2.2.2),t.2.2.1),fun _ => rfl,fun _ => rfl⟩
  have m : shannonEntropy c ≤ shannonEntropy p := by
    rw [← shannonEntropy_equiv e p]
    exact shannonEntropy_fst_le (p := fun t => p (e t)) (fun t => hn _)
  let e' : (X × Q) × U × V ≃ U × V × X × Q :=
    ⟨fun t => (t.2.1,t.2.2,t.1), fun t => (t.2.2,t.1,t.2.1),fun _ => rfl,fun _ => rfl⟩
  have s : ∑ x, ∑ q, r (x,q) = 1 := by
    simpa only [Fintype.sum_prod_type, e', Equiv.coe_fn_mk, r] using (Equiv.sum_comp e' p).trans hs
  have hx := shannonEntropy_le_logb_card (p := fun x => ∑ q, r (x,q))
    (fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hn _) s
  have ax : (fun t : X × Q => ∑ u, a (u,t.1,t.2)) = r := rfl
  have bx : (fun t : X × Q => ∑ v, b (v,t.1,t.2)) = r := by
    funext t; exact Finset.sum_comm
  have au : (fun t : U × Q => ∑ x, a (t.1,x,t.2)) = fun t => ∑ v, c (t.1,v,t.2) := by
    funext t; exact Finset.sum_comm
  have bv : (fun t : V × Q => ∑ x, b (t.1,x,t.2)) = fun t => ∑ u, c (u,t.1,t.2) := by
    funext t; exact Finset.sum_comm
  have aq : (fun q => ∑ u, ∑ x, a (u,x,q)) = fun q => ∑ x, r (x,q) := by
    funext q; exact Finset.sum_comm
  have bq : (fun q => ∑ v, ∑ x, b (v,x,q)) = fun q => ∑ x, r (x,q) := by
    funext q
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have cq : (fun q => ∑ u, ∑ v, c (u,v,q)) = fun q => ∑ x, r (x,q) := by
    rw [← aq]
    exact funext fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have swap : shannonEntropy (fun s : Q × X => r (s.2,s.1)) = shannonEntropy r :=
    shannonEntropy_equiv (Equiv.prodComm Q X) r
  unfold mutualInfo condMutualInfo
  rw [ax,bx,au,bv,aq,bq,cq,swap]
  linarith only [i,m,hx]

set_option maxHeartbeats 800000 in
lemma copiedUpper (T : MartonTrial copyBit) : T.score ≤ 1 := by
  let e : Fin T.u × Fin T.v × Fin 2 × Fin T.q ≃ Fin T.q × Fin T.u × Fin T.v × Fin copyBit.a :=
    ⟨fun t => (t.2.2.2,t.1,t.2.1,t.2.2.1),fun t => (t.2.1,t.2.2.1,t.2.2.2,t.1),
      fun _ => rfl,fun _ => rfl⟩
  let p := fun t => T.pmf (e t)
  have h := singleOutput p (fun _ => T.pmf_nonneg _) ((Equiv.sum_comp e T.pmf).trans T.pmf_sum_one)
  have y (x z : Fin 2) : copyBit.probY x z = if x = z then 1 else 0 := by
    change ((↑(if x = z then (1:ℚ) else 0) : ℝ)) = _
    split <;> simp
  have delta (f : Fin 2 → ℝ) (j : Fin 2) :
      (∑ x : Fin 2, f x * copyBit.probY x j) = f j := by
    simp only [y, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have qy : T.jointQY = fun t : Fin T.q × Fin 2 => ∑ u, ∑ v, p (u,v,t.2,t.1) := by
    funext t
    change ∑ u, ∑ v, ∑ x : Fin 2, p (u,v,x,t.1) * copyBit.probY x t.2 = _
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      delta (fun x => p (u,v,x,t.1)) t.2
  have uy : T.jointUYQ = fun t : Fin T.u × Fin 2 × Fin T.q => ∑ v, p (t.1,v,t.2) := by
    funext t
    change ∑ v, ∑ x : Fin 2, p (t.1,v,x,t.2.2) * copyBit.probY x t.2.1 = _
    exact Finset.sum_congr rfl fun v _ => delta (fun x => p (t.1,v,x,t.2.2)) t.2.1
  have vz : T.jointVZQ = fun t : Fin T.v × Fin 2 × Fin T.q => ∑ u, p (u,t.1,t.2) := by
    funext t
    change ∑ u, ∑ x : Fin 2, p (u,t.1,x,t.2.2) * copyBit.probZ x t.2.1 = _
    exact Finset.sum_congr rfl fun u _ => delta (fun x => p (u,t.1,x,t.2.2)) t.2.1
  unfold MartonTrial.score
  refine (sub_le_sub (add_le_add (add_le_add (min_le_left _ _) le_rfl) le_rfl) le_rfl).trans ?_
  rw [qy,uy,vz]
  rw [Fintype.card_fin,Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num)] at h
  exact h

def copyTrial : MartonTrial copyBit where
  q := 2
  u := 1
  v := 1
  q_pos := by decide
  u_pos := by decide
  v_pos := by decide
  pmf t := if t.1.val = t.2.2.2.val then 1/2 else 0
  pmf_nonneg := by intros; split <;> norm_num
  pmf_sum_one := by
    change (∑ t : Fin 2 × Fin 1 × Fin 1 × Fin 2,
      if t.1.val = t.2.2.2.val then (1:ℝ)/2 else 0) = 1
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

set_option maxHeartbeats 900000 in
theorem copyMarton : MartonOneUse copyBit = 1 := by
  apply le_antisymm
  · apply csSup_le (martonOneUse_nonempty _)
    rintro _ ⟨T,rfl⟩
    exact copiedUpper T
  refine le_csSup (martonOneUse_bddAbove copyBit) ⟨copyTrial, ?_⟩
  unfold MartonTrial.score MartonTrial.jointQY MartonTrial.jointQZ MartonTrial.jointUYQ
    MartonTrial.jointVZQ MartonTrial.jointUVQ RationalDMBC.probY RationalDMBC.probZ copyTrial copyBit
  dsimp only
  norm_num [mutualInfo, condMutualInfo, shannonEntropy, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

def splitBits : RationalDMBC where
  a := 2 * 2
  b := 2
  c := 2
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W_Y x y := if ((finProdFinEquiv (m:=2) (n:=2)).symm x).1 = y then 1 else 0
  W_Z x z := if ((finProdFinEquiv (m:=2) (n:=2)).symm x).2 = z then 1 else 0
  W_Y_nonneg := by intros; split <;> norm_num
  W_Z_nonneg := by intros; split <;> norm_num
  W_Y_sum_one := by intro x; simp
  W_Z_sum_one := by intro x; simp

theorem simultaneous : InCapacityRegion splitBits (1,1) := by
  refine ⟨zero_le_one,zero_le_one,fun ε he => ⟨1,fun n _ hn => ?_⟩⟩
  let e : Fin (2^n) ≃ (Fin n → Fin 2) := finFunctionFinEquiv.symm
  let C : Code splitBits n (2^n) (2^n) :=
    ⟨fun i j t => finProdFinEquiv (e i t,e j t),e.symm,e.symm⟩
  have hr : 1 - ε ≤ Real.logb 2 ((2^n : ℕ):ℝ) / n := by
    rw [logTwo,div_self (by positivity : (n:ℝ) ≠ 0)]
    exact sub_le_self _ he.le
  refine ⟨_,_,C,by positivity,by positivity,hr,hr,?_⟩
  rw [perfect C (by positivity) (by positivity) (by
    intro i j
    refine ⟨e i,e j,e.symm_apply_apply i,e.symm_apply_apply j,?_⟩
    simp [C, RationalDMBC.blockProbJoint, RationalDMBC.probJoint, RationalDMBC.probY,
      RationalDMBC.probZ, splitBits])]
  exact he.le

theorem square (R : ℝ × ℝ) :
    InCapacityRegion splitBits R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ 1 ∧ R.2 ≤ 1 := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,by simpa [splitBits] using inCapacityRegion_le_logb_left h,
      by simpa [splitBits] using inCapacityRegion_le_logb_right h⟩
  · rintro ⟨a,b,c,d⟩; exact inCapacityRegion_downward simultaneous a b c d

theorem splitCapacity : SumCapacity splitBits = 2 := by
  apply le_antisymm
  · have h := sumCapacity_le splitBits
    norm_num [splitBits] at h
    exact h
  · have h := le_sumCapacity simultaneous
    norm_num at h
    exact h

#print axioms copyMarton
#print axioms square
#print axioms splitCapacity
end Test
end
end
```

</details>

<details><summary><code>Coupling.lean</code></summary>

<!-- audit-source: Coupling.lean 03d1b8fc601f4a011f54de65a5b27a21a92a3de3d9bee3a39fcfbe7c7235e6fb -->
```lean
module
public import Channels
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Test
open K2

def parity (y z : Fin 2) : Fin 2 := if y = z then 0 else 1
def law (x y z : Fin 2) : ℝ := if parity y z = x then 1/2 else 0
def parityCode : Code coins 1 2 2 :=
  ⟨fun i j _ => parity i j,fun y => y 0,fun z => z 0⟩

lemma yMarg (x y : Fin 2) : ∑ z : Fin 2, law x y z = coins.probY x y := by
  change _ = (↑((1:ℚ)/2) : ℝ)
  fin_cases x <;> fin_cases y <;> norm_num [law,parity,Fin.sum_univ_two]
lemma zMarg (x z : Fin 2) : ∑ y : Fin 2, law x y z = coins.probZ x z := by
  change _ = (↑((1:ℚ)/2) : ℝ)
  fin_cases x <;> fin_cases z <;> norm_num [law,parity,Fin.sum_univ_two]

theorem differentErrors :
    parityCode.avgJointError = 3/4 ∧ parityCode.avgJointErrorWith law = 1/2 := by
  constructor
  · change 1 - (((2*2 : ℕ):ℝ)⁻¹ * mass parityCode) = _
    rw [coinMass]
    norm_num
  have ev (f : Fin 1 → Fin 2) (j : Fin 2) : f 0 = j ↔ f = fun _ => j := by
    constructor
    · intro h; funext t; rw [Fin.eq_zero t]; exact h
    · rintro rfl; rfl
  have success (i j : Fin 2) :
      (∑ y : Fin 1 → Fin coins.b, ∑ z : Fin 1 → Fin coins.c,
        if parityCode.decY y = i ∧ parityCode.decZ z = j then
          blockProbWith (W := coins) law (parityCode.enc i j) y z else 0) = 1/2 := by
    change (∑ y : Fin 1 → Fin 2, ∑ z : Fin 1 → Fin 2,
      if y 0 = i ∧ z 0 = j then ∏ t : Fin 1, law (parity i j) (y t) (z t) else 0) = 1/2
    simp_rw [ev, ite_and]
    simp [law]
  unfold Code.avgJointErrorWith
  simp_rw [success]
  norm_num

theorem noGain (R : ℝ × ℝ) :
    (0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∃ (A B : ℕ) (C : Code coins n A B), 0 < A ∧ 0 < B ∧
      R.1 - ε ≤ Real.logb 2 A / n ∧ R.2 - ε ≤ Real.logb 2 B / n ∧
      C.avgJointErrorWith law ≤ ε) ↔ R = (0,0) := by
  rw [← inCapacityRegion_iff_anyCoupling coins R law
    (by intros; unfold law; split <;> norm_num) yMarg zMarg]
  exact point R

#print axioms differentErrors
#print axioms noGain
end Test
end
end
```

</details>

<details><summary><code>Nonvacuity.lean</code></summary>

<!-- audit-source: Nonvacuity.lean b06280f39025ec3b416fc0a1f00c9e450c3e00942e9265e33317e870d068bcbc -->
```lean
module
public import K2.Defs

@[expose] public section
noncomputable section
namespace Sanity
open K2

def bin (k : ℕ) (x : ℝ) : ℕ := ⌊x * ((k:ℝ)+1)⌋₊
def rep (k i : ℕ) : RatRep := ⟨false,i,k⟩

lemma roundDown {k : ℕ} {x ε : ℝ} (hx : 0 ≤ x) (h : 1 / ((k:ℝ)+1) < ε) :
    0 ≤ (rep k (bin k x)).toReal ∧ (rep k (bin k x)).toReal ≤ x ∧
    |x - (rep k (bin k x)).toReal| ≤ ε := by
  rw [RatRep.toReal_of_false (by rfl)]
  simp only [rep, RatRep.den, Nat.cast_add, Nat.cast_one, bin]
  have hk : (0:ℝ) < k+1 := by positivity
  have hb := Nat.floor_le (mul_nonneg hx hk.le)
  have hu := Nat.lt_floor_add_one (x * (k+1))
  have hlo := (div_le_iff₀ hk).mpr hb
  refine ⟨by positivity, hlo, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply le_trans _ h.le
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk]
  linarith

theorem feasible (W : RationalDMBC) (ε : ℝ) (hε : 0 < ε) :
    (∃ q : RatRep, |q.toReal - SumCapacity W| ≤ ε) ∧
    ∃ L, ApproximatesCapacityRegion W L ε ∧ ApproximatesCapacityRegionL2 W L ε := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
  constructor
  · refine ⟨rep k (bin k (SumCapacity W)), ?_⟩
    rw [abs_sub_comm]
    exact (roundDown (sumCapacity_nonneg W) hk).2.2.trans (by linarith)
  let bound (d : ℕ) := Finset.range (bin k (Real.logb 2 d) + 1)
  let grid := (bound W.b ×ˢ bound W.c).image (fun p => (rep k p.1,rep k p.2))
  let ok (p : RatRep × RatRep) := InCapacityRegion W (p.1.toReal,p.2.toReal)
  let L := (grid.filter ok).toList
  have incl (x : ℝ) (d : ℕ) (hx : x ≤ Real.logb 2 d) : bin k x ∈ bound d := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ k+1))))
  have h₂ : ApproximatesCapacityRegionL2 W L ε := by
    constructor
    · intro R hR
      obtain ⟨a,a',ha⟩ := roundDown hR.1 hk
      obtain ⟨b,b',hb⟩ := roundDown hR.2.1 hk
      refine ⟨(rep k (bin k R.1),rep k (bin k R.2)), ?_, ?_⟩
      · refine Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(bin k R.1,bin k R.2), Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩,
            inCapacityRegion_downward hR a b a' b'⟩)
        · exact incl _ _ (inCapacityRegion_le_logb_left hR)
        · exact incl _ _ (inCapacityRegion_le_logb_right hR)
      · have hs {x : ℝ} (h : |x| ≤ ε/2) : x^2 ≤ (ε/2)^2 := by
          simpa using (pow_le_pow_left₀ (abs_nonneg x) h 2)
        dsimp only
        nlinarith [hs ha,hs hb]
    · intro p hp
      have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      exact ⟨(p.1.toReal,p.2.toReal), h, by simp [sq_nonneg]⟩
  exact ⟨L,approximatesCapacityRegion_of_L2 hε.le h₂,h₂⟩

#print axioms feasible
end Sanity
end
end
```

</details>

<details><summary><code>Raw.lean</code></summary>

<!-- audit-source: Raw.lean e746a30c73c70f139c739e3c6af506651f663d384515ab998a7db62890fdadeb -->
```lean
module
public import K2.MainTheorem

@[expose] public section
noncomputable section
namespace Direct
open K2

def rates (W : RationalDMBC) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ (A B : ℕ) (C : Code W n A B), 0 < A ∧ 0 < B ∧
      r.1 - δ ≤ Real.logb 2 A / n ∧ r.2 - δ ≤ Real.logb 2 B / n ∧
      1 - ((↑(A * B : ℕ) : ℝ)⁻¹ * ∑ i, ∑ j, ∑ y, ∑ z,
        if C.decY y = i ∧ C.decZ z = j then
          ∏ t : Fin n, ((W.W_Y (C.enc i j t) (y t) : ℝ) * (W.W_Z (C.enc i j t) (z t) : ℝ))
        else 0) ≤ δ

def target (W : RationalDMBC) : ℝ := sSup {s | ∃ r, rates W r ∧ s = r.1+r.2}
example : rates = InCapacityRegion := rfl
example : target = SumCapacity := rfl

abbrev Triple := Bool × ℕ × ℕ
def value (p : Triple) : ℝ :=
  let x := (p.2.1:ℝ) / ((p.2.2:ℝ)+1)
  if p.1 then -x else x

theorem noProgram (ε : ℝ) (h : 0 < ε) :
    ¬ ∃ p : Nat.Partrec.Code, ∀ W : RationalDMBC, ∃ t : Triple,
      Encodable.encode t ∈ p.eval (Encodable.encode W.toRaw) ∧
      |value t - target W| ≤ ε := by
  rintro ⟨p,hp⟩
  choose t ht using hp
  let f : RationalDMBC → RatRep := fun W => ⟨(t W).1,(t W).2.1,(t W).2.2⟩
  have hc : Partrec (fun W : RationalDMBC => p.eval (Encodable.encode W.toRaw)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const p)
      (Computable.encode.comp RationalDMBC.primrec_toRaw.to_comp)
  apply K2_sum_capacity_uncomputable ε h
  refine ⟨f, Computable.encode_iff.mp (Partrec.of_eq_tot hc fun W => (ht W).1), ?_⟩
  intro W
  have heq : (f W).toReal = value (t W) := by
    cases hb : (t W).1 <;> simp [f, RatRep.toReal, RatRep.toRat, RatRep.den, value, hb]
  rw [heq]
  exact (ht W).2

#print axioms noProgram
end Direct
end
end
```

</details>

<details><summary><code>Numerals.lean</code></summary>

<!-- audit-source: Numerals.lean c675c5574fd87a90bfec85c9fabcc8ea4fcd752a3bb33e8203b39721bffd0d23 -->
```lean
module
import Raw

open K2
namespace Digits

def j (a b : ℕ) := if a < b then b * b + a else a * a + a + b
def seq {α : Type} (e : α → ℕ) (l : List α) := l.foldr (fun x n => j (e x) n + 1) 0
def table := seq (fun x : ℕ × ℕ => j x.1 x.2)
def input (t : RawDMBC) :=
  j t.1 (j t.2.1 (j t.2.2.1 (j (table t.2.2.2.1) (table t.2.2.2.2))))
def out (b : Bool) (n d : ℕ) := j (if b then 1 else 0) (j n d)
def rat (q : RatRep) := out q.neg q.num q.denPred
def net := seq (fun p : RatRep × RatRep => j (rat p.1) (rat p.2))

lemma seqEq {α : Type} [Encodable α] {e : α → ℕ}
    (h : ∀ x, Encodable.encode x = e x) (l : List α) : Encodable.encode l = seq e l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Encodable.encode_list_cons, h, ih]
    rfl

lemma inputEq (W : RationalDMBC) : Encodable.encode W.toRaw = input W.toRaw := by
  have e (l : List (ℕ × ℕ)) : Encodable.encode l = table l := seqEq (fun _ => rfl) _
  unfold input
  rw [← e, ← e]
  rfl

lemma ratEq (q : RatRep) : Encodable.encode q = rat q := by
  rcases q with ⟨(_|_),n,d⟩ <;> rfl

lemma netEq (l : List (RatRep × RatRep)) : Encodable.encode l = net l := by
  apply seqEq
  rintro ⟨r,s⟩
  rw [Encodable.encode_prod_val, ratEq, ratEq]
  rfl

theorem noNumberEstimate (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ F : ℕ →. ℕ, Nat.Partrec F ∧ ∀ t : RawDMBC, ∀ h : IsValidRawDMBC t,
      ∃ (b : Bool) (n d : ℕ), out b n d ∈ F (input t) ∧
        |Direct.value (b,n,d) - Direct.target (RationalDMBC.ofValidRaw ⟨t,h⟩)| ≤ ε := by
  rintro ⟨F,hF,h⟩
  obtain ⟨p,rfl⟩ := Nat.Partrec.Code.exists_code.mp hF
  apply Direct.noProgram ε hε
  refine ⟨p, fun W => ?_⟩
  obtain ⟨b,n,d,hout,happrox⟩ := h W.toRaw W.isValid_toRaw
  have heq : RationalDMBC.ofValidRaw ⟨W.toRaw,W.isValid_toRaw⟩ = W :=
    RationalDMBC.equivValidRaw.left_inv W
  rw [heq] at happrox
  refine ⟨(b,n,d),?_,happrox⟩
  rw [inputEq]
  cases b <;> exact hout

theorem noNumberNet (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ F : ℕ →. ℕ, Nat.Partrec F ∧ ∀ t : RawDMBC, ∀ h : IsValidRawDMBC t,
      ∃ L, net L ∈ F (input t) ∧
        ApproximatesCapacityRegion (RationalDMBC.ofValidRaw ⟨t,h⟩) L ε := by
  rintro ⟨F,hF,h⟩
  obtain ⟨p,rfl⟩ := Nat.Partrec.Code.exists_code.mp hF
  apply no_computable_alphabet_family_algorithm ε hε
  refine ⟨fun _ => p, Computable.const p, fun W => ?_⟩
  obtain ⟨L,hout,happrox⟩ := h W.toRaw W.isValid_toRaw
  have heq : RationalDMBC.ofValidRaw ⟨W.toRaw,W.isValid_toRaw⟩ = W :=
    RationalDMBC.equivValidRaw.left_inv W
  rw [heq] at happrox
  exact ⟨L, by rw [netEq, show Encodable.encode W = input W.toRaw from inputEq W]; exact hout,
    happrox⟩

example (f : RationalDMBC → RatRep) :
    Computable f ↔ Nat.Partrec (fun n => Part.bind (Encodable.decode (α := RationalDMBC) n)
      fun a => (Part.some (f a)).map Encodable.encode) := Iff.rfl
example (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

#print axioms inputEq
#print axioms netEq
#print axioms noNumberEstimate
#print axioms noNumberNet
end Digits
```

</details>

<details><summary><code>Joint.lean</code></summary>

<!-- audit-source: Joint.lean ed46f0afd8746bc909121d675298f599fcfe533ac4bb4fcd9b25faef2b0616d8 -->
```lean
module
import K2.MainTheorem
import K2.DefsAudit
import Broadcast

open K2
namespace Extra

example (W : JointRationalDMBC) : Encodable.encode W = Encodable.encode W.toRaw := rfl
example : Test.copyBit = noiselessBitChannel := rfl
example : Test.splitBits = parallelBitChannel := rfl

theorem rawJoint (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ p : Nat.Partrec.Code, ∀ W : JointRationalDMBC, ∃ q : ℤ × ℕ,
      Encodable.encode q ∈ p.eval (Encodable.encode W.toRaw) ∧
      |(q.1 : ℝ) / ((q.2 : ℝ) + 1) - JointSumCapacity W| ≤ ε := by
  rintro ⟨p, hp⟩
  choose f hf using hp
  have hc : Partrec (fun W : JointRationalDMBC => p.eval (Encodable.encode W.toRaw)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const p)
      (Computable.encode.comp JointRationalDMBC.primrec_toRaw.to_comp)
  have hcomp : Computable f :=
    Computable.encode_iff.mp (Partrec.of_eq_tot hc fun W => (hf W).1)
  apply sumCapacityUncomputableIntPair_iff.mpr K2_sum_capacity_uncomputable ε hε
  refine ⟨fun W => f W.toJoint, hcomp.comp RationalDMBC.primrec_toJoint.to_comp, fun W => ?_⟩
  simpa only [intPairToReal, Nat.cast_add, Nat.cast_one, RationalDMBC.jointSumCapacity_toJoint]
    using (hf W.toJoint).2

theorem jointRegion : JointCapacityRegionUncomputable :=
  jointCapacityRegionUncomputable_of_capacityRegionUncomputable K2_capacity_region_uncomputable

theorem jointFamily : JointNoComputableAlphabetAlgorithmFamily :=
  jointNoComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    K2_capacity_region_uncomputable

theorem tables : NoComputableTableOnlyAlphabetAlgorithmFamily :=
  noComputableTableOnlyAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    K2_capacity_region_uncomputable

theorem boundedFamily (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ g : ℕ → Nat.Partrec.Code, Computable g ∧
      ∀ M (W : RationalDMBC), W.a ≤ M → W.b ≤ M → W.c ≤ M →
        ∃ L, Encodable.encode L ∈ (g M).eval (Encodable.encode W.toRaw) ∧
          ApproximatesCapacityRegion W L ε := by
  rintro ⟨g, hg, h⟩
  exact no_computable_max_alphabet_algorithm_family ε hε
    ⟨g, hg, fun W => h (max W.a (max W.b W.c)) W (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms rawJoint
#print axioms jointRegion
#print axioms jointFamily
#print axioms tables
#print axioms boundedFamily
#print axioms JointRationalDMBC.inJointCapacityRegion_iff_marginals
#print axioms RationalDMBC.primrec_toJoint
#print axioms StochasticCode.exists_deterministic_le_with
#print axioms inStochasticCapacityRegion_iff
#print axioms Code.exists_shrink
#print axioms capacityRegion_eq_closure_strictlyAchievable
#print axioms isCompact_capacityRegion
#print axioms exists_mem_capacityRegion_sum_eq_sumCapacity
#print axioms convex_capacityRegion
#print axioms martonOneUse_le_logb_add_logb
#print axioms RationalDMBC.martonOneUse_eq_of_equiv
#print axioms noiselessBitChannel_capacityRegion
#print axioms noiselessBitChannel_sumCapacity
#print axioms noiselessBitChannel_martonOneUse
#print axioms parallelBitChannel_capacityRegion
#print axioms parallelBitChannel_sumCapacity
#print axioms parallelBitChannel_martonOneUse
#print axioms RatRep.exists_toRat
#print axioms sumCapacityUncomputableIntPair_iff
#print axioms capacityRegionUncomputableIntPair_iff

end Extra
```

</details>
