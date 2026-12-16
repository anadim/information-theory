# Palomar-Grade Adversarial Lean 4 Audit: `K2.MainTheorem`

| | |
|---|---|
| **Auditor** | Independent zero-trust kernel audit run reusing nothing from the authors' tooling. |
| **Date** | 2026-12-14 (UTC) |
| **Target** | `multi-user-channels/broadcast-channel/lean4/` → `K2.MainTheorem`, `K2.Defs`, `K2.TransferBridge` |
| **Toolchain** | `leanprover/lean4:v4.35.0-rc3` only, via the project's local Elan installation. No toolchain was downloaded, no project file was modified, and no shared rebuild was triggered. Scratch work stayed in the session folder and heavy jobs ran under `nice`. |
| **Artifacts** | The separate `kernel-audit-2-artifacts/` archive (written below as `{ARTIFACTS}`) holds every auditor `.lean`, `.py`, `.sh` and `.json` file and every raw `.out` log. |

---

## 0. Verdict

# ✅ PALOMAR-CERTIFIED

I certify the eight theorems at **`K2/MainTheorem.lean:551, 556, 561, 567, 572, 578, 585, 591`**:

- They are kernel-valid proofs of **closed** propositions.
- They faithfully formalize **uniform uncomputability**, in Mathlib's standard `Computable` / `Nat.Partrec.Code` sense, of the **textbook capacity region and sum capacity**. The textbook source is El Gamal–Kim, *Network Information Theory*, Ch. 5, and Cover–Thomas §15.6.
- The objects are finite two-receiver discrete memoryless broadcast channels with private messages and rational transition matrices.
- Every theorem depends on exactly the axioms **`[propext, Classical.choice, Quot.sound]`**.

The proofs were re-checked from an empty environment by:

- the Lean kernel: 124,593 constants;
- the independent Rust kernel `nanoda` 0.4.17: 125,819 declarations;
- per-module replay: 45/45 modules.

| Severity | Count |
|---|---|
| CRITICAL: unsound, fails to kernel-check, or uses a non-standard axiom | **0** |
| STATEMENT-BUG: formal statement ≠ advertised theorem | **0** |
| MAJOR: vacuity, cheated encoding, quantifier bug, hidden hypothesis, or upstream trick | **0** |
| MINOR | **0** |
| INFO: docstring wording, claim bookkeeping, or tooling caveats (§8) | **12** |

**Claims in the build announcement that I refute or correct.** None of these concern the mathematics.

1. **"46 files, 29,492 lines" is inaccurate** (F-5).
   - The `K2/` tree has **46 files and 31,218 lines**. That count includes the unimported scratch file `K2/DefsAudit.lean`, which has 2,993 lines.
   - The import closure of `K2.MainTheorem` is **45 files and 28,225 lines**.
2. **"0 sorry" is true for `K2/` and for the entire 12,545-module import closure, but not for the upstream trees** (F-6).
   - PFR has **6** `sorry` and MIPRE-formalization has **10** `sorry`.
   - All 16 are in files that `K2.MainTheorem` never imports.
3. **The stock `leanchecker` does not pass on 5 of the 45 modules** (F-7).
   - The cause is a tooling clash: PFR re-declares 4 names that Mathlib also declares.
   - This is not a soundness defect. My per-module kernel replay passes all 45 modules (§6.6). Two independent whole-closure checks, the Lean kernel from an empty environment and nanoda, pass everything the 8 theorems depend on (§6.8–§6.9).

---

## 1. Scope, provenance and pins

| Item | Value |
|---|---|
| `K2/Defs.lean` | 3,765 lines, sha256 `727c58089588482ad6f911a6707ce6748f452f4262653a4c5c0697b0745ab0a1`; read in full |
| `K2/MainTheorem.lean` | 650 lines, sha256 `5863e2d09f8463ef379646332772988df667207ffe0f22027b4396e4dc85254a`; read in full |
| `K2/TransferBridge.lean` | 376 lines, sha256 `bbdc58cdb55a80a1220c240e2e0ed8d26d837e99a6a8f213ad19b4e1fa535b8b`; read in full |
| `lakefile.toml` | `a981f9f0e91a6d3bbfc9a99d27279f2dd9de847ccb6f3e6844430c0dad438423`. It has no `leanOptions`. It requires MIPRE by `path = "pinned MIPRE checkout"` with `copy = true`, and PFR by git `rev = "3dc4c452…"`. |
| `lake-manifest.json` | `2c9d9920ba4002268259dc799a8bdc8b48dd6746ccdd6e3714363092d2c8a3c9` (19 packages) |
| `lean-toolchain` | `leanprover/lean4:v4.35.0-rc3` (sha256 `bc84812c94489d1e3e191baa1dc10d5eb684382d7fe9d2a5ab085e72c1c67e47`) |
| Closure manifest | The `sha256sum` listing of the 45 K2 files in the import closure hashes to `d7e2493ea824886371188f8b60d07aad9634eb59472b7fd381929bd80b34d0b2`. I re-verified it as **unchanged at the end of the audit**. It is archived as `{ARTIFACTS}/k2_closure_manifest.sha256`; check it with `sha256sum -c` from the project root. |
| Build freshness | `lake build K2.MainTheorem --no-build` reports "All targets up-to-date (10425 jobs)". `K2/MainTheorem.olean`, `.olean.server` and `.olean.private` are stamped 17:48Z, after every closure source was last modified (latest is `MainTheorem.lean` at 17:48:19Z). |
| Dependency pins | mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` (= tag `v4.35.0-rc3`)<br>PFR `3dc4c45214d4fc62391a9250b6d6cea41adbe9e9` (teorth/pfr)<br>MIPStarRE `5fc363bc8b77b1a6bbdaaeea634f1b0f3ff0ad79` (LionSR)<br>MIPRE is a path-copy of `pinned MIPRE checkout` @ `5926bdff`, byte-identical to `.lake/packages/MIPRE`<br>All package checkouts are clean, and every upstream commit was confirmed to exist via the GitHub API. |
| Import closure | **12,545 modules**, all using the module system. Counted independently twice: by the raw-olean walker (`AxiomWalk.out`) and by a source-level import BFS (`ImportClosureBFS.py`). One module, `Lake.Util.Casing`, has no source in the scanned roots. |

---

## 2. The eight certified statements

Every theorem has **no binders and no hypotheses**, and its type is **a single `K2.Defs` constant**. I confirmed this three ways:

- `#check` in module mode (`AuditAxioms.lean:15–22`);
- the raw-olean root scan (`AxiomWalk3.out`, `[root] … type-consts=[…]`);
- `nanoda`'s independent pretty-printer (`nanoda_pp.txt`).

| # | Theorem (`MainTheorem.lean` line) | Type (definition in `Defs.lean`) | Meaning |
|---|---|---|---|
| 1 | `K2_sum_capacity_uncomputable` (551) | `SumCapacityUncomputable` (2829–2832) | ∀ε>0, ¬∃ computable `f : RationalDMBC → RatRep` with \|f(W) − C_Σ(W)\| ≤ ε for **all** W |
| 2 | `K2_capacity_region_uncomputable` (556) | `CapacityRegionUncomputable` (2839–2842) | ∀ε>0, ¬∃ computable `f : RationalDMBC → List (RatRep × RatRep)` whose output is an ε-Hausdorff-ℓ∞ approximation of 𝒞(W) for all W |
| 3 | `K2_capacity_region_uncomputable_L2` (561) | `CapacityRegionUncomputableL2` (3111–3114) | Same as 2, with Euclidean ℓ₂ Hausdorff distance (3092–3098) |
| 4 | `no_computable_alphabet_family_algorithm` (567) | `NoComputableAlphabetAlgorithmFamily` (2850–2857) | ∀ε>0, ¬∃ computable `gen : ℕ×ℕ×ℕ → Nat.Partrec.Code` such that `gen(a,b,c)` halts on `encode W` with an ε-approximating list |
| 5 | `no_computable_max_alphabet_algorithm_family` (572) | `NoComputableMaxAlphabetAlgorithmFamily` (3153–3160) | Same as 4, but indexed by M = max(a,b,c) |
| 6 | `no_computable_sum_capacity_alphabet_algorithm` (578) | `NoComputableSumCapacityAlgorithmFamily` (2865–2872) | Same as 4, but for a rational ε-approximation of C_Σ |
| 7 | `no_sum_capacity_approximation_scheme` (585) | `NoSumCapacityApproximationScheme` (3123–3127) | ¬∃ `Computable₂ f : RationalDMBC → ℕ → RatRep` with \|f W m − C_Σ(W)\| ≤ 1/(m+1). This is the **textbook definition of a computable real-valued function**, negated. |
| 8 | `no_capacity_region_approximation_scheme` (591) | `NoCapacityRegionApproximationScheme` (3137–3141) | ¬∃ `Computable₂` scheme producing 1/(m+1)-Hausdorff approximations of 𝒞(W) |

`nanoda` printed the core definitions directly from the kernel export. Its output agrees with Lean's `#print` (`AuditAxioms.out`) and with the source text:

```lean
def K2.SumCapacityUncomputable : Prop :=
  ∀ (ε : ℝ), 0 < ε → ¬∃ f : K2.RationalDMBC → K2.RatRep,
    Computable f ∧ ∀ (W : K2.RationalDMBC), |(f W).toReal - K2.SumCapacity W| ≤ ε

def K2.InCapacityRegion (W : K2.RationalDMBC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
    ∃ (A B : ℕ) (C : K2.Code W n A B),
      0 < A ∧ 0 < B ∧
      R.1 - ε ≤ Real.logb 2 A / n ∧ R.2 - ε ≤ Real.logb 2 B / n ∧
      C.avgJointError ≤ ε

def K2.SumCapacity (W : K2.RationalDMBC) : ℝ :=
  sSup (Set.ofPred fun s => ∃ R, K2.InCapacityRegion W R ∧ s = R.1 + R.2)
```

---

## 3. Definition-by-definition adversarial review against the textbook

**Reference model** (El Gamal–Kim §5.1; Cover–Thomas §15.6):

- **Channel and code.** A DM-BC is (𝒳, p(y₁,y₂|x), 𝒴₁×𝒴₂). A (2^{nR₁}, 2^{nR₂}, n) code has message sets [1:2^{nR₁}]×[1:2^{nR₂}], an encoder xⁿ(m₁,m₂), and decoders m̂₁(y₁ⁿ) and m̂₂(y₂ⁿ).
- **Error.** (M₁,M₂) is uniform, and P_e^{(n)} = P{(M̂₁,M̂₂) ≠ (M₁,M₂)}.
- **Region.** A pair (R₁,R₂) is achievable if there are codes with P_e^{(n)} → 0. The capacity region 𝒞 is the **closure** of the achievable set.
- **Sum capacity.** C_Σ = max{R₁+R₂ : (R₁,R₂) ∈ 𝒞}.
- **EGK Lemma 5.1.** 𝒞 depends on p(y₁,y₂|x) only through the conditional marginals p(y₁|x) and p(y₂|x).

### 3.1 Channel: `RationalDMBC` (Defs 469–481)

- **Fields.** It stores `a b c : ℕ` with `0 < a, b, c`, so the alphabets `Fin a`, `Fin b` and `Fin c` are nonempty. It also stores the rational marginal tables `W_Y : Fin a → Fin b → ℚ` and `W_Z : Fin a → Fin c → ℚ`.
- **Stochasticity.** The structure carries proofs of nonnegativity and of row sums equal to 1, so both tables are stochastic matrices.
- **No extra assumptions.** There is no degradedness, less-noisy or binary restriction.
- **Rationality.** Restricting to rational entries is the standard input class for computability statements (F-4).

### 3.2 Memorylessness (Defs 486–493, 538–555)

- **Block probabilities.** `blockProbY` = ∏ᵢ W_Y(yᵢ|xᵢ) and `blockProbZ` = ∏ᵢ W_Z(zᵢ|xᵢ).
- **Joint law.** `blockProbJoint` = ∏ᵢ W_Y·W_Z (492–493), and `blockProbJoint_eq_mul` (552) factors it.
- **Product coupling.** The coupling of the two outputs is fixed to the product. §3.5 shows this loses no generality.

### 3.3 Codes: `Code W n A B` (Defs 1290–1293)

```lean
structure Code (W : RationalDMBC) (n A B : ℕ) where
  enc  : Fin A → Fin B → (Fin n → Fin W.a)
  decY : (Fin n → Fin W.b) → Fin A
  decZ : (Fin n → Fin W.c) → Fin B
```

- **Structure.** This is exactly EGK's deterministic encoder and pair of decoders for two private messages. Receiver Y decodes only M₁ and sees only yⁿ; receiver Z decodes only M₂ and sees only zⁿ.
- **No leakage.** There is no common message, no feedback, and no decoder access to xⁿ, the messages, or the other receiver's output. Any of these would have been a statement bug; none is present.
- **Determinism.** Deterministic encoders are WLOG for average-error regions: a randomized code is an average of deterministic ones, so some deterministic member is at least as good.

### 3.4 Error probability (Defs 1300–1361)

- **Joint success.** `jointSuccessProb C m₁ m₂ = Σ_{y,z} 1[decY y = m₁ ∧ decZ z = m₂] · Wⁿ(y,z | enc m₁ m₂)` (1308–1310).
- **Averaging.** `avgJointSuccess = (A·B)⁻¹ Σ_{m₁,m₂} jointSuccessProb` (1351–1352), and `avgJointError = 1 − avgJointSuccess` (1361).
- **Match.** This is **exactly** EGK's P_e^{(n)} = P{(M̂₁,M̂₂) ≠ (M₁,M₂)} under uniform messages. It is the joint error, not a weaker per-receiver criterion. The per-receiver errors `avgErrorY` and `avgErrorZ` (1355, 1358) are also defined.
- **Factorization.** `jointSuccessProb_eq_mul` (1334) proves the product factorization.

### 3.5 `InCapacityRegion` (Defs 1624–1632) equals the textbook 𝒞(W) exactly

**(⊇) Achievable pairs are in the formal region.**

- Suppose R is textbook-achievable, using ⌈2^{nRᵢ}⌉ messages with P_e^{(n)} → 0.
- Then log₂⌈2^{nR₁}⌉/n ≥ R₁, and for every ε the error is eventually ≤ ε. So R satisfies the formal predicate.
- The formal region is closed (`isClosed_capacityRegion`, 1801), so it contains the closure of the achievable set.

**(⊆) Points of the formal region lie in the closure.**

- Suppose R satisfies the predicate, and fix δ > 0.
- Diagonalize over ε_k = min(δ, 1/k) and their thresholds N_k. This gives, for every large n, a code with rates ≥ R−δ and error ≤ ε_k → 0.
- Shrink the message sets to exactly ⌈2^{n(Rᵢ−δ)}⌉. Averaging the average error over uniformly random *product* sub-message-sets returns the original average error, so some product subset is no worse.
- Hence ((R₁−δ)⁺, (R₂−δ)⁺) is achievable. Letting δ→0 puts R in the closure.

**Therefore `CapacityRegion W` (1635–1636) = 𝒞(W).** The remaining design choices are also sound:

- **Product coupling is WLOG.** `inCapacityRegion_iff_marginalError` (1946) is a project theorem, kernel-checked here. It shows the formal region equals the region defined by `avgErrorY ≤ ε ∧ avgErrorZ ≤ ε`, a criterion that depends only on W_Y and W_Z. Any coupling p(y,z|x) with these marginals satisfies max(P_e1, P_e2) ≤ P_e ≤ P_e1 + P_e2, so the closure region is the same for **every** DM-BC with marginals (W_Y, W_Z). This is EGK Lemma 5.1, and the docstring at Defs 462–468 states it.
- **Average vs maximal error.** For private-message BCs the two regions coincide by expurgation. The formal definition uses average error, as EGK does.
- **Units.** Rates are in bits: `Real.logb 2`, where Mathlib defines `logb b x = log x / log b` (`Mathlib/Analysis/SpecialFunctions/Log/Base.lean:43–44`, printed from the olean in `AuditMathlibDefs.out`).
- **Quantifier order.** The order ∀ε ∃N₀ ∀n≥N₀ ∃code means *all sufficiently large n*, which is the standard strong form, not "infinitely many n". The guard `0 < n` is harmless. Using ε as both rate slack and error bound is harmless by monotonicity.
- **No cheating decoders.** The converse bounds `inCapacityRegion_le_logb_left/right` (1672, 1725) give R₁ ≤ log₂ b and R₂ ≤ log₂ c. The exact toy regions in §5 also show the predicate is neither too loose nor too tight.
- **Operational, not single-letter (Shannon/Marton check).**
  - The formal region is the *operational* capacity region. It is not a single-letter formula such as Marton's inner bound, ∪_{p(u,v,x)} {R₁ ≤ I(U;Y), R₂ ≤ I(V;Z), R₁+R₂ ≤ I(U;Y)+I(V;Z)−I(U;V)}.
  - This is the right choice. The capacity region of the general two-receiver DM-BC is an open problem: Marton's region is an inner bound, known to be tight only for special classes (degraded, less noisy, more capable, deterministic, semi-deterministic; EGK Chs. 5 and 8).
  - Formalizing "capacity" as Marton's formula would have been a STATEMENT-BUG. Formalizing it operationally makes the theorem about the true capacity region, whatever its single-letter form.
  - On channels where Marton's region is the capacity, the formal region agrees with the single-letter formula exactly (§5).

### 3.6 `SumCapacity` (Defs 1639–1640): the `sSup` junk-value trap is closed

On ℝ, `sSup ∅ = 0` and `sSup` of an unbounded set is 0. Neither case can occur:

- **Nonempty.** `zero_mem_capacityRegion` (1642) and `sumCapacity_nonempty` (1784).
- **Bounded.** `sumCapacity_bddAbove` (1778) and `sumCapacity_le` (1795) give C_Σ ≤ log₂ b + log₂ c.
- **Compact.** The region is closed (1801) and bounded, so it is compact. I proved this independently as `isCompact_capacityRegion` (`AuditToy.lean:622`). The supremum is therefore attained and equals the textbook max.

`Set.ofPred` is Mathlib's set-builder (`Mathlib/Data/Set/Defs.lean:67`); `setOf` is a deprecated alias for it.

### 3.7 Rational outputs: `RatRep` (Defs 77–130)

- **Value.** A `RatRep` is `± num / (denPred + 1)`, with `toRat` at 97–98 and `toReal` at 101. The denominator is never 0, so there is no division-by-zero junk.
- **Encoding.** `Primcodable` comes from `RatRep ≃ Bool × ℕ × ℕ` (123–130).
- **Honesty.** Every rational is representable, and outputs are honest finite rationals.

### 3.8 Input encoding (Defs 828, 907–1123)

**Construction.**

- `Primcodable RationalDMBC` (1112–1113) is `Primcodable.ofEquiv` along `equivValidRaw` (1076).
- `equivValidRaw` maps into the subtype (1109–1110) of `RawDMBC = ℕ × ℕ × ℕ × List (ℕ×ℕ) × List (ℕ×ℕ)` (907) cut out by a **primitive-recursive validity test** (910–916; `primrecPred_isValidRawDMBC`, 957). The test checks that:
  - a, b, c > 0;
  - the list lengths are a·b and a·c;
  - every entry (num, den) has den > 0 and is coprime (728–729);
  - every row sums to 1 (785–788).
- `toRaw` (961–968) lists (a, b, c) followed by the row-major tables as reduced pairs `ratToPair q = (q.num.toNat, q.den)` (828).

**What I machine-checked.**

- `Encodable.encode W = Encodable.encode W.toRaw` holds by **`rfl`** (`AuditToy.lean:686`, `AuditAxioms.lean:88`).
- `toRaw` is `Primrec` (`AuditToy.lean:682`; project lemma `RationalDMBC.primrec_toRaw` at 1123).
- `W ↦ W.a` is `Computable` (`AuditToy.lean:688`).
- The toy raw tables evaluate by kernel `decide` (`AuditToy.lean:692–693`).

**Consequence.** The algorithm receives exactly the finite transition table in a canonical, injective, primitive-recursively decodable encoding. No oracle bits are hidden in the input: no capacity value, no halting information, no hint. The encoding is not artificially hard either, since any standard encoding of the table is primrec-interconvertible with this one.

The theorem types elaborate with `K2.instPrimcodableRationalDMBC` and `K2.RatRep.instPrimcodable` (`AuditAxioms.out`). Those types are constants already fixed in `K2.Defs`, so no instance declared later can change their meaning.

### 3.9 Approximation notions

- **`ApproximatesCapacityRegion` (2817–2823) is two-sided.** Every region point is within ε (coordinatewise) of some list point, *and* every list point is within ε of some region point. That is Hausdorff distance ≤ ε in ℓ∞.
- **Why two-sided matters.** A one-sided version could be trivial: a dense grid would satisfy the first half. That cheat is absent. An empty list cannot qualify because the region is nonempty.
- **`ApproximatesCapacityRegionL2` (3092–3098)** is the analogous two-sided definition with Euclidean distance.

### 3.10 Uncomputability predicates and quantifiers

- **Shape.** All predicates have the form `∀ ε > 0, ¬ ∃ f, Computable f ∧ ∀ W, spec(W, f W, ε)` (2829–2842, 3111–3114). This is the strong fixed-accuracy form.
- **Theorems 7 and 8** (3123–3141) negate the textbook notion of a computable real-valued map, using `Computable₂` and accuracy 1/(m+1).
- **Family predicates** (2850–2872, 3153–3160) quantify over a `Computable gen` producing `Nat.Partrec.Code`. Each requires `Encodable.encode L ∈ (gen dims).eval (Encodable.encode W)`, i.e. the program halts with exactly the encoding of the output.
- **No quantifier problems.** No quantifier is inverted, no ε is fixed or existential, and no W is restricted.

### 3.11 Mathlib primitives

I printed these from the oleans (`AuditMathlibDefs.lean/.out`) and compared them with the pinned Mathlib sources:

| Primitive | Location |
|---|---|
| `Computable f := Partrec (f : α →. σ)`; `Partrec`; `Computable₂` | `Mathlib/Computability/Partrec.lean:231–248` |
| `Nat.Partrec.Code.eval` | Mathlib |
| `Real.logb` | `Log/Base.lean:43–44` |
| `Encodable.encode` | Mathlib |
| `ComputablePred.halting_problem`, `ComputablePred.halting_problem_not_re` | `Mathlib/Computability/Halting.lean:65, 68` |

The statement closure (§6.4) is 2,248 constants drawn only from `K2.Defs`, Mathlib, `Init` and Batteries, with **0 duplicate names** and **0 K2 names shadowing root names**. Neither the project nor an upstream package re-defines any of these primitives.

### 3.12 Attack matrix

| Attack tried | Outcome | Evidence |
|---|---|---|
| Vacuous spec: no function at all satisfies it, so "¬∃ computable" is trivial | **Refuted.** Classical approximators exist for every ε>0. | `AuditToy.lean:613, 668, 675` |
| Degenerate `Computable`: an encoding that makes everything or nothing computable | **Refuted** | `AuditToy.lean:682–693`; Defs 1116 (`computable_iff`), 1123 |
| Junk `sSup` | **Refuted** | Defs 1642, 1778, 1784, 1795, 1801; `AuditToy.lean:622` |
| Region too large: error ignored or decoders cheat | **Refuted** | `AuditToy.lean:391, 459, 580`; Defs 1672, 1725 |
| Region too small, e.g. only {(0,0)} | **Refuted** | `AuditToy.lean:357, 366, 534, 557` |
| Wrong error criterion | Joint average error equals EGK's definition and is equivalent to the per-receiver criterion | Defs 1361, 1946 |
| Coupling cheat via the product joint law | WLOG | Defs 1946 + EGK Lemma 5.1 |
| One-sided "approximation" | **Refuted**: both directions are required | Defs 2817–2823, 3092–3098 |
| Quantifier inversion or a restricted W | **Refuted** | Defs 2829–2872 verbatim; `nanoda_pp.txt` |
| Hidden hypotheses in theorem types | **None**: closed constants, no binders | `AuditAxioms.lean:15–22`; `AxiomWalk3.out` `[root]` |
| Project or upstream re-definition or shadowing of Mathlib (`Computable`, `logb`, `Encodable.encode`, …) | **None** | `AxiomWalk3.out`: statement closure has 0 names with ≠ 1 declaration; 77 K2 constants, all from `K2.Defs`; 0 K2 constants whose K2-stripped name exists. The look-alikes `K2.Catalogue.encode`, `K2.BoolAndTransfer.Code` and `K2.RatRep.toReal` are flagged globally but are **not** in the statement closure. The statement uses `Encodable.encode` (`pp.fullNames` in `AuditAxioms.out`). |
| Notation, macro or delaborator tricks making the printed statement differ from the term | **None.** K2 has 0 `notation`/`macro`/`syntax`/`elab`/`delab`/`app_unexpander`, and nanoda's independent printer agrees. | §6.1; `nanoda_pp.txt` |
| Exported vs private olean divergence (module system) | **None**: typeDiff = 0, valueDiff = 0 | `AuditParts.out` |
| Bridge swaps in a different capacity notion mid-proof | **None.** `K2.TransferBridge` proves the internal `BoolAndTransfer` model has the *same* error, region and sum capacity as `K2.Defs` (TransferBridge 36, 46, 65). Theorem types mention only `K2.Defs` constants. | TransferBridge 27–72 |
| Upstream `sorry` or `axiom` leaking into the closure | **None** | §6.3, §7 |
| Kernel bypass (`native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `debug.skipKernelTC`, `#exit`) | **None** in K2 sources; **none** reached in the kernel closure | §6.1, §6.3 |

---

## 4. Logical structure of the eight theorems

```
Proof path actually used (MainTheorem.lean):
  Thm 1 (551) := sumCapacityUncomputable_of_pointwise pointwiseChannelTransfer         (487)
             = sumCapacityUncomputable_of_enumerated enumeratedCatalogue pointwiseChannelTransfer   (344)
               ├─ enumeratedCatalogue (483) := K2.Catalogue.enumeration
               ├─ pointwiseChannelTransfer (537): TransferBridge.chanDefs/benchDefs, gap lemma TransferBridge:238
               ├─ K2.FA.halting_reduction, K2.PartitionSum.source_no_val, Partrec.rfind
               └─ contradiction with Mathlib ComputablePred.halting_problem_not_re 0
  Thm 2 (556) ⇐ Thm 1 via capacityRegionUncomputable_of_sumCapacityUncomputable (Defs 2936; ε-region ⇒ 2ε-sum)
  Thm 3 (561) ⇐ Thm 2 via Defs 3116 (ℓ₂ ≤ ε ⇒ ℓ∞ ≤ ε)
  Thm 7 (585) ⇐ Thm 1 via Defs 3129 (take m = 0)
  Thm 8 (591) ⇐ Thm 2 via Defs 3143 (take m = 0)
  Thm 4 (567) ⇐ Thm 2 via Defs 2971 (Classical.choose + Nat.Partrec.Code.eval_part ⇒ a Computable f; contradicts Thm 2)
  Thm 5 (572) ⇐ Thm 4 via Defs 3162 (re-index max(a,b,c) primitive-recursively)
  Thm 6 (578) ⇐ Thm 1 via Defs 2990 (same argument as Defs 2971, for sum capacity)
  (wiring: MainTheorem 487–531 `*_of_pointwise`, instantiated at 551–592 with `pointwiseChannelTransfer`)

Auditor-proved equivalences (AuditFamilyEquiv.lean, EXIT=0, standard axioms only):
  exists_family_iff  (line 28): ∃ computable Code-generator family  ⟺  ∃ computable total function
  family_iff_region  (line 71): Thm 4 ⟺ Thm 2
  maxFamily_iff_region (line 78): Thm 5 ⟺ Thm 2
  sumFamily_iff_sum  (line 85): Thm 6 ⟺ Thm 1
```

The whole package therefore stands or falls with **Theorem 1**, and Theorem 1 is fully kernel-checked.

The alternative conditional route through `HaltingGapReduction` (Defs 2882) and `sumCapacityUncomputable_of_haltingGap` (Defs 2891, which ends in `ComputablePred.halting_problem 0` at 2932) is also sound. However, it is not the route the main theorems use.

---

## 5. Non-vacuity and toy channels

All results are machine-checked in `AuditToy.lean` (715 lines; EXIT=0; 0 errors; 0 `sorry`). All 15 `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`. These are formal Lean theorems about the project's own definitions, not numerical simulations.

| Toy channel (`AuditToy` line) | Textbook 𝒞 / C_Σ | Formal result (line) |
|---|---|---|
| `trivialW`, \|𝒳\|=\|𝒴\|=\|𝒵\|=1 (126) | {(0,0)} / 0 | `CapacityRegion = {(0,0)}` (140); `SumCapacity = 0` (158) |
| `uselessW`, a=b=c=2 with W_Y ≡ W_Z ≡ ½, so the output is independent of the input (278) | {(0,0)} / 0 | region = {(0,0)} (292); C_Σ = 0 (305) |
| `twoBitW`: X=(X₁,X₂), Y=X₁, Z=X₂, all noiseless (323) | [0,1]² / 2 | (1,1) ∈ 𝒞 via an explicit zero-error code (357); 𝒞 = [0,1]² (366); C_Σ = 2 (381); (3/2, 0) ∉ 𝒞 (391) |
| `sameW`: binary X, Y=Z=X noiseless (400) | {R ≥ 0 : R₁+R₂ ≤ 1} / 1 | converse R₁+R₂ ≤ 1 by counting (459); time-sharing line (534); 𝒞 = triangle (557); C_Σ = 1 (567); (½,½) ∈ 𝒞 (577); (1,1) ∉ 𝒞 (580) |

**What the tests show.**

- `twoBitW` and `sameW` together separate "two independent inputs" from "one shared codeword". A definition that let both receivers decode from separate inputs would give [0,1]² for `sameW`, but it gives the triangle.
- The predicate is neither empty nor trivial.
- The numbers match the textbook regions of the degraded or deterministic BC exactly.

**Cross-check against the single-letter (Marton / deterministic-BC) formulas.** These channels lie in classes where Marton's inner bound equals the capacity region. For the deterministic BC (Y = f(X), Z = g(X)) the capacity is ∪_{p(x)} {R₁ ≤ H(Y), R₂ ≤ H(Z), R₁+R₂ ≤ H(Y,Z)} (Marton 1977; Pinsker 1978; EGK Ch. 8).

| Channel | Single-letter evaluation | Formal Lean result |
|---|---|---|
| `trivialW` | X is constant, so every mutual information is 0 and the region is {(0,0)} | {(0,0)} ✔ |
| `uselessW` | (Y,Z) ⫫ X, so I(X;Y) = I(X;Z) = 0 and the region is {(0,0)} | {(0,0)} ✔ |
| `twoBitW` | Deterministic; X uniform on {0,1}² gives H(Y) = H(Z) = 1 and H(Y,Z) = 2. No p(x) does better, since H(Y), H(Z) ≤ 1. Region [0,1]². | [0,1]², C_Σ = 2 ✔ |
| `sameW` | Deterministic and degraded with Y = Z = X, so H(Y) = H(Z) = H(Y,Z) = H(X) ≤ 1, giving R₁+R₂ ≤ 1. Superposition coding gives the same answer. | triangle, C_Σ = 1 ✔ |

**Non-vacuity of the uncomputability specifications.**

- `exists_sumCapacity_approximator` (613) shows that for every ε>0 *some* (non-computable) f satisfies the spec of Theorem 1.
- `exists_region_approximator` (668), built from `exists_region_list` (631) with a compactness-based finite ε-net, does the same for Theorem 2.
- So the theorems mean exactly that "the satisfiable spec has **no computable** witness". They are not vacuous.
- Computable non-constant functions on `RationalDMBC` also exist (`audit_computable_a`, 688), so `Computable` is not degenerate on this type.

---

## 6. Soundness evidence (kernel level)

### 6.1 Source scans of `K2/`

I scanned all 46 files after stripping comments. Result: **0** `sorry`, **0** `admit`, **0** `axiom` declarations, **0** `unsafe`, **0** `partial def`, **0** `opaque`, **0** `implemented_by`, **0** `extern`.

- **0** `native_decide`, `decide +native`, `ofReduceBool`, `ofReduceNat` or `trustCompiler`.
- **0** `debug.skipKernelTC`, `addDeclWithoutChecking` or `unsafeCast`.
- **0** `#exit`.
- **0** `notation`, `macro`, `macro_rules`, `syntax`, `elab`, `infix`, `delab` or `app_unexpander`.

The only options set are `maxHeartbeats` (25), `synthInstance.maxSize` (24), `linter.unusedSectionVars` (5) and `exponentiation.threshold` (1). All are performance or lint options with no soundness effect. `MainTheorem.lean:54` sets `synthInstance.maxSize 1536`.

### 6.2 `#check` and `#print axioms` in module mode (`AuditAxioms.lean`, starts with `module`)

- All 8 theorems report `[propext, Classical.choice, Quot.sound]`.
- So do the seams `pointwiseChannelTransfer`, `enumeratedCatalogue` and `FA.halting_reduction`.
- Every statement-level definition is pinned by `rfl`/`Iff.rfl` against an independent hand transcription (`AuditAxioms.lean:47–150`).
- A fully expanded restatement of Theorem 1 is proved from the K2 term (`audit_restated_sum_capacity_uncomputable`, 153; standard axioms).

### 6.3 Raw-olean axiom walker (`AxiomWalk.lean`)

- **Loaded.** 12,545 modules and 860,393 names.
- **Closure.** The over-approximate dependency closure of the 8 roots is **124,626 constants** from 3,968 modules.
- **Axioms reached.** Only `propext` (Init.Core), `Quot.sound` and `Classical.choice` (Init.Prelude).
- **Red flags.** 0 unresolved names; 0 `partial`; 0 `unsafe`; `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` and `Lean.trustCompiler` are **not reached**.
- **Opaques.** 66 are reached, all benign: Mathlib `irreducible_def` wrappers (`Real.wrapped`, `Complex.wrapped`, `Asymptotics.wrapped`, …), `String.Internal.append` and `Lean.opaqueId`.

### 6.4 Statement-closure scan (`AxiomWalk3.lean`)

- **Size and kinds.** The closure of the 8 theorem *types* has 2,248 constants: 1,103 def, 632 thm, 217 inductive, 259 ctor, 21 rec, 3 quot, 11 opaque (all Mathlib `wrapped`), and 2 axioms (`Quot.sound` and `Classical.choice`; `propext` occurs only in proofs).
- **Hygiene.** 0 `unsafe` or `partial`; 0 names with ≠ 1 declaration.
- **K2 contribution.** 77 K2 constants, all from `K2.Defs`, and 0 of them shadow a root name.
- **Roots.** Each of the 8 root types references exactly one K2 predicate.

### 6.5 Module-system olean-part consistency (`AuditParts.lean`)

I compared the exported, server and private parts of each olean:

- `K2.Defs`: 509/509/623 constants, **typeDiff = 0, valueDiff = 0**.
- `K2.MainTheorem`: 43/43/44 constants, typeDiff = 0, valueDiff = 0.
- `K2.TransferBridge`: 32/32/37 constants, typeDiff = 0, valueDiff = 0.

The only kind differences are expected:

- Theorems appear as proof-stripped `axiom` entries in the exported and server parts (290 instances, including the 8 roots).
- Two non-exposed helpers outside the statement closure appear as "axiom vs def": `K2.gcdFold_eq_gcd._f` and `K2.instReprRatRep.repr`.

`@[expose] public section` (Defs 45) makes every statement-relevant definition body visible downstream.

### 6.6 Per-module kernel replay (`ModReplay.lean`) and tamper controls

- **Method.** Each module's own constants are re-typechecked with `Kernel.Environment.replay` on top of its build-time (`.exported`-level) import environment.
- **Result.** **45/45 modules OK** (41 + 4 runs), totalling **4,111 constants**. Examples: `K2.Defs` 623, `K2.PartitionSum` 674, `K2.MainTheorem` 44, `K2.TransferBridge` 37.
- **Tamper controls (`ModReplayTamper.lean`).**
  - The untampered control replays OK.
  - *tamper-1* swaps the type of `K2_sum_capacity_uncomputable` to `False`: **REJECTED** with "declaration type mismatch".
  - *tamper-2* substitutes a foreign proof: **REJECTED**.
  - So the replay harness genuinely checks.

### 6.7 Stock `leanchecker` (toolchain binary)

- **Result.** **39/45 rc=0.**
- **5 failures** (rc=1): `K2.Catalogue.Enumeration`, `K2.FourierPFR`, `K2.MainTheorem`, `K2.PartitionSum`, `K2.Catalogue.Hardness`. All 5 fail *before any K2 declaration is checked*, with the identical message `uncaught exception: import PFR.Mathlib.Probability.IdentDistrib failed, environment already contains 'ProbabilityTheory.IdentDistrib.prodMk' from Mathlib.Probability.IdentDistribIndep`.
  - `leanchecker` flattens the full transitive import closure at the `.private` level.
  - That loads PFR's re-declarations of 4 Mathlib names next to the Mathlib originals: `MeasureTheory.Measure.support`, `ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.condIndepFun_iff`, `ProbabilityTheory.IdentDistrib.prodMk`.
  - The real build never puts both copies in one environment. PFR enters only via the non-public `import PFR.Main` (`K2/BinaryPFR.lean:10`), and K2 modules import `K2.BinaryPFR` non-publicly (e.g. `MainTheorem.lean:15`), so downstream modules load only its proof-stripped exported part.
- **1 run killed** (rc=137): `K2.Catalogue`, out of memory on the shared machine.
- **Coverage.** All 6 modules are covered by §6.6, §6.8 and §6.9. See F-7.

### 6.8 Fresh monolithic kernel replay from an empty environment (`ReplayExport.lean`)

- **Clash resolution.** The 4 duplicate names were detected in the over-approximate closure (124,626).
  - Mathlib's declarations keep the canonical names, and the PFR copies are renamed apart as `X._auditdup_<Module>`.
  - Every reference is then resolved by module-system visibility from the referencing constant's module. An ambiguous reference would be a hard error, and none occurred.
  - All 9 distinct (module, name) references in the closure come from PFR modules and resolve to the PFR copy. No constant in the closure references a Mathlib copy, so those 4 Mathlib declarations are not in the replayed set.
- **Closure.** A precise clash-free closure of **124,593 constants**; axioms {`Classical.choice`, `Quot.sound`, `propext`}.
- **Replay.** `FRESH KERNEL REPLAY OK: 124593 constants checked from an empty environment in 1551 s`. All 8 roots are present with kind `thm`.
- **Export.** The same closure was exported to ndjson with lean4export 3.1.0 (Lean githash `470d5ce1400764999581fd26d5d72b00d990b0f4`): 1.57 GB, 28,764,151 lines. The whole job took 45:58 wall time with 22.2 GB peak RSS.

### 6.9 Independent second kernel: `nanoda_bin` 0.4.17 (Rust)

- **Strict configuration** (`nanoda_config.json`):
  - `permitted_axioms = [propext, Classical.choice, Quot.sound]`;
  - `unpermitted_axiom_hard_error = true`;
  - Nat and String extensions on.
- **Result.** **`Checked 125819 declarations with no errors`**, exit 0, 9 m 47 s, 1.7 GB RSS.
- **Census of the export.** 3 axioms, 25,809 defs, 94,914 theorems, 65 opaques, 4 quot, and 1,568 inductive blocks containing 1,568 types, 1,886 constructors and 1,570 recursors. The total is exactly **125,819**. The 1,226 extra over §6.8 are inductive-block members (constructors and recursors) and kernel primitives that the exporter emits in full for every block it writes, whereas §6.8 counts only names reached by reference. Both runs cover the same 8 roots.
- **Independent printing.** nanoda's pretty-printer (`nanoda_pp.txt`) shows the 8 theorem types and the expanded `SumCapacityUncomputable`, `InCapacityRegion` and `SumCapacity`, matching §2. It lists exactly the 3 standard axioms.

---

## 7. Upstream audit (`UpstreamScan.py` → `UpstreamScan.out`)

The scan strips comments and string literals. Closure membership comes from the source-level BFS (12,545 modules, matching the olean walker exactly).

| Tree | Files | In closure | Hits in whole tree | Hits **inside** the closure |
|---|---|---|---|---|
| `K2/` | 46 | 45 | none | none |
| `.lake/packages/PFR` (**the build source**, @ `3dc4c452`) | 76 | 44 | `sorry` 6, `partial` 2, `unsafe` 1 | `partial` 2 (meta code; no `partial`/`unsafe` constant reaches the kernel closure, §6.3) |
| `.lake/packages/MIPRE` (copy of `pinned MIPRE checkout`) | 1,608 | 1,053 | `sorry` 10 | none |
| `.lake/packages/MIPStarRE` | 341 | 322 | `partial` 2, `unsafe` 2 | `partial` 1 (meta) |
| `.lake/packages/AddCombi` | 14 | 0 | `unsafe` 4 | none |
| `.lake/packages/mathlib` | 9,154 | 8,564 | `partial` 281, `unsafe` 184, `axiom` 168, `sorry` 73, `opaque` 24, `native_decide` 21, `admit` 14, `implemented_by` 1. The `axiom`/`native_decide` hits are all in `MathlibTest/**`, which is not in the closure. | `partial` 273, `unsafe` 165, `sorry` 12, `admit` 3, `opaque` 3, `implemented_by` 1; **0 `axiom`, 0 `native_decide`**. The `partial`/`unsafe`/`implemented_by` hits are tactic and metaprogramming code that the kernel closure never reaches: 0 `partial`/`unsafe` constants are reached (§6.3), and `implemented_by` affects compiled code only. The `sorry`/`admit` tokens are listed below. |
| `pinned MIPRE checkout` (sibling checkout) | 1,608 | (built via the copy) | `sorry` 10 | identical to the copy |
| `local PFR checkout` (sibling checkout, HEAD `33488bff`; **not the build source**) | 74 | 0 | `sorry` 6, `partial` 2, `unsafe` 1 | n/a |

**The exact `sorry` sites, none of them imported by `K2.MainTheorem`:**

- PFR (build source): `PFRChallenge/Challenge.lean:69, 84, 99, 115, 126, 140`. In `local PFR checkout` the same file has them at `:73, 88, 103, 119, 130, 144`.
- MIPRE: `MIPRE/Background/Orthonormalization/Orthogonalization/Basic.lean:97, 112, 302, 319`; `MIPRE/TM/Universal/Spec.lean:85, 104`; `Palomar/Challenge.lean:225, 233, 240, 443`.

**The in-closure Mathlib tokens, inspected one by one, are all benign:**

- `#check … (sorry : α)` notation tests add no declaration: `ConditionalExpectation/Basic.lean:125`, `ConditionalLExpectation.lean:97`.
- ITauto's `Proof.sorry` is a *constructor name* (`Tactic/ITauto.lean:175` and pattern matches).
- TFAE hover-info quotations (`Tactic/TFAE.lean:278–285`).
- The `calc?` widget template (`Tactic/Widget/Calc.lean:138–140`).
- `admit` appears inside linter docstrings and options (`Tactic/Linter/DeprecatedSyntaxLinter.lean:80`).

At kernel level, `sorryAx` is not reached (§6.3), and nanoda rejects any non-permitted axiom (§6.9).

**Shadowing and pins.** No upstream package re-declares a constant that appears in the statement closure (§6.4), and no module name is shadowed. The four PFR duplicates of Mathlib names are used only inside the proof of `PFR_conjecture'`, reached through `K2.binaryPFR`. Each one is a lemma or definition about measures or conditional independence; it is kernel-checked and plays no part in the statement.

---

## 8. Findings (all INFO, none affecting soundness or statement fidelity)

| ID | Location | Finding | Recommendation |
|---|---|---|---|
| F-1 | `MainTheorem.lean:564–566`; Defs 2834–2838 | Docstrings say "as the alphabet sizes grow" / "uniformly as alphabet sizes grow". There is no formal growth clause; the statements quantify over *all* W. The family theorems add **no logical content**: Thm 4 ⟺ Thm 2, Thm 5 ⟺ Thm 2 and Thm 6 ⟺ Thm 1, all machine-checked (`AuditFamilyEquiv.lean:71, 78, 85`). | Present Thms 4–6 as reformulations, not as independent results. |
| F-2 | Defs 3149–3152 vs 3153–3160 | The docstring of `NoComputableMaxAlphabetAlgorithmFamily` speaks of "all channels with alphabet sizes ≤ M". The formal statement runs `gen` at exactly M = max(a,b,c). The formal version is the *stronger* impossibility, because the family it rules out has a weaker requirement, and it is ⟺ Thm 2. | Align the docstring. |
| F-3 | Defs 2829–2872 | **Scope.** All eight results are uniform over all finite alphabets. They do **not** claim uncomputability for any fixed (a,b,c). For example, for fixed sizes and ε > (log₂b + log₂c)/2, a constant rational output near the midpoint trivially works, because 0 ≤ C_Σ ≤ log₂b + log₂c (Defs 1795). Thms 4–6 only deny a *computable* map from sizes to algorithms; they do not deny that per-size algorithms exist. This is the intended claim and it is stated correctly, but readers must not over-read it. | State this explicitly in the paper and README. |
| F-4 | Defs 462–481, 492–493 | Inputs are rational marginals with a product joint law. This is WLOG for the capacity region (Defs 1946 + EGK Lemma 5.1) and standard for computability. | None. |
| F-5 | `K2/` tree | The claim "46 files, 29,492 lines" is inaccurate. The tree has 46 files and 31,218 lines, including the unimported `K2/DefsAudit.lean` (2,993 lines, still being edited at 18:20:36Z). The closure has 45 files and 28,225 lines. | Report closure counts. |
| F-6 | §7 | Upstream trees are not sorry-free: PFR has 6 and MIPRE has 10, all outside the closure. | Qualify the "0 sorry" claim as "0 sorry in the import closure". |
| F-7 | §6.7 | Stock `leanchecker` fails on 5 modules because PFR re-declares `MeasureTheory.Measure.support`, `ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.condIndepFun_iff` and `ProbabilityTheory.IdentDistrib.prodMk`, which Mathlib already provides. | Have PFR drop or rename these duplicates, or wrap them in `private`, so that the stock checker passes. |
| F-8 | module system | Downstream `#print axioms` reads axiom metadata, because exported theorem parts are proof-stripped. I corroborated it independently via the private-part walker, two kernel replays and nanoda. | Ship a `leanchecker`/nanoda transcript with releases. |
| F-9 | `lakefile.toml` | No `leanOptions`, so `autoImplicit` is on by default. All statement types are closed, so it has no effect here. | Add `leanOptions = { autoImplicit = false }`. |
| F-10 | `local PFR checkout`, `pinned MIPRE checkout` | `local PFR checkout` (HEAD `33488bff`) is **not** the build source; the build uses `.lake/packages/PFR` @ `3dc4c452`, where line numbers differ. MIPRE is a `copy = true` path dependency, currently byte-identical, but it can drift until the next `lake update`. | Audit `.lake/packages/*`, not sibling checkouts. |
| F-11 | toolchain `bin/` | The toolchain directory also ships `con-ron` and `con-leche` binaries of unknown provenance. They were **not** used or trusted here; I relied only on `lean`, `leanchecker`, `nanoda_bin` and my own replays. | Document their provenance or remove them. |
| F-12 | project root | The project is not a git repository, and the scratch file `K2/DefsAudit.lean` sits inside the `K2.+` default-target glob. | Put the project under version control, tag the audited state (closure digest `d7e2493e…`), and move scratch files out of the library glob. |

---

## 9. Reproduction

Start at the repository root with the pinned Lean toolchain and `nanoda_bin` on `PATH`. Set `ARTIFACTS` to the absolute path of the extracted audit archive, which is not part of this checkout.

```bash
cd multi-user-channels/broadcast-channel/lean4/
X="${ARTIFACTS:?Set ARTIFACTS to the audit artifact directory}"
lake build K2.MainTheorem --no-build                       # freshness: "All targets up-to-date"
nice -n 5 lake env lean "$X/AuditAxioms.lean"              # §6.2  #check / #print axioms (module mode) + rfl pins
nice -n 5 lake env lean "$X/AuditToy.lean"                 # §5    toy channels, non-vacuity, encoding sanity
nice -n 5 lake env lean "$X/AuditFamilyEquiv.lean"         # §4    Thm 4/5/6 ⟺ Thm 2/2/1
nice -n 5 lake env lean "$X/AuditMathlibDefs.lean"         # §3.11 Mathlib primitives printed from oleans
nice -n 5 lake env lean --run "$X/AxiomWalk.lean"          # §6.3  raw-olean axiom walk
nice -n 5 lake env lean --run "$X/AxiomWalk3.lean"         # §6.4  statement-closure scan
nice -n 5 lake env lean --run "$X/AuditParts.lean"         # §6.5  exported/server/private consistency
nice -n 5 lake env lean --run "$X/ModReplay.lean" $(cat "$X/k2mods.txt" "$X/k2mods4.txt")   # §6.6 per-module replay (41+4 modules)
nice -n 5 lake env lean --run "$X/ModReplayTamper.lean"    # §6.6  tamper controls
bash "$X/run_leanchecker.sh"                               # §6.7  stock leanchecker (edit A= path inside first)
nice -n 5 lake env lean --run "$X/ReplayExport.lean" "$X/k2_main.ndjson"   # §6.8 (~46 min, ~22 GB RSS, 1.6 GB file)
nanoda_bin "$X/nanoda_config.json"                         # §6.9  (set export_file_path; pp_output_path must pre-exist)
python3 "$X/ImportClosureBFS.py" && python3 "$X/UpstreamScan.py"         # §7
```

In the audit environment, `nanoda_bin` and `leanchecker` were both in the selected toolchain's `bin/` directory (`$(lean --print-prefix)/bin`).

The `--run` programs (`AxiomWalk*`, `AuditParts`, `ModReplay*`, `ReplayExport`) declare `unsafe def main` only to read `.olean` files (`readModuleData`) and drive `Kernel.Environment.replay`. This `unsafe` belongs to the auditor's tooling, not to the audited project, and every verdict-relevant result is a kernel check or a raw-data count.

`ImportClosureBFS.py` writes `<scratch>/closure_files.txt`, which `UpstreamScan.py` reads; the archived copy is `import_closure_files.txt`.

The 1.57 GB ndjson export was deleted after `nanoda` finished; rerun `ReplayExport.lean` to regenerate it. Every raw log quoted in this report (`*.out`, `nanoda_pp.txt`, `UpstreamScan.out`, `import_closure_files.txt`) is in `{ARTIFACTS}`.

---

**Final verdict: PALOMAR-CERTIFIED.**

- No STATEMENT-BUG and no REFUTED item for the eight theorems at `K2/MainTheorem.lean:551–592`.
- The definitions they rest on (`K2/Defs.lean` 469–481, 1290–1361, 1624–1640, 2817–2872, 3092–3160) are non-vacuous and match the El Gamal–Kim / Cover–Thomas capacity region and sum capacity of the two-receiver DM-BC.
- They use Mathlib's standard notion of computability with a canonical input encoding.
- Two independent kernels check them with only the three standard Lean axioms.
- The only refuted items are the build announcement's bookkeeping claims: line counts, upstream-wide "0 sorry", and stock-`leanchecker` cleanliness (§0, F-5 to F-7).
