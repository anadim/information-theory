module

public import IC.Defs
public import IC.Probe
public import IC.Registry

/-!
# Section 4: Deterministic 2-User Interference Channel, YES Code, and Information Budget

This module constructs the deterministic 2-user interference channel `detIC2OfFA T` from a
K2 subgroup-test instance `T : SubgroupTestValue.SubgroupTestData`, proves `Primrec detIC2OfFA`,
constructs the YES zero-error Cartesian product code of rates `(B1OfFA T, B2OfFA T)` summing to
`benchB T`, establishes the information budget eq. (5) for arbitrary independent input laws,
and connects finite-blocklength codes to mutual information via Fano's inequality.
-/

@[expose] public section

open scoped BigOperators
open Finset K2.BoolAndTransfer IC.Probe IC.Registry
open SubgroupTestValue (SubgroupTestData FiniteAction)

namespace IC

set_option synthInstance.maxSize 4096

/-! ## Part A: Base-`d` Vector Encoding & Product Encodings (`Primrec`) -/

section Encodings

/-- Base-`d` digit `i` of `x`. -/
def digitNat (d x i : ℕ) : ℕ := (x / d ^ i) % d

/-- Pack `k` digits `f 0, ..., f (k - 1)` in base `d`. -/
def vecPack (d k : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc + f i * d ^ i) k

lemma vecPack_zero (d : ℕ) (f : ℕ → ℕ) : vecPack d 0 f = 0 := rfl

lemma vecPack_succ (d k : ℕ) (f : ℕ → ℕ) :
    vecPack d (k + 1) f = vecPack d k f + f k * d ^ k := rfl

lemma vecPack_congr {d k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, f i = g i) :
    vecPack d k f = vecPack d k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vecPack_succ, vecPack_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

lemma vecPack_lt {d k : ℕ} {f : ℕ → ℕ} (_hd : 0 < d) (hf : ∀ i < k, f i < d) :
    vecPack d k f < d ^ k := by
  induction k with
  | zero => simp [vecPack_zero]
  | succ k ih =>
    rw [vecPack_succ, pow_succ]
    have hlo : vecPack d k f < d ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hhi : f k + 1 ≤ d := hf k (Nat.lt_succ_self k)
    have hmul : (f k + 1) * d ^ k ≤ d * d ^ k := Nat.mul_le_mul_right _ hhi
    rw [add_mul, one_mul, mul_comm d (d ^ k)] at hmul
    omega

/-- Natural-number value of a `Fin k → Fin d` vector in base `d`. -/
def vecToNat {d k : ℕ} (v : Fin k → Fin d) : ℕ :=
  vecPack d k (fun i => if h : i < k then (v ⟨i, h⟩).val else 0)

theorem vecToNat_lt {d k : ℕ} (hd : 0 < d) (v : Fin k → Fin d) : vecToNat v < d ^ k :=
  vecPack_lt hd fun i hi => by simp only [dite_eq_left hi]; exact (v ⟨i, hi⟩).isLt

theorem vecToNat_snoc {d k : ℕ} (v : Fin (k + 1) → Fin d) :
    vecToNat v = vecToNat (fun i : Fin k => v i.castSucc) + (v (Fin.last k)).val * d ^ k := by
  unfold vecToNat
  rw [vecPack_succ]
  congr 1
  · refine vecPack_congr fun i hi => ?_
    simp [Nat.lt_succ_of_lt hi, hi, Fin.castSucc]
  · simp [Fin.last]

/-- Decode a natural number `x` to a `Fin k → Fin d` vector in base `d`. -/
def natToVec {d : ℕ} (hd : 0 < d) (k x : ℕ) : Fin k → Fin d :=
  fun i => ⟨digitNat d x i.val, Nat.mod_lt _ hd⟩

theorem vecToNat_natToVec {d : ℕ} (hd : 0 < d) {k x : ℕ} (hx : x < d ^ k) :
    vecToNat (natToVec hd k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ k ih =>
    rw [vecToNat_snoc]
    have hdk_pos : 0 < d ^ k := Nat.pow_pos hd
    have hmod_lt : x % d ^ k < d ^ k := Nat.mod_lt x hdk_pos
    have hdiv_lt : x / d ^ k < d := by
      rw [pow_succ] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hlow : (fun i : Fin k => natToVec hd (k + 1) x i.castSucc) = natToVec hd k (x % d ^ k) := by
      funext i
      apply Fin.ext
      simp only [natToVec, digitNat, Fin.val_castSucc]
      have hdecomp : x = (x / d ^ k) * d ^ k + x % d ^ k := (Nat.div_add_mod' x (d ^ k)).symm
      have hdk : d ^ k = d ^ i.val * (d * d ^ (k - (i.val + 1))) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hq : x / d ^ i.val = (x / d ^ k) * (d * d ^ (k - (i.val + 1))) + (x % d ^ k) / d ^ i.val := by
        have hstep : x = d ^ i.val * ((x / d ^ k) * (d * d ^ (k - (i.val + 1)))) + x % d ^ k := by
          conv_lhs => rw [hdecomp]
          rw [hdk]; ring
        conv_lhs => rw [hstep]
        rw [Nat.mul_add_div (Nat.pow_pos hd)]
      rw [hq]
      have hdivd : (x / d ^ k) * (d * d ^ (k - (i.val + 1))) % d = 0 := by
        rw [show (x / d ^ k) * (d * d ^ (k - (i.val + 1))) =
            d * ((x / d ^ k) * d ^ (k - (i.val + 1))) by ring]
        exact Nat.mul_mod_right d _
      rw [Nat.add_mod, hdivd, zero_add, Nat.mod_mod]
    rw [hlow, ih hmod_lt]
    simp only [natToVec, digitNat, Fin.val_last, Nat.mod_eq_of_lt hdiv_lt]
    have hdm := Nat.div_add_mod' x (d ^ k)
    omega

theorem natToVec_vecToNat {d : ℕ} (hd : 0 < d) {k : ℕ} (v : Fin k → Fin d) :
    natToVec hd k (vecToNat v) = v := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    rw [vecToNat_snoc]
    set lo := vecToNat (fun j : Fin k => v j.castSucc)
    have hlo : lo < d ^ k := vecToNat_lt hd _
    refine Fin.lastCases ?_ ?_ i
    · apply Fin.ext
      simp only [natToVec, digitNat, Fin.val_last]
      have hdiv : (lo + (v (Fin.last k)).val * d ^ k) / d ^ k = (v (Fin.last k)).val := by
        rw [add_comm, mul_comm _ (d ^ k), Nat.mul_add_div (Nat.pow_pos hd),
          Nat.div_eq_of_lt hlo, add_zero]
      rw [hdiv, Nat.mod_eq_of_lt (v (Fin.last k)).isLt]
    · intro j
      have hj := congrArg Fin.val (congrFun (ih (fun j' : Fin k => v j'.castSucc)) j)
      apply Fin.ext
      simp only [natToVec, digitNat, Fin.val_castSucc] at hj ⊢
      have hdk : d ^ k = d ^ j.val * (d * d ^ (k - (j.val + 1))) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hdiv : (lo + (v (Fin.last k)).val * d ^ k) / d ^ j.val =
          lo / d ^ j.val + (v (Fin.last k)).val * (d * d ^ (k - (j.val + 1))) := by
        have hstep : lo + (v (Fin.last k)).val * d ^ k =
            d ^ j.val * ((v (Fin.last k)).val * (d * d ^ (k - (j.val + 1)))) + lo := by
          rw [hdk]; ring
        rw [hstep, Nat.mul_add_div (Nat.pow_pos hd), add_comm]
      have hmuld : (v (Fin.last k)).val * (d * d ^ (k - (j.val + 1))) % d = 0 := by
        rw [show (v (Fin.last k)).val * (d * d ^ (k - (j.val + 1))) =
            d * ((v (Fin.last k)).val * d ^ (k - (j.val + 1))) by ring]
        exact Nat.mul_mod_right d _
      rw [hdiv, Nat.add_mod, hmuld, add_zero, Nat.mod_mod, hj]

/-- Computable base-`d` equivalence `(Fin k → Fin d) ≃ Fin (d ^ k)`. -/
def vecEquivFin (d k : ℕ) (hd : 0 < d) : (Fin k → Fin d) ≃ Fin (d ^ k) where
  toFun v := ⟨vecToNat v, vecToNat_lt hd v⟩
  invFun x := natToVec hd k x.val
  left_inv v := natToVec_vecToNat hd v
  right_inv x := Fin.ext (vecToNat_natToVec hd x.isLt)

/-- Computable equivalence `(Fin k → Fin len → Bool) ≃ Fin ((2 ^ len) ^ k)`. -/
def bitsVecEquivFin (k len : ℕ) : (Fin k → Fin len → Bool) ≃ Fin ((2 ^ len) ^ k) :=
  (Equiv.piCongrRight fun _ => bitsEquivFin len).trans
    (vecEquivFin (2 ^ len) k (Nat.two_pow_pos len))

lemma bitsVecEquivFin_apply_val {k len : ℕ} (v : Fin k → Fin len → Bool) :
    (bitsVecEquivFin k len v).val =
      vecPack (2 ^ len) k (fun j => if h : j < k then bitsToNat (v ⟨j, h⟩) else 0) := rfl

lemma bitsVecEquivFin_symm_apply {k len : ℕ} (x : Fin ((2 ^ len) ^ k)) (j : Fin k) :
    (bitsVecEquivFin k len).symm x j = natToBits len (digitNat (2 ^ len) x.val j.val) := rfl

lemma primrec_digitNat {α : Type*} [Primcodable α] {d x i : α → ℕ}
    (hd : Primrec d) (hx : Primrec x) (hi : Primrec i) :
    Primrec fun a => digitNat (d a) (x a) (i a) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp hx (primrec_nat_pow.comp hd hi))
    hd

lemma primrec_vecPack {α : Type*} [Primcodable α] {d k : α → ℕ} {f : α → ℕ → ℕ}
    (hd : Primrec d) (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => vecPack (d a) (k a) (f a) := by
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 * d a ^ p.1) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (primrec_nat_pow.comp (hd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))).to₂
  exact Primrec.nat_rec' hk (Primrec.const 0) hstep

/-- Right-nested 3-product equivalence with explicit `div`/`mod` decoding. -/
def prod3Equiv (n1 n2 n3 : ℕ) : Fin n1 × Fin n2 × Fin n3 ≃ Fin (n1 * (n2 * n3)) :=
  ((Equiv.refl (Fin n1)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Right-nested 4-product equivalence. -/
def prod4Equiv (n1 n2 n3 n4 : ℕ) :
    Fin n1 × Fin n2 × Fin n3 × Fin n4 ≃ Fin (n1 * (n2 * (n3 * n4))) :=
  ((Equiv.refl (Fin n1)).prodCongr (prod3Equiv n2 n3 n4)).trans finProdFinEquiv

/-- Right-nested 5-product equivalence. -/
def prod5Equiv (n1 n2 n3 n4 n5 : ℕ) :
    Fin n1 × Fin n2 × Fin n3 × Fin n4 × Fin n5 ≃ Fin (n1 * (n2 * (n3 * (n4 * n5)))) :=
  ((Equiv.refl (Fin n1)).prodCongr (prod4Equiv n2 n3 n4 n5)).trans finProdFinEquiv

lemma finProdFinEquiv_val {m n : ℕ} (x : Fin m) (y : Fin n) :
    (finProdFinEquiv (x, y)).val = x.val * n + y.val := by
  change y.val + n * x.val = x.val * n + y.val
  ring

lemma finProdFinEquiv_symm_fst_val {m n : ℕ} (z : Fin (m * n)) :
    (finProdFinEquiv.symm z).1.val = z.val / n := rfl

lemma finProdFinEquiv_symm_snd_val {m n : ℕ} (z : Fin (m * n)) :
    (finProdFinEquiv.symm z).2.val = z.val % n := rfl

end Encodings

noncomputable section

/-! ## Part B: Effective Reduction Parameters (`SubgroupTestData → ℕ`) -/

section Parameters

/-- Guarded generator count `max 1 T.nGen`, equal to `T.nGen` whenever `0 < T.nGen`. -/
def gPos (T : SubgroupTestData) : ℕ := max 1 T.nGen

/-- Challenge width `b = 16 * s(T)`. -/
def bParam (T : SubgroupTestData) : ℕ := IC.Registry.challengeWidth T

/-- Label alphabet size `L = cardLabel T b ≥ 2`. -/
def LParam (T : SubgroupTestData) : ℕ := IC.Registry.cardLabel T (bParam T)

/-- Overlap parameter `w = 4 * L ≥ 8`. -/
def wParam (T : SubgroupTestData) : ℕ := 4 * LParam T

/-- Exact integer reciprocal of `α = (1/2) / (32 * g * s) = 1 / (64 * g * s)`. -/
def alphaInv (T : SubgroupTestData) : ℕ := 64 * gPos T * IC.Registry.s T

/-- Exact integer reciprocal of `τ = α / (64 * w)`. -/
def tauInv (T : SubgroupTestData) : ℕ := 64 * wParam T * alphaInv T

/-- Exact integer reciprocal of `ρ = 2^(-68) * τ^2`. -/
def rhoInv (T : SubgroupTestData) : ℕ := 2 ^ 68 * (tauInv T) ^ 2

/-- Private-chunk width `m = (w + 2) / ρ`. -/
def mParam (T : SubgroupTestData) : ℕ := (wParam T + 2) * rhoInv T

/-- Probe repetition count `J = (2 * L + 3) / α` (bounds `(2 * log₂ L + 3) / α`). -/
def JParam (T : SubgroupTestData) : ℕ := (2 * LParam T + 3) * alphaInv T

/-- Positive/negative table bit-length `F = J * (4 * m + 2 * w)`. -/
def FParam (T : SubgroupTestData) : ℕ := tableBits (LParam T) (mParam T) (JParam T)

/-- Probe output bit-length `h = J * (m + w)`. -/
def hParam (T : SubgroupTestData) : ℕ := probeBits (LParam T) (mParam T) (JParam T)

/-- Sender 1 benchmark rate `B₁ = b + g * (F + 2)`. -/
def B1OfFA (T : SubgroupTestData) : ℕ := bParam T + T.nGen * (FParam T + 2)

/-- Sender 2 benchmark rate `B₂ = g * (h + 2)`. -/
def B2OfFA (T : SubgroupTestData) : ℕ := T.nGen * (hParam T + 2)

/-- Total benchmark sum rate `B = b + g * (F + h + 4) = B₁ + B₂`. -/
def benchB (T : SubgroupTestData) : ℕ := bParam T + T.nGen * (FParam T + hParam T + 4)

/-- Effective NO gap numerator `1`. -/
def epsNum (_ : SubgroupTestData) : ℕ := 1

/-- Effective NO gap denominator `(4 * (m + w) * α⁻¹)^2`. -/
def epsDen (T : SubgroupTestData) : ℕ := (4 * (mParam T + wParam T) * alphaInv T) ^ 2

/-- Effective NO gap as a real number `ε = (α / (4 * (m + w)))^2`. -/
noncomputable def epsReal (T : SubgroupTestData) : ℝ := (epsNum T : ℝ) / (epsDen T : ℝ)

lemma benchB_eq_add (T : SubgroupTestData) : benchB T = B1OfFA T + B2OfFA T := by
  unfold benchB B1OfFA B2OfFA; ring

lemma gPos_pos (T : SubgroupTestData) : 0 < gPos T := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

lemma gPos_eq {T : SubgroupTestData} (hg : 0 < T.nGen) : gPos T = T.nGen :=
  max_eq_right hg

lemma bParam_pos (T : SubgroupTestData) : 0 < bParam T := IC.Registry.challengeWidth_pos T

lemma LParam_ge_two (T : SubgroupTestData) : 2 ≤ LParam T := IC.Registry.cardLabel_ge_two T _

lemma LParam_pos (T : SubgroupTestData) : 0 < LParam T := by have := LParam_ge_two T; omega

lemma wParam_ge_eight (T : SubgroupTestData) : 8 ≤ wParam T := by
  unfold wParam; have := LParam_ge_two T; omega

lemma wParam_pos (T : SubgroupTestData) : 0 < wParam T := by have := wParam_ge_eight T; omega

lemma alphaInv_ge_64 (T : SubgroupTestData) : 64 ≤ alphaInv T := by
  unfold alphaInv
  have h1 : 1 ≤ gPos T := gPos_pos T
  have h2 : 1 ≤ IC.Registry.s T := IC.Registry.s_pos T
  have h3 : 1 ≤ gPos T * IC.Registry.s T := Nat.mul_le_mul h1 h2
  nlinarith

lemma alphaInv_pos (T : SubgroupTestData) : 0 < alphaInv T := by have := alphaInv_ge_64 T; omega

lemma tauInv_pos (T : SubgroupTestData) : 0 < tauInv T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (wParam_pos T)) (alphaInv_pos T)

lemma rhoInv_pos (T : SubgroupTestData) : 0 < rhoInv T :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (tauInv_pos T))

lemma wParam_le_mParam (T : SubgroupTestData) : wParam T ≤ mParam T := by
  unfold mParam
  have h1 : 1 ≤ rhoInv T := rhoInv_pos T
  nlinarith

lemma mParam_pos (T : SubgroupTestData) : 0 < mParam T :=
  lt_of_lt_of_le (wParam_pos T) (wParam_le_mParam T)

lemma JParam_pos (T : SubgroupTestData) : 0 < JParam T :=
  Nat.mul_pos (Nat.add_pos_right _ (by decide)) (alphaInv_pos T)

lemma epsNum_pos (T : SubgroupTestData) : 0 < epsNum T := Nat.one_pos

lemma epsDen_pos (T : SubgroupTestData) : 0 < epsDen T :=
  Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (mParam_pos T) _))
    (alphaInv_pos T))

lemma epsReal_pos (T : SubgroupTestData) : 0 < epsReal T :=
  div_pos (Nat.cast_pos.mpr (epsNum_pos T)) (Nat.cast_pos.mpr (epsDen_pos T))

lemma alpha_eq_inv {T : SubgroupTestData} (hg : 0 < T.nGen) :
    IC.Registry.alpha T (1 / 2) = (alphaInv T : ℝ)⁻¹ := by
  unfold IC.Registry.alpha alphaInv
  rw [gPos_eq hg]
  push_cast
  have hg' : (T.nGen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hs' : (IC.Registry.s T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (IC.Registry.s_pos T).ne'
  field_simp
  ring

lemma alpha_pos {T : SubgroupTestData} (hg : 0 < T.nGen) : 0 < IC.Registry.alpha T (1 / 2) := by
  rw [alpha_eq_inv hg]; exact inv_pos.mpr (Nat.cast_pos.mpr (alphaInv_pos T))

lemma alpha_le_one {T : SubgroupTestData} (hg : 0 < T.nGen) : IC.Registry.alpha T (1 / 2) ≤ 1 := by
  rw [alpha_eq_inv hg]
  have h : (1 : ℝ) ≤ (alphaInv T : ℝ) := by exact_mod_cast (show 1 ≤ alphaInv T by have := alphaInv_ge_64 T; omega)
  exact inv_le_one_of_one_le₀ h

lemma sqrt_epsReal (T : SubgroupTestData) :
    Real.sqrt (epsReal T) = ((4 * (mParam T + wParam T) * alphaInv T : ℕ) : ℝ)⁻¹ := by
  unfold epsReal epsNum epsDen
  rw [Nat.cast_one, one_div, Real.sqrt_inv, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

lemma epsReal_lt_one (T : SubgroupTestData) : epsReal T < 1 := by
  unfold epsReal epsNum
  rw [Nat.cast_one, div_lt_one (Nat.cast_pos.mpr (epsDen_pos T))]
  unfold epsDen
  have h1 : 2 ≤ 4 * (mParam T + wParam T) * alphaInv T := by
    have := mParam_pos T; have := alphaInv_ge_64 T; nlinarith
  have h2 : 1 < (4 * (mParam T + wParam T) * alphaInv T) ^ 2 := by nlinarith
  exact_mod_cast h2

lemma eps_registry_bound {T : SubgroupTestData} (_hg : 0 < T.nGen) :
    2 * (IC.Registry.s T : ℝ) * Real.sqrt (epsReal T) ≤ (1 / 2 : ℝ) / 8 := by
  rw [sqrt_epsReal]
  have hpos : (0 : ℝ) < ((4 * (mParam T + wParam T) * alphaInv T : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (mParam_pos T) _))
      (alphaInv_pos T))
  rw [mul_inv_le_iff₀ hpos]
  have hnat : 32 * IC.Registry.s T ≤ 4 * (mParam T + wParam T) * alphaInv T := by
    have h1 : 1 ≤ 4 * (mParam T + wParam T) := by have := mParam_pos T; omega
    have h2 : 32 * IC.Registry.s T ≤ alphaInv T := by
      unfold alphaInv
      have h64 : 32 ≤ 64 * gPos T := by have := gPos_pos T; omega
      exact Nat.mul_le_mul_right _ h64
    calc 32 * IC.Registry.s T = 1 * (32 * IC.Registry.s T) := (one_mul _).symm
      _ ≤ 4 * (mParam T + wParam T) * alphaInv T := Nat.mul_le_mul h1 h2
  have hreal : (32 : ℝ) * (IC.Registry.s T : ℝ) ≤ ((4 * (mParam T + wParam T) * alphaInv T : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

lemma two_mw_sqrt_eps {T : SubgroupTestData} (hg : 0 < T.nGen) :
    2 * ((mParam T : ℝ) + (wParam T : ℝ)) * Real.sqrt (epsReal T) = IC.Registry.alpha T (1 / 2) / 2 := by
  rw [sqrt_epsReal, alpha_eq_inv hg]
  push_cast
  have hmw : ((mParam T : ℝ) + (wParam T : ℝ)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (mParam_pos T)) (Nat.cast_nonneg _)).ne'
  have ha : (alphaInv T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphaInv_pos T).ne'
  field_simp
  ring

lemma logb_L_bound {T : SubgroupTestData} (hg : 0 < T.nGen) :
    (3 + 2 * Real.logb 2 (LParam T : ℝ)) / (JParam T : ℝ) ≤ IC.Registry.alpha T (1 / 2) := by
  have hlog : Real.logb 2 (LParam T : ℝ) ≤ (LParam T : ℝ) := by
    have hLpos : (0 : ℝ) < (LParam T : ℝ) := Nat.cast_pos.mpr (LParam_pos T)
    have hlt : (LParam T : ℝ) ≤ (2 : ℝ) ^ (LParam T) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := LParam T)).le
    calc Real.logb 2 (LParam T : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (LParam T)) :=
          Real.logb_le_logb_of_le (by norm_num) hLpos hlt
      _ = (LParam T : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [alpha_eq_inv hg, div_le_iff₀ (Nat.cast_pos.mpr (JParam_pos T))]
  unfold JParam
  push_cast
  have ha : (alphaInv T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphaInv_pos T).ne'
  rw [inv_mul_eq_div, mul_div_cancel_right₀ _ ha]
  linarith

lemma rho_bound {T : SubgroupTestData} (hg : 0 < T.nGen) :
    ((wParam T : ℝ) + 2 * IC.Registry.alpha T (1 / 2)) / (mParam T : ℝ) ≤ (rhoInv T : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (mParam T : ℝ) := Nat.cast_pos.mpr (mParam_pos T)
  have hrho_pos : (0 : ℝ) < (rhoInv T : ℝ) := Nat.cast_pos.mpr (rhoInv_pos T)
  rw [div_le_iff₀ hm_pos]
  have h1 : (wParam T : ℝ) + 2 * IC.Registry.alpha T (1 / 2) ≤ (wParam T : ℝ) + 2 := by
    linarith [alpha_le_one hg]
  have h2 : (rhoInv T : ℝ)⁻¹ * (mParam T : ℝ) = (wParam T : ℝ) + 2 := by
    unfold mParam; push_cast; field_simp
  linarith

lemma two_alpha_div_m_le_tau {T : SubgroupTestData} (hg : 0 < T.nGen) :
    2 * IC.Registry.alpha T (1 / 2) / (mParam T : ℝ) ≤ (tauInv T : ℝ)⁻¹ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (mParam_pos T))]
  have h1 : 2 * IC.Registry.alpha T (1 / 2) ≤ 2 := by linarith [alpha_le_one hg]
  have h2 : 2 * tauInv T ≤ mParam T := by
    have hsq : tauInv T ≤ (tauInv T) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hrho : 2 * tauInv T ≤ rhoInv T := by
      unfold rhoInv
      have h268 : 2 ≤ 2 ^ 68 := Nat.le_self_pow (by decide : 68 ≠ 0) 2
      exact Nat.mul_le_mul h268 hsq
    have hm : rhoInv T ≤ mParam T := by
      unfold mParam
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact hrho.trans hm
  have h2r : (2 : ℝ) * (tauInv T : ℝ) ≤ (mParam T : ℝ) := by exact_mod_cast h2
  have h3 : (2 : ℝ) ≤ (tauInv T : ℝ)⁻¹ * (mParam T : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (tauInv_pos T))]
    exact h2r
  linarith

lemma four_color_sqrt_rho_le_tau (T : SubgroupTestData) :
    (2 : ℝ) ^ 32 * Real.sqrt ((rhoInv T : ℝ)⁻¹) ≤ (tauInv T : ℝ)⁻¹ := by
  unfold rhoInv
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_inv,
    Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 68),
    Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 68) = (2 : ℝ) ^ 34 := by
    rw [show (2 : ℝ) ^ 68 = ((2 : ℝ) ^ 34) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 34)]
  rw [hsqrt, mul_inv, ← mul_assoc]
  have hle : (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 34)⁻¹ ≤ 1 := by norm_num
  exact (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Nat.cast_nonneg _))).trans (by ring_nf; exact le_rfl)

lemma final_gap_bound {T : SubgroupTestData} (hg : 0 < T.nGen) :
    2 * IC.Registry.alpha T (1 / 2) + 12 * (1 + (wParam T : ℝ)) * (tauInv T : ℝ)⁻¹ <
      16 * IC.Registry.alpha T (1 / 2) := by
  have ha_pos := alpha_pos hg
  have hw_ge : (1 : ℝ) ≤ (wParam T : ℝ) := by exact_mod_cast (show 1 ≤ wParam T by have := wParam_pos T; omega)
  have htau : (wParam T : ℝ) * (tauInv T : ℝ)⁻¹ = IC.Registry.alpha T (1 / 2) / 64 := by
    rw [alpha_eq_inv hg]; unfold tauInv; push_cast
    have hw0 : (wParam T : ℝ) ≠ 0 := by linarith
    have ha0 : (alphaInv T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphaInv_pos T).ne'
    field_simp
  have h1 : 12 * (1 + (wParam T : ℝ)) * (tauInv T : ℝ)⁻¹ ≤ 24 * ((wParam T : ℝ) * (tauInv T : ℝ)⁻¹) := by
    have hnn : 0 ≤ (tauInv T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    nlinarith
  rw [htau] at h1
  linarith

/-! ### Primitive recursiveness of all parameters -/

lemma primrec_nGen : Primrec SubgroupTestData.nGen :=
  K2.Catalogue.primrec_gen

lemma primrec_gPos : Primrec gPos :=
  Primrec.nat_max.comp (Primrec.const 1) primrec_nGen

lemma primrec_bParam : Primrec bParam := IC.Registry.primrec_challengeWidth

lemma primrec_LParam : Primrec LParam :=
  IC.Registry.primrec_cardLabel.comp Primrec.id primrec_bParam

lemma primrec_wParam : Primrec wParam :=
  Primrec.nat_mul.comp (Primrec.const 4) primrec_LParam

lemma primrec_alphaInv : Primrec alphaInv :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 64) primrec_gPos) IC.Registry.primrec_s

lemma primrec_tauInv : Primrec tauInv :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 64) primrec_wParam) primrec_alphaInv

lemma primrec_rhoInv : Primrec rhoInv :=
  Primrec.nat_mul.comp (Primrec.const (2 ^ 68)) (Primrec.nat_mul.comp primrec_tauInv primrec_tauInv)
    |>.of_eq fun T => by unfold rhoInv; ring

lemma primrec_mParam : Primrec mParam :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp primrec_wParam (Primrec.const 2)) primrec_rhoInv

lemma primrec_JParam : Primrec JParam :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_LParam) (Primrec.const 3))
    primrec_alphaInv

lemma primrec_FParam : Primrec FParam :=
  Primrec.nat_mul.comp primrec_JParam
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) primrec_mParam)
      (Primrec.nat_mul.comp (Primrec.const 8) primrec_LParam))
    |>.of_eq fun T => by unfold FParam tableBits slotCount; ring

lemma primrec_hParam : Primrec hParam :=
  Primrec.nat_mul.comp primrec_JParam
    (Primrec.nat_add.comp primrec_mParam (Primrec.nat_mul.comp (Primrec.const 4) primrec_LParam))

lemma primrec_B1OfFA : Primrec B1OfFA :=
  Primrec.nat_add.comp primrec_bParam
    (Primrec.nat_mul.comp primrec_nGen (Primrec.nat_add.comp primrec_FParam (Primrec.const 2)))

lemma primrec_B2OfFA : Primrec B2OfFA :=
  Primrec.nat_mul.comp primrec_nGen (Primrec.nat_add.comp primrec_hParam (Primrec.const 2))

lemma primrec_benchB : Primrec benchB :=
  Primrec.nat_add.comp primrec_bParam
    (Primrec.nat_mul.comp primrec_nGen
      (Primrec.nat_add.comp (Primrec.nat_add.comp primrec_FParam primrec_hParam) (Primrec.const 4)))

lemma primrec_epsNum : Primrec epsNum := Primrec.const 1

lemma primrec_epsDen : Primrec epsDen := by
  have hbase : Primrec fun T => 4 * (mParam T + wParam T) * alphaInv T :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp primrec_mParam primrec_wParam))
      primrec_alphaInv
  exact (Primrec.nat_mul.comp hbase hbase).of_eq fun T => by unfold epsDen; ring

theorem computable_B1OfFA : Computable B1OfFA := primrec_B1OfFA.to_comp
theorem computable_B2OfFA : Computable B2OfFA := primrec_B2OfFA.to_comp
theorem computable_benchB : Computable benchB := primrec_benchB.to_comp
theorem computable_epsNum : Computable epsNum := primrec_epsNum.to_comp
theorem computable_epsDen : Computable epsDen := primrec_epsDen.to_comp

end Parameters

/-! ## Part C: Channel `detIC2OfFA` and `Primrec detIC2OfFA` -/

section ChannelDef

/-- Structured Sender 1 input per channel use: `(z, r, X, X', T)`. -/
abbrev In1 (T : SubgroupTestData) :=
  Challenge (bParam T) ×
  IC.Registry.R T (bParam T) ×
  (Fin T.nGen → Fin (FParam T) → Bool) ×
  (Fin T.nGen → Fin (FParam T) → Bool) ×
  (Fin T.nGen → Fin 4)

/-- Structured Sender 2 input per channel use: `(S, R, U)`. -/
abbrev In2 (T : SubgroupTestData) :=
  (Fin T.nGen → Fin 4) ×
  (Fin T.nGen → Fin 4) ×
  (Fin T.nGen → Fin (hParam T) → Bool)

/-- Structured Receiver 1 output per channel use: `(z, X, S, T ⊕ R)`. -/
abbrev Out1 (T : SubgroupTestData) :=
  Challenge (bParam T) ×
  (Fin T.nGen → Fin (FParam T) → Bool) ×
  (Fin T.nGen → Fin 4) ×
  (Fin T.nGen → Fin 4)

/-- Structured Receiver 2 output per channel use: `(S, R, D_R, U ⊕ A_S)`. -/
abbrev Out2 (T : SubgroupTestData) :=
  (Fin T.nGen → Fin 4) ×
  (Fin T.nGen → Fin 4) ×
  (Fin T.nGen → Fin (hParam T) → Bool) ×
  (Fin T.nGen → Fin (hParam T) → Bool)

def a1Size (T : SubgroupTestData) : ℕ :=
  2 ^ bParam T * (cardR T (bParam T) * ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)))

def a2Size (T : SubgroupTestData) : ℕ :=
  4 ^ T.nGen * (4 ^ T.nGen * (2 ^ hParam T) ^ T.nGen)

def b1Size (T : SubgroupTestData) : ℕ :=
  2 ^ bParam T * ((2 ^ FParam T) ^ T.nGen * (4 ^ T.nGen * 4 ^ T.nGen))

def b2Size (T : SubgroupTestData) : ℕ :=
  4 ^ T.nGen * (4 ^ T.nGen * ((2 ^ hParam T) ^ T.nGen * (2 ^ hParam T) ^ T.nGen))

lemma a1Size_pos (T : SubgroupTestData) : 0 < a1Size T :=
  Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.mul_pos (IC.Registry.cardR_pos T (bParam T))
      (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
        (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (by decide)))))

lemma a2Size_pos (T : SubgroupTestData) : 0 < a2Size T :=
  Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos _)))

lemma b1Size_pos (T : SubgroupTestData) : 0 < b1Size T :=
  Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))

lemma b2Size_pos (T : SubgroupTestData) : 0 < b2Size T :=
  Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (Nat.two_pow_pos _))))

/-- Explicit equivalence `In1 T ≃ Fin (a1Size T)`. -/
def in1Equiv (T : SubgroupTestData) : In1 T ≃ Fin (a1Size T) :=
  ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr
      ((bitsVecEquivFin T.nGen (FParam T)).prodCongr
        ((bitsVecEquivFin T.nGen (FParam T)).prodCongr
          (vecEquivFin 4 T.nGen (by decide)))))).trans
    (prod5Equiv (2 ^ bParam T) (cardR T (bParam T))
      ((2 ^ FParam T) ^ T.nGen) ((2 ^ FParam T) ^ T.nGen) (4 ^ T.nGen))

/-- Explicit equivalence `In2 T ≃ Fin (a2Size T)`. -/
def in2Equiv (T : SubgroupTestData) : In2 T ≃ Fin (a2Size T) :=
  ((vecEquivFin 4 T.nGen (by decide)).prodCongr
    ((vecEquivFin 4 T.nGen (by decide)).prodCongr
      (bitsVecEquivFin T.nGen (hParam T)))).trans
    (prod3Equiv (4 ^ T.nGen) (4 ^ T.nGen) ((2 ^ hParam T) ^ T.nGen))

/-- Explicit equivalence `Out1 T ≃ Fin (b1Size T)`. -/
def out1Equiv (T : SubgroupTestData) : Out1 T ≃ Fin (b1Size T) :=
  ((Equiv.refl _).prodCongr
    ((bitsVecEquivFin T.nGen (FParam T)).prodCongr
      ((vecEquivFin 4 T.nGen (by decide)).prodCongr
        (vecEquivFin 4 T.nGen (by decide))))).trans
    (prod4Equiv (2 ^ bParam T) ((2 ^ FParam T) ^ T.nGen) (4 ^ T.nGen) (4 ^ T.nGen))

/-- Explicit equivalence `Out2 T ≃ Fin (b2Size T)`. -/
def out2Equiv (T : SubgroupTestData) : Out2 T ≃ Fin (b2Size T) :=
  ((vecEquivFin 4 T.nGen (by decide)).prodCongr
    ((vecEquivFin 4 T.nGen (by decide)).prodCongr
      ((bitsVecEquivFin T.nGen (hParam T)).prodCongr
        (bitsVecEquivFin T.nGen (hParam T))))).trans
    (prod4Equiv (4 ^ T.nGen) (4 ^ T.nGen) ((2 ^ hParam T) ^ T.nGen) ((2 ^ hParam T) ^ T.nGen))

/-- Structured Receiver 1 deterministic output map eq. (4). -/
def chanF1 (T : SubgroupTestData) (x1 : In1 T) (x2 : In2 T) : Out1 T :=
  (x1.1, x1.2.2.1, x2.1, fun j => xor4 (x1.2.2.2.2 j) (x2.2.1 j))

/-- Structured Receiver 2 deterministic output map eq. (4). -/
def chanF2 (T : SubgroupTestData) (x1 : In1 T) (x2 : In2 T) : Out2 T :=
  let z := x1.1
  let r := x1.2.1
  let X := x1.2.2.1
  let X' := x1.2.2.2.1
  let S := x2.1
  let R := x2.2.1
  let U := x2.2.2
  let AS : Fin T.nGen → Fin (hParam T) → Bool :=
    fun j => probe (LParam T) (mParam T) (JParam T) (IC.Registry.label z r j false) (X j) (S j)
  let DR : Fin T.nGen → Fin (hParam T) → Bool :=
    fun j => probe (LParam T) (mParam T) (JParam T) (IC.Registry.label z r j true) (X' j) (R j)
  (S, R, DR, fun j => xorBits (U j) (AS j))

/-- The deterministic 2-user interference channel constructed from a K2 subgroup-test instance `T`. -/
def detIC2OfFA (T : SubgroupTestData) : DetIC2 where
  a1 := a1Size T
  a2 := a2Size T
  b1 := b1Size T
  b2 := b2Size T
  a1_pos := a1Size_pos T
  a2_pos := a2Size_pos T
  b1_pos := b1Size_pos T
  b2_pos := b2Size_pos T
  f1 x y := out1Equiv T (chanF1 T ((in1Equiv T).symm x) ((in2Equiv T).symm y))
  f2 x y := out2Equiv T (chanF2 T ((in1Equiv T).symm x) ((in2Equiv T).symm y))

/-- Raw natural-number table function matching `detIC2OfFA T` on valid inputs. -/
def rawChanTable (T : SubgroupTestData) (xy : ℕ × ℕ) : ℕ × ℕ :=
  let g := T.nGen
  let b := bParam T
  let L := LParam T
  let m := mParam T
  let J := JParam T
  let F := FParam T
  let h := hParam T
  let powF := 2 ^ F
  let powH := 2 ^ h
  let nX := powF ^ g
  let n4 := 4 ^ g
  let nU := powH ^ g
  -- Decode `xy.1` as `(z, r, X, X', tStr)`.
  let s4 := n4
  let s3 := nX * s4
  let s2 := nX * s3
  let s1 := cardR T b * s2
  let z := xy.1 / s1
  let rem1 := xy.1 % s1
  let r := rem1 / s2
  let rem2 := rem1 % s2
  let xNat := rem2 / s3
  let rem3 := rem2 % s3
  let x'Nat := rem3 / s4
  let tNat := rem3 % s4
  -- Decode `xy.2` as `(S, R, U)`.
  let q1 := n4 * nU
  let sNat := xy.2 / q1
  let qrem1 := xy.2 % q1
  let rNat := qrem1 / nU
  let uNat := qrem1 % nU
  -- Compute packed output fields.
  let txorR := vecPack 4 g (fun j => xor4Nat (digitNat 4 tNat j) (digitNat 4 rNat j))
  let drNat := vecPack powH g (fun j =>
    rawProbe L m J (rawLabel T b z r j true) (digitNat powF x'Nat j) (digitNat 4 rNat j))
  let uxorA := vecPack powH g (fun j =>
    xorBitsNat h (digitNat powH uNat j)
      (rawProbe L m J (rawLabel T b z r j false) (digitNat powF xNat j) (digitNat 4 sNat j)))
  -- Pack `Out1 = (z, X, S, T ⊕ R)` and `Out2 = (S, R, D_R, U ⊕ A_S)`.
  let o1 := z * (nX * (n4 * n4)) + (xNat * (n4 * n4) + (sNat * n4 + txorR))
  let o2 := sNat * (n4 * (nU * nU)) + (rNat * (nU * nU) + (drNat * nU + uxorA))
  (o1, o2)

lemma rawChanTable_spec (T : SubgroupTestData)
    (x : Fin (detIC2OfFA T).a1) (y : Fin (detIC2OfFA T).a2) :
    rawChanTable T (x.val, y.val) = (((detIC2OfFA T).f1 x y).val, ((detIC2OfFA T).f2 x y).val) := by
  set x1 := (in1Equiv T).symm x
  set x2 := (in2Equiv T).symm y
  set p1 := (prod5Equiv (2 ^ bParam T) (cardR T (bParam T))
    ((2 ^ FParam T) ^ T.nGen) ((2 ^ FParam T) ^ T.nGen) (4 ^ T.nGen)).symm x
  set p2 := (prod3Equiv (4 ^ T.nGen) (4 ^ T.nGen) ((2 ^ hParam T) ^ T.nGen)).symm y
  -- Unpack `.val` of the nested product encodings on `x1` and `x2`.
  have hz : x1.1.val = x.val / (cardR T (bParam T) *
      ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen))) := rfl
  have hr : x1.2.1.val = (x.val % (cardR T (bParam T) *
      ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)))) /
      ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)) := rfl
  have hX : (bitsVecEquivFin T.nGen (FParam T) x1.2.2.1).val =
      ((x.val % (cardR T (bParam T) *
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)))) %
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen))) /
        ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen) :=
    congrArg Fin.val ((bitsVecEquivFin T.nGen (FParam T)).apply_symm_apply p1.2.2.1)
  have hX' : (bitsVecEquivFin T.nGen (FParam T) x1.2.2.2.1).val =
      (((x.val % (cardR T (bParam T) *
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)))) %
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen))) %
        ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)) / (4 ^ T.nGen) :=
    congrArg Fin.val ((bitsVecEquivFin T.nGen (FParam T)).apply_symm_apply p1.2.2.2.1)
  have hT : (vecEquivFin 4 T.nGen (by decide) x1.2.2.2.2).val =
      (((x.val % (cardR T (bParam T) *
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)))) %
        ((2 ^ FParam T) ^ T.nGen * ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen))) %
        ((2 ^ FParam T) ^ T.nGen * 4 ^ T.nGen)) % (4 ^ T.nGen) :=
    congrArg Fin.val ((vecEquivFin 4 T.nGen (by decide)).apply_symm_apply p1.2.2.2.2)
  have hS : (vecEquivFin 4 T.nGen (by decide) x2.1).val =
      y.val / (4 ^ T.nGen * (2 ^ hParam T) ^ T.nGen) :=
    congrArg Fin.val ((vecEquivFin 4 T.nGen (by decide)).apply_symm_apply p2.1)
  have hR : (vecEquivFin 4 T.nGen (by decide) x2.2.1).val =
      (y.val % (4 ^ T.nGen * (2 ^ hParam T) ^ T.nGen)) / (2 ^ hParam T) ^ T.nGen :=
    congrArg Fin.val ((vecEquivFin 4 T.nGen (by decide)).apply_symm_apply p2.2.1)
  have hU : (bitsVecEquivFin T.nGen (hParam T) x2.2.2).val =
      (y.val % (4 ^ T.nGen * (2 ^ hParam T) ^ T.nGen)) % (2 ^ hParam T) ^ T.nGen :=
    congrArg Fin.val ((bitsVecEquivFin T.nGen (hParam T)).apply_symm_apply p2.2.2)
  -- Digit-recovery identities for each vector coordinate `j : Fin T.nGen`.
  have hdT : ∀ j : Fin T.nGen,
      digitNat 4 (vecEquivFin 4 T.nGen (by decide) x1.2.2.2.2).val j.val = (x1.2.2.2.2 j).val := by
    intro j
    exact congrArg Fin.val (congrFun (natToVec_vecToNat (by decide) x1.2.2.2.2) j)
  have hdS : ∀ j : Fin T.nGen,
      digitNat 4 (vecEquivFin 4 T.nGen (by decide) x2.1).val j.val = (x2.1 j).val := by
    intro j
    exact congrArg Fin.val (congrFun (natToVec_vecToNat (by decide) x2.1) j)
  have hdR : ∀ j : Fin T.nGen,
      digitNat 4 (vecEquivFin 4 T.nGen (by decide) x2.2.1).val j.val = (x2.2.1 j).val := by
    intro j
    exact congrArg Fin.val (congrFun (natToVec_vecToNat (by decide) x2.2.1) j)
  have hdX : ∀ j : Fin T.nGen,
      digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.1).val j.val =
        bitsToNat (x1.2.2.1 j) := by
    intro j
    have h := congrFun (Equiv.symm_apply_apply (bitsVecEquivFin T.nGen (FParam T)) x1.2.2.1) j
    rw [bitsVecEquivFin_symm_apply] at h
    have hlt : digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.1).val j.val <
        2 ^ FParam T := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [← bitsToNat_natToBits hlt, h]
  have hdX' : ∀ j : Fin T.nGen,
      digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.2.1).val j.val =
        bitsToNat (x1.2.2.2.1 j) := by
    intro j
    have h := congrFun (Equiv.symm_apply_apply (bitsVecEquivFin T.nGen (FParam T)) x1.2.2.2.1) j
    rw [bitsVecEquivFin_symm_apply] at h
    have hlt : digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.2.1).val j.val <
        2 ^ FParam T := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [← bitsToNat_natToBits hlt, h]
  have hdU : ∀ j : Fin T.nGen,
      digitNat (2 ^ hParam T) (bitsVecEquivFin T.nGen (hParam T) x2.2.2).val j.val =
        bitsToNat (x2.2.2 j) := by
    intro j
    have h := congrFun (Equiv.symm_apply_apply (bitsVecEquivFin T.nGen (hParam T)) x2.2.2) j
    rw [bitsVecEquivFin_symm_apply] at h
    have hlt : digitNat (2 ^ hParam T) (bitsVecEquivFin T.nGen (hParam T) x2.2.2).val j.val <
        2 ^ hParam T := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [← bitsToNat_natToBits hlt, h]
  -- Match `rawChanTable` componentwise against `out1Equiv` and `out2Equiv`.
  have hout1_val : ∀ o : Out1 T, (out1Equiv T o).val =
      o.1.val * ((2 ^ FParam T) ^ T.nGen * (4 ^ T.nGen * 4 ^ T.nGen)) +
        ((bitsVecEquivFin T.nGen (FParam T) o.2.1).val * (4 ^ T.nGen * 4 ^ T.nGen) +
          ((vecEquivFin 4 T.nGen (by decide) o.2.2.1).val * 4 ^ T.nGen +
            (vecEquivFin 4 T.nGen (by decide) o.2.2.2).val)) := by
    intro o
    change (finProdFinEquiv (o.1, finProdFinEquiv (bitsVecEquivFin T.nGen (FParam T) o.2.1,
      finProdFinEquiv (vecEquivFin 4 T.nGen (by decide) o.2.2.1,
        vecEquivFin 4 T.nGen (by decide) o.2.2.2)))).val = _
    simp only [finProdFinEquiv_val]
  have hout2_val : ∀ o : Out2 T, (out2Equiv T o).val =
      (vecEquivFin 4 T.nGen (by decide) o.1).val *
        (4 ^ T.nGen * ((2 ^ hParam T) ^ T.nGen * (2 ^ hParam T) ^ T.nGen)) +
        ((vecEquivFin 4 T.nGen (by decide) o.2.1).val *
          ((2 ^ hParam T) ^ T.nGen * (2 ^ hParam T) ^ T.nGen) +
          ((bitsVecEquivFin T.nGen (hParam T) o.2.2.1).val * (2 ^ hParam T) ^ T.nGen +
            (bitsVecEquivFin T.nGen (hParam T) o.2.2.2).val)) := by
    intro o
    change (finProdFinEquiv (vecEquivFin 4 T.nGen (by decide) o.1,
      finProdFinEquiv (vecEquivFin 4 T.nGen (by decide) o.2.1,
        finProdFinEquiv (bitsVecEquivFin T.nGen (hParam T) o.2.2.1,
          bitsVecEquivFin T.nGen (hParam T) o.2.2.2)))).val = _
    simp only [finProdFinEquiv_val]
  dsimp only [rawChanTable, detIC2OfFA]
  rw [hout1_val, hout2_val]
  dsimp only [chanF1, chanF2]
  rw [← hz, ← hr, ← hX, ← hX', ← hT, ← hS, ← hR, ← hU]
  have htxor : vecPack 4 T.nGen (fun j =>
        xor4Nat (digitNat 4 (vecEquivFin 4 T.nGen (by decide) x1.2.2.2.2).val j)
          (digitNat 4 (vecEquivFin 4 T.nGen (by decide) x2.2.1).val j)) =
      (vecEquivFin 4 T.nGen (by decide) (fun j => xor4 (x1.2.2.2.2 j) (x2.2.1 j))).val := by
    change vecPack 4 T.nGen _ = vecPack 4 T.nGen _
    refine vecPack_congr fun j hj => ?_
    simp only [dite_eq_left hj, hdT ⟨j, hj⟩, hdR ⟨j, hj⟩, xor4Nat_eq]
  have hdr : vecPack (2 ^ hParam T) T.nGen (fun j =>
        rawProbe (LParam T) (mParam T) (JParam T)
          (rawLabel T (bParam T) x1.1.val x1.2.1.val j true)
          (digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.2.1).val j)
          (digitNat 4 (vecEquivFin 4 T.nGen (by decide) x2.2.1).val j)) =
      (bitsVecEquivFin T.nGen (hParam T) (fun j =>
        probe (LParam T) (mParam T) (JParam T)
          (IC.Registry.label x1.1 x1.2.1 j true) (x1.2.2.2.1 j) (x2.2.1 j))).val := by
    refine Eq.trans ?_ (bitsVecEquivFin_apply_val _).symm
    refine vecPack_congr fun j hj => ?_
    simp only [dite_eq_left hj, hdX' ⟨j, hj⟩, hdR ⟨j, hj⟩]
    rw [show rawLabel T (bParam T) x1.1.val x1.2.1.val j true =
        (IC.Registry.label x1.1 x1.2.1 ⟨j, hj⟩ true).val from rfl]
    exact @rawProbe_eq (LParam T) (mParam T) (JParam T)
      (IC.Registry.label x1.1 x1.2.1 ⟨j, hj⟩ true) (x1.2.2.2.1 ⟨j, hj⟩) (x2.2.1 ⟨j, hj⟩)
  have huxor : vecPack (2 ^ hParam T) T.nGen (fun j =>
        xorBitsNat (hParam T)
          (digitNat (2 ^ hParam T) (bitsVecEquivFin T.nGen (hParam T) x2.2.2).val j)
          (rawProbe (LParam T) (mParam T) (JParam T)
            (rawLabel T (bParam T) x1.1.val x1.2.1.val j false)
            (digitNat (2 ^ FParam T) (bitsVecEquivFin T.nGen (FParam T) x1.2.2.1).val j)
            (digitNat 4 (vecEquivFin 4 T.nGen (by decide) x2.1).val j))) =
      (bitsVecEquivFin T.nGen (hParam T) (fun j =>
        xorBits (x2.2.2 j)
          (probe (LParam T) (mParam T) (JParam T)
            (IC.Registry.label x1.1 x1.2.1 j false) (x1.2.2.1 j) (x2.1 j)))).val := by
    refine Eq.trans ?_ (bitsVecEquivFin_apply_val _).symm
    refine vecPack_congr fun j hj => ?_
    simp only [dite_eq_left hj, hdU ⟨j, hj⟩, hdX ⟨j, hj⟩, hdS ⟨j, hj⟩]
    have hl : rawLabel T (bParam T) x1.1.val x1.2.1.val j false =
        (IC.Registry.label x1.1 x1.2.1 ⟨j, hj⟩ false).val := rfl
    have hp := @rawProbe_eq (LParam T) (mParam T) (JParam T)
      (IC.Registry.label x1.1 x1.2.1 ⟨j, hj⟩ false) (x1.2.2.1 ⟨j, hj⟩) (x2.1 ⟨j, hj⟩)
    rw [hl]
    refine Eq.trans (congrArg (xorBitsNat (hParam T) (bitsToNat (x2.2.2 ⟨j, hj⟩))) hp) ?_
    exact xorBitsNat_eq _ _
  rw [htxor, hdr, huxor]

lemma primrec_a1Size : Primrec a1Size :=
  Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_bParam)
    (Primrec.nat_mul.comp (IC.Registry.primrec_cardR.comp Primrec.id primrec_bParam)
      (Primrec.nat_mul.comp
        (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_FParam) primrec_nGen)
        (Primrec.nat_mul.comp
          (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_FParam) primrec_nGen)
          (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen))))

lemma primrec_a2Size : Primrec a2Size :=
  Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)
    (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)
      (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_hParam) primrec_nGen))

lemma primrec_b1Size : Primrec b1Size :=
  Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_bParam)
    (Primrec.nat_mul.comp
      (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_FParam) primrec_nGen)
      (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)
        (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)))

lemma primrec_b2Size : Primrec b2Size :=
  Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)
    (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 4) primrec_nGen)
      (Primrec.nat_mul.comp
        (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_hParam) primrec_nGen)
        (primrec_nat_pow.comp (primrec_nat_pow.comp (Primrec.const 2) primrec_hParam) primrec_nGen)))

lemma primrec_rawChanTable : Primrec₂ rawChanTable := by
  let P := SubgroupTestData × (ℕ × ℕ)
  have hT : Primrec (fun p : P => p.1) := Primrec.fst
  have hx : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hg : Primrec (fun p : P => p.1.nGen) := primrec_nGen.comp hT
  have hb : Primrec (fun p : P => bParam p.1) := primrec_bParam.comp hT
  have hL : Primrec (fun p : P => LParam p.1) := primrec_LParam.comp hT
  have hm : Primrec (fun p : P => mParam p.1) := primrec_mParam.comp hT
  have hJ : Primrec (fun p : P => JParam p.1) := primrec_JParam.comp hT
  have hF : Primrec (fun p : P => FParam p.1) := primrec_FParam.comp hT
  have hh : Primrec (fun p : P => hParam p.1) := primrec_hParam.comp hT
  have hpowF : Primrec (fun p : P => 2 ^ FParam p.1) := primrec_nat_pow.comp (Primrec.const 2) hF
  have hpowH : Primrec (fun p : P => 2 ^ hParam p.1) := primrec_nat_pow.comp (Primrec.const 2) hh
  have hnX : Primrec (fun p : P => (2 ^ FParam p.1) ^ p.1.nGen) := primrec_nat_pow.comp hpowF hg
  have hn4 : Primrec (fun p : P => 4 ^ p.1.nGen) := primrec_nat_pow.comp (Primrec.const 4) hg
  have hnU : Primrec (fun p : P => (2 ^ hParam p.1) ^ p.1.nGen) := primrec_nat_pow.comp hpowH hg
  have hs3 : Primrec (fun p : P => (2 ^ FParam p.1) ^ p.1.nGen * 4 ^ p.1.nGen) :=
    Primrec.nat_mul.comp hnX hn4
  have hs2 : Primrec (fun p : P => (2 ^ FParam p.1) ^ p.1.nGen * ((2 ^ FParam p.1) ^ p.1.nGen * 4 ^ p.1.nGen)) :=
    Primrec.nat_mul.comp hnX hs3
  have hs1 : Primrec (fun p : P => cardR p.1 (bParam p.1) *
      ((2 ^ FParam p.1) ^ p.1.nGen * ((2 ^ FParam p.1) ^ p.1.nGen * 4 ^ p.1.nGen))) :=
    Primrec.nat_mul.comp (IC.Registry.primrec_cardR.comp hT hb) hs2
  have hz : Primrec (fun p : P => p.2.1 / (cardR p.1 (bParam p.1) *
      ((2 ^ FParam p.1) ^ p.1.nGen * ((2 ^ FParam p.1) ^ p.1.nGen * 4 ^ p.1.nGen)))) :=
    Primrec.nat_div.comp hx hs1
  have hrem1 := Primrec.nat_mod.comp hx hs1
  have hr := Primrec.nat_div.comp hrem1 hs2
  have hrem2 := Primrec.nat_mod.comp hrem1 hs2
  have hxNat := Primrec.nat_div.comp hrem2 hs3
  have hrem3 := Primrec.nat_mod.comp hrem2 hs3
  have hx'Nat := Primrec.nat_div.comp hrem3 hn4
  have htNat := Primrec.nat_mod.comp hrem3 hn4
  have hq1 := Primrec.nat_mul.comp hn4 hnU
  have hsNat := Primrec.nat_div.comp hy hq1
  have hqrem1 := Primrec.nat_mod.comp hy hq1
  have hrNat := Primrec.nat_div.comp hqrem1 hnU
  have huNat := Primrec.nat_mod.comp hqrem1 hnU
  -- Helper `Primrec₂` for the three `vecPack` fields.
  have htxorR : Primrec (fun p : P =>
      vecPack 4 p.1.nGen (fun j => xor4Nat (digitNat 4 ((((p.2.1 % _) % _) % _) % _) j)
        (digitNat 4 ((p.2.2 % _) / _) j))) :=
    primrec_vecPack (Primrec.const 4) hg <|
      (primrec₂_xor4Nat.comp
        (primrec_digitNat (Primrec.const 4) (htNat.comp Primrec.fst) Primrec.snd)
        (primrec_digitNat (Primrec.const 4) (hrNat.comp Primrec.fst) Primrec.snd)).to₂
  have hdrNat : Primrec (fun p : P =>
      vecPack (2 ^ hParam p.1) p.1.nGen (fun j =>
        rawProbe (LParam p.1) (mParam p.1) (JParam p.1)
          (rawLabel p.1 (bParam p.1) (p.2.1 / _) ((p.2.1 % _) / _) j true)
          (digitNat (2 ^ FParam p.1) ((((p.2.1 % _) % _) % _) / _) j)
          (digitNat 4 ((p.2.2 % _) / _) j))) :=
    primrec_vecPack hpowH hg <|
      (primrec_rawProbe
        (hL.comp Primrec.fst) (hm.comp Primrec.fst) (hJ.comp Primrec.fst)
        (IC.Registry.primrec_rawLabel true (hT.comp Primrec.fst) (hb.comp Primrec.fst)
          (hz.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd)
        (primrec_digitNat (hpowF.comp Primrec.fst) (hx'Nat.comp Primrec.fst) Primrec.snd)
        (primrec_digitNat (Primrec.const 4) (hrNat.comp Primrec.fst) Primrec.snd)).to₂
  have huxorA : Primrec (fun p : P =>
      vecPack (2 ^ hParam p.1) p.1.nGen (fun j =>
        xorBitsNat (hParam p.1)
          (digitNat (2 ^ hParam p.1) ((p.2.2 % _) % _) j)
          (rawProbe (LParam p.1) (mParam p.1) (JParam p.1)
            (rawLabel p.1 (bParam p.1) (p.2.1 / _) ((p.2.1 % _) / _) j false)
            (digitNat (2 ^ FParam p.1) (((p.2.1 % _) % _) / _) j)
            (digitNat 4 (p.2.2 / _) j)))) :=
    primrec_vecPack hpowH hg <|
      (primrec_xorBitsNat (hh.comp Primrec.fst)
        (primrec_digitNat (hpowH.comp Primrec.fst) (huNat.comp Primrec.fst) Primrec.snd)
        (primrec_rawProbe
          (hL.comp Primrec.fst) (hm.comp Primrec.fst) (hJ.comp Primrec.fst)
          (IC.Registry.primrec_rawLabel false (hT.comp Primrec.fst) (hb.comp Primrec.fst)
            (hz.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd)
          (primrec_digitNat (hpowF.comp Primrec.fst) (hxNat.comp Primrec.fst) Primrec.snd)
          (primrec_digitNat (Primrec.const 4) (hsNat.comp Primrec.fst) Primrec.snd))).to₂
  have hn44 := Primrec.nat_mul.comp hn4 hn4
  have hnUU := Primrec.nat_mul.comp hnU hnU
  have ho1 := Primrec.nat_add.comp
    (Primrec.nat_mul.comp hz (Primrec.nat_mul.comp hnX hn44))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hxNat hn44)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hsNat hn4) htxorR))
  have ho2 := Primrec.nat_add.comp
    (Primrec.nat_mul.comp hsNat (Primrec.nat_mul.comp hn4 hnUU))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hrNat hnUU)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hdrNat hnU) huxorA))
  exact (ho1.pair ho2).to₂

/-- The channel constructor `detIC2OfFA` is primitive recursive. -/
theorem primrec_detIC2OfFA : Primrec detIC2OfFA :=
  DetIC2.primrec_of_table detIC2OfFA
    (primrec_a1Size.pair (primrec_a2Size.pair (primrec_b1Size.pair primrec_b2Size)))
    primrec_rawChanTable
    rawChanTable_spec

/-- The channel constructor `detIC2OfFA` is computable. -/
theorem computable_detIC2OfFA : Computable detIC2OfFA := primrec_detIC2OfFA.to_comp

end ChannelDef

/-! ## Part D: YES Zero-Error Cartesian Product Code -/

section YesCode

abbrev YesMsg1 (T : SubgroupTestData) (n : ℕ) :=
  (Fin n → Challenge (bParam T)) ×
  (Port T n → Fin (FParam T) → Bool) × (Port T n → Fin 4)

abbrev YesMsg2 (T : SubgroupTestData) (n : ℕ) :=
  (Port T n → Fin 4) × (Port T n → Fin (hParam T) → Bool)

lemma card_yesMsg1 (T : SubgroupTestData) (n : ℕ) :
    Fintype.card (YesMsg1 T n) = 2 ^ (n * B1OfFA T) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    show (4 : ℕ) = 2 ^ 2 by rfl]
  simp only [← pow_mul, ← pow_add]
  congr 1; unfold B1OfFA; ring

lemma card_yesMsg2 (T : SubgroupTestData) (n : ℕ) :
    Fintype.card (YesMsg2 T n) = 2 ^ (n * B2OfFA T) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by rfl]
  simp only [← pow_mul, ← pow_add]
  congr 1; unfold B2OfFA; ring

def yesE1 (T : SubgroupTestData) (n : ℕ) :
    Fin (2 ^ (n * B1OfFA T)) ≃ YesMsg1 T n :=
  (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_yesMsg1])).symm

def yesE2 (T : SubgroupTestData) (n : ℕ) :
    Fin (2 ^ (n * B2OfFA T)) ≃ YesMsg2 T n :=
  (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_yesMsg2])).symm

/-- Construct a zero-error Cartesian product code of blocklength `σ.N` and rates
`(B1OfFA T, B2OfFA T)` from any perfect finite action `σ` of `T`. -/
def yesZeroErrorCode (T : SubgroupTestData) (σ : FiniteAction T.nGen)
    (hy : K2.FA.Perfect T σ) :
    ICCode (detIC2OfFA T) σ.N (2 ^ (σ.N * B1OfFA T)) (2 ^ (σ.N * B2OfFA T)) :=
  let n := σ.N
  let M : Equiv.Perm (Port T n) := IC.Registry.modelMatching σ
  let honestR : (Fin n → Challenge (bParam T)) → (Fin n → IC.Registry.R T (bParam T)) :=
    fun z => Classical.choose (IC.Registry.yes_model σ hy (bParam T) z)
  let e1 := yesE1 T n
  let e2 := yesE2 T n
  { enc1 := fun i t =>
      let msg := e1 i
      let Z := msg.1
      let X := msg.2.1
      let Tmsg := msg.2.2
      let Rreg := honestR Z
      in1Equiv T (Z t, Rreg t, fun g => X (t, g), fun g => X (M.symm (t, g)), fun g => Tmsg (t, g))
    enc2 := fun j t =>
      let msg := e2 j
      let S := msg.1
      let U := msg.2
      in2Equiv T (fun g => S (t, g), fun g => S (M.symm (t, g)), fun g => U (t, g))
    dec1 := fun y1 =>
      let u := fun t => (out1Equiv T).symm (y1 t)
      let Z := fun t => (u t).1
      let X : Port T n → Fin (FParam T) → Bool := fun p => (u p.1).2.1 p.2
      let S : Port T n → Fin 4 := fun p => (u p.1).2.2.1 p.2
      let Tmsg : Port T n → Fin 4 := fun p => xor4 ((u p.1).2.2.2 p.2) (S (M.symm p))
      e1.symm (Z, X, Tmsg)
    dec2 := fun y2 =>
      let u := fun t => (out2Equiv T).symm (y2 t)
      let S : Port T n → Fin 4 := fun p => (u p.1).1 p.2
      let DR : Port T n → Fin (hParam T) → Bool := fun p => (u p.1).2.2.1 p.2
      let U : Port T n → Fin (hParam T) → Bool :=
        fun p => xorBits ((u p.1).2.2.2 p.2) (DR (M p))
      e2.symm (S, U) }

theorem yesZeroErrorCode_zeroError (T : SubgroupTestData) (σ : FiniteAction T.nGen)
    (hy : K2.FA.Perfect T σ) : (yesZeroErrorCode T σ hy).ZeroError := by
  intro i j
  dsimp only [ICCode.Correct, ICCode.out1, ICCode.out2, yesZeroErrorCode, detIC2OfFA]
  simp only [Equiv.symm_apply_apply]
  have hagree : ∀ (z : Fin σ.N → Challenge (bParam T)) (p : Port T σ.N),
      IC.Registry.labels z (Classical.choose (IC.Registry.yes_model σ hy (bParam T) z)) false p =
      IC.Registry.labels z (Classical.choose (IC.Registry.yes_model σ hy (bParam T) z)) true
        (IC.Registry.modelMatching σ p) :=
    fun z => Classical.choose_spec (IC.Registry.yes_model σ hy (bParam T) z)
  constructor
  · apply (Equiv.symm_apply_eq _).mpr
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext p
    dsimp only [chanF1]
    exact xor4_cancel_right _ _
  · apply (Equiv.symm_apply_eq _).mpr
    refine Prod.ext rfl ?_
    funext ⟨t, g⟩
    dsimp only [chanF2]
    set m1 := yesE1 T σ.N i
    set m2 := yesE2 T σ.N j
    set Rreg := Classical.choose (IC.Registry.yes_model σ hy (bParam T) m1.1)
    set M := IC.Registry.modelMatching σ
    have hlab : IC.Registry.label (m1.1 (M (t, g)).1) (Rreg (M (t, g)).1) (M (t, g)).2 true =
        IC.Registry.label (m1.1 t) (Rreg t) g false := (hagree m1.1 (t, g)).symm
    have hprobe : probe (LParam T) (mParam T) (JParam T)
        (IC.Registry.label (m1.1 (M (t, g)).1) (Rreg (M (t, g)).1) (M (t, g)).2 true)
        (m1.2.1 (M.symm (M (t, g)))) (m2.1 (M.symm (M (t, g)))) =
        probe (LParam T) (mParam T) (JParam T)
        (IC.Registry.label (m1.1 t) (Rreg t) g false)
        (m1.2.1 (t, g)) (m2.1 (t, g)) := by
      rw [hlab, Equiv.symm_apply_apply]
    rw [hprobe]
    exact xorBits_cancel_right _ _

theorem yes_in_capacity_region (T : SubgroupTestData) (h : ∃ σ, K2.FA.Perfect T σ) :
    InICCapacityRegion (detIC2OfFA T) ((B1OfFA T : ℝ), (B2OfFA T : ℝ)) := by
  obtain ⟨σ, hy⟩ := h
  have hmem := (yesZeroErrorCode T σ hy).inICCapacityRegion_of_zeroError σ.N_pos
    (yesZeroErrorCode_zeroError T σ hy)
  have h1 : Real.logb 2 ((2 ^ (σ.N * B1OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B1OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  have h2 : Real.logb 2 ((2 ^ (σ.N * B2OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B2OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  rwa [h1, h2] at hmem

theorem yes_benchB_le_zeroErrorSumCapacity (T : SubgroupTestData) (h : ∃ σ, K2.FA.Perfect T σ) :
    (benchB T : ℝ) ≤ ICZeroErrorSumCapacity (detIC2OfFA T) := by
  obtain ⟨σ, hy⟩ := h
  have hle := le_icZeroErrorSumCapacity σ.N_pos (yesZeroErrorCode_zeroError T σ hy)
  have h1 : Real.logb 2 ((2 ^ (σ.N * B1OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B1OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  have h2 : Real.logb 2 ((2 ^ (σ.N * B2OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B2OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  rw [h1, h2, ← Nat.cast_add, ← benchB_eq_add] at hle
  exact hle

/-! ### Vanishing-Failing-Roots Zero-Error Code (Section 4 Remark)

For ANY finite action `σ : FiniteAction T.nGen` (not necessarily perfect), using truthful
registries and fixing the payload chunks `U` to zero on the at most `2 * g * |failingRoots T σ|`
incident positive ports yields an exact zero-error code of blocklength `σ.N` with full Sender 1
rate `B1OfFA T` and Sender 2 rate at least `B2OfFA T - 2 * g * h * |failingRoots T σ| / σ.N`. -/

/-- Positive ports not incident to any failing root of `σ`. -/
def goodPorts (T : SubgroupTestData) (σ : FiniteAction T.nGen) : Finset (Port T σ.N) :=
  Finset.univ \ IC.Registry.incidentPorts T σ

lemma card_goodPorts_add_incident (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    (goodPorts T σ).card + (IC.Registry.incidentPorts T σ).card = σ.N * T.nGen := by
  unfold goodPorts
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Total Sender 2 payload bits carried by `approxYesZeroErrorCode T σ`. -/
def approxYesB2Bits (T : SubgroupTestData) (σ : FiniteAction T.nGen) : ℕ :=
  2 * (σ.N * T.nGen) + (goodPorts T σ).card * hParam T

lemma approxYesB2Bits_add_incident (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    approxYesB2Bits T σ + (IC.Registry.incidentPorts T σ).card * hParam T = σ.N * B2OfFA T := by
  unfold approxYesB2Bits B2OfFA
  have h := card_goodPorts_add_incident T σ
  generalize (goodPorts T σ).card = gp at h ⊢
  generalize (IC.Registry.incidentPorts T σ).card = ip at h ⊢
  generalize hParam T = hp
  calc 2 * (σ.N * T.nGen) + gp * hp + ip * hp
      = 2 * (σ.N * T.nGen) + (gp + ip) * hp := by ring
    _ = 2 * (σ.N * T.nGen) + (σ.N * T.nGen) * hp := by rw [h]
    _ = σ.N * (T.nGen * (hp + 2)) := by ring

abbrev ApproxYesMsg2 (T : SubgroupTestData) (σ : FiniteAction T.nGen) :=
  (Port T σ.N → Fin 4) × (Fin (goodPorts T σ).card → Fin (hParam T) → Bool)

lemma card_approxYesMsg2 (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    Fintype.card (ApproxYesMsg2 T σ) = 2 ^ approxYesB2Bits T σ := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by rfl,
    ← pow_mul, ← pow_mul, ← pow_add]
  apply congrArg (2 ^ ·)
  rw [approxYesB2Bits, mul_comm (hParam T)]

def approxYesE2 (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    Fin (2 ^ approxYesB2Bits T σ) ≃ ApproxYesMsg2 T σ :=
  (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_approxYesMsg2])).symm

/-- Construct a zero-error Cartesian product code of blocklength `σ.N` from ANY finite action `σ`,
fixing Sender 2's payload chunks to zero on `IC.Registry.incidentPorts T σ`. -/
def approxYesZeroErrorCode (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    ICCode (detIC2OfFA T) σ.N (2 ^ (σ.N * B1OfFA T)) (2 ^ approxYesB2Bits T σ) :=
  let n := σ.N
  let M : Equiv.Perm (Port T n) := IC.Registry.modelMatching σ
  let c := Classical.choose (IC.Registry.honest_fixed_coloring T σ)
  let honestR : (Fin n → Challenge (bParam T)) → (Fin n → IC.Registry.R T (bParam T)) :=
    fun z => IC.Registry.honest σ z c
  let e1 := yesE1 T n
  let e2 := approxYesE2 T σ
  let eGood : ↥(goodPorts T σ) ≃ Fin (goodPorts T σ).card := (goodPorts T σ).equivFin
  { enc1 := fun i t =>
      let msg := e1 i
      let Z := msg.1
      let X := msg.2.1
      let Tmsg := msg.2.2
      let Rreg := honestR Z
      in1Equiv T (Z t, Rreg t, fun g => X (t, g), fun g => X (M.symm (t, g)), fun g => Tmsg (t, g))
    enc2 := fun j t =>
      let msg := e2 j
      let S := msg.1
      let Ugood := msg.2
      let U : Port T n → Fin (hParam T) → Bool :=
        fun p => if hp : p ∈ goodPorts T σ then Ugood (eGood ⟨p, hp⟩) else fun _ => false
      in2Equiv T (fun g => S (t, g), fun g => S (M.symm (t, g)), fun g => U (t, g))
    dec1 := fun y1 =>
      let u := fun t => (out1Equiv T).symm (y1 t)
      let Z := fun t => (u t).1
      let X : Port T n → Fin (FParam T) → Bool := fun p => (u p.1).2.1 p.2
      let S : Port T n → Fin 4 := fun p => (u p.1).2.2.1 p.2
      let Tmsg : Port T n → Fin 4 := fun p => xor4 ((u p.1).2.2.2 p.2) (S (M.symm p))
      e1.symm (Z, X, Tmsg)
    dec2 := fun y2 =>
      let u := fun t => (out2Equiv T).symm (y2 t)
      let S : Port T n → Fin 4 := fun p => (u p.1).1 p.2
      let DR : Port T n → Fin (hParam T) → Bool := fun p => (u p.1).2.2.1 p.2
      let Ugood : Fin (goodPorts T σ).card → Fin (hParam T) → Bool :=
        fun k =>
          let p := (eGood.symm k).1
          xorBits ((u p.1).2.2.2 p.2) (DR (M p))
      e2.symm (S, Ugood) }

theorem approxYesZeroErrorCode_zeroError (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    (approxYesZeroErrorCode T σ).ZeroError := by
  intro i j
  dsimp only [ICCode.Correct, ICCode.out1, ICCode.out2, approxYesZeroErrorCode, detIC2OfFA]
  simp only [Equiv.symm_apply_apply]
  have hagree : ∀ (z : Fin σ.N → Challenge (bParam T)) (p : Port T σ.N),
      p ∉ IC.Registry.incidentPorts T σ →
      IC.Registry.labels z (IC.Registry.honest σ z
        (Classical.choose (IC.Registry.honest_fixed_coloring T σ))) false p =
      IC.Registry.labels z (IC.Registry.honest σ z
        (Classical.choose (IC.Registry.honest_fixed_coloring T σ))) true
        (IC.Registry.modelMatching σ p) :=
    fun z p hp => ((Classical.choose_spec (IC.Registry.honest_fixed_coloring T σ)).2 (bParam T) z p).mpr hp
  constructor
  · apply (Equiv.symm_apply_eq _).mpr
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext p
    dsimp only [chanF1]
    exact xor4_cancel_right _ _
  · apply (Equiv.symm_apply_eq _).mpr
    refine Prod.ext rfl ?_
    funext k
    dsimp only [chanF2]
    set m1 := yesE1 T σ.N i
    set m2 := approxYesE2 T σ j
    set c := Classical.choose (IC.Registry.honest_fixed_coloring T σ)
    set Rreg := IC.Registry.honest σ m1.1 c
    set M := IC.Registry.modelMatching σ
    set eGood := (goodPorts T σ).equivFin
    set p : Port T σ.N := (eGood.symm k).1
    have hgood : p ∈ goodPorts T σ := (eGood.symm k).2
    have hnotinc : p ∉ IC.Registry.incidentPorts T σ := (Finset.mem_sdiff.mp hgood).2
    have hlab : IC.Registry.label (m1.1 (M p).1) (Rreg (M p).1) (M p).2 true =
        IC.Registry.label (m1.1 p.1) (Rreg p.1) p.2 false := (hagree m1.1 p hnotinc).symm
    have hprobe : probe (LParam T) (mParam T) (JParam T)
        (IC.Registry.label (m1.1 (M p).1) (Rreg (M p).1) (M p).2 true)
        (m1.2.1 (M.symm (M p))) (m2.1 (M.symm (M p))) =
        probe (LParam T) (mParam T) (JParam T)
        (IC.Registry.label (m1.1 p.1) (Rreg p.1) p.2 false)
        (m1.2.1 p) (m2.1 p) := by
      rw [hlab, Equiv.symm_apply_apply]
    have hpeq : ((p.1, p.2) : Port T σ.N) = p := rfl
    have hek : eGood ⟨(p.1, p.2), hgood⟩ = k := by
      change eGood (eGood.symm k) = k
      exact eGood.apply_symm_apply k
    rw [hprobe, dite_eq_left hgood, hek]
    exact xorBits_cancel_right _ _

/-- Sender 2 rate lower bound for `approxYesZeroErrorCode T σ`:
losing at most `2 * g * h * |failingRoots T σ| / σ.N` bits per channel use. -/
theorem approxYes_R2_ge (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    (B2OfFA T : ℝ) -
        (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
          ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤
      (approxYesB2Bits T σ : ℝ) / (σ.N : ℝ) := by
  have hNpos : (0 : ℝ) < (σ.N : ℝ) := Nat.cast_pos.mpr σ.N_pos
  have heq : (approxYesB2Bits T σ : ℝ) +
      ((IC.Registry.incidentPorts T σ).card : ℝ) * (hParam T : ℝ) =
      (σ.N : ℝ) * (B2OfFA T : ℝ) := by
    exact_mod_cast approxYesB2Bits_add_incident T σ
  have hinc : ((IC.Registry.incidentPorts T σ).card : ℝ) ≤
      2 * (T.nGen : ℝ) * ((IC.Registry.failingRoots T σ).card : ℝ) := by
    exact_mod_cast IC.Registry.incidentPorts_card_le T σ
  have hmul : ((IC.Registry.incidentPorts T σ).card : ℝ) * (hParam T : ℝ) ≤
      2 * (T.nGen : ℝ) * (hParam T : ℝ) * ((IC.Registry.failingRoots T σ).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hinc (Nat.cast_nonneg (hParam T))
    linarith
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
  linarith

theorem approxYes_in_capacity_region (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    InICCapacityRegion (detIC2OfFA T) ((B1OfFA T : ℝ), (approxYesB2Bits T σ : ℝ) / (σ.N : ℝ)) := by
  have hmem := (approxYesZeroErrorCode T σ).inICCapacityRegion_of_zeroError σ.N_pos
    (approxYesZeroErrorCode_zeroError T σ)
  have h1 : Real.logb 2 ((2 ^ (σ.N * B1OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B1OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  have h2 : Real.logb 2 ((2 ^ approxYesB2Bits T σ : ℕ) : ℝ) / (σ.N : ℝ) =
      (approxYesB2Bits T σ : ℝ) / (σ.N : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rwa [h1, h2] at hmem

theorem approxYes_zeroErrorSumCapacity_ge (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    (benchB T : ℝ) -
        (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
          ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤
      ICZeroErrorSumCapacity (detIC2OfFA T) := by
  have hle := le_icZeroErrorSumCapacity σ.N_pos (approxYesZeroErrorCode_zeroError T σ)
  have h1 : Real.logb 2 ((2 ^ (σ.N * B1OfFA T) : ℕ) : ℝ) / (σ.N : ℝ) = (B1OfFA T : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr σ.N_pos.ne')]
  have h2 : Real.logb 2 ((2 ^ approxYesB2Bits T σ : ℕ) : ℝ) / (σ.N : ℝ) =
      (approxYesB2Bits T σ : ℝ) / (σ.N : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [h1, h2] at hle
  have hR2 := approxYes_R2_ge T σ
  have hB : (benchB T : ℝ) = (B1OfFA T : ℝ) + (B2OfFA T : ℝ) := by
    rw [benchB_eq_add, Nat.cast_add]
  linarith

/-- **Section 4 Closure-Capacity Achievability**: any sequence of finite actions with vanishing
fraction of failing roots achieves the full benchmark rate pair `(B1OfFA T, B2OfFA T)` in the
capacity region closure. -/
theorem vanishing_failingRoots_in_capacity_region (T : SubgroupTestData)
    (hv : ∀ δ : ℝ, 0 < δ → ∃ σ : FiniteAction T.nGen,
      ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤ δ) :
    InICCapacityRegion (detIC2OfFA T) ((B1OfFA T : ℝ), (B2OfFA T : ℝ)) := by
  refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, fun ε hε => ?_⟩
  let C : ℝ := 2 * (T.nGen : ℝ) * (hParam T : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨σ, hσ⟩ := hv (ε / (2 * C)) (by positivity)
  have hloss : (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
      ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤ ε / 2 := by
    have hcoeff : 2 * (T.nGen : ℝ) * (hParam T : ℝ) ≤ C := by dsimp [C]; linarith
    have hfrac_nn : 0 ≤ ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) := by positivity
    calc (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
          ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ)
        = (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
            (((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ)) := by ring
      _ ≤ C * (ε / (2 * C)) :=
          mul_le_mul hcoeff hσ hfrac_nn hC_pos.le
      _ = ε / 2 := by field_simp
  have hR2 : (B2OfFA T : ℝ) - ε / 2 ≤ (approxYesB2Bits T σ : ℝ) / (σ.N : ℝ) := by
    linarith [approxYes_R2_ge T σ]
  obtain ⟨N, hN⟩ := (approxYes_in_capacity_region T σ).2.2 (ε / 2) (by linarith)
  refine ⟨N, fun n hn hn0 => ?_⟩
  obtain ⟨M1, M2, D, hM1, hM2, hr1, hr2, herr⟩ := hN n hn hn0
  exact ⟨M1, M2, D, hM1, hM2, by linarith, by linarith, by linarith⟩

end YesCode

/-! ## Part E: Blocklength-`n` Projections, Information Budget Eq. (5), and Fano Bridge -/

section InfoBudget

variable {T : SubgroupTestData} {n : ℕ}

/-- Blocklength-`n` projections from Sender 1's input word `Fin n → In1 T`. -/
def ZOf (x1 : Fin n → In1 T) : Fin n → Challenge (bParam T) := fun t => (x1 t).1
def RregOf (x1 : Fin n → In1 T) : Fin n → IC.Registry.R T (bParam T) := fun t => (x1 t).2.1
def XOf (x1 : Fin n → In1 T) : Port T n → Fin (FParam T) → Bool := fun p => (x1 p.1).2.2.1 p.2
def X'Of (x1 : Fin n → In1 T) : Port T n → Fin (FParam T) → Bool := fun p => (x1 p.1).2.2.2.1 p.2
def TstrOf (x1 : Fin n → In1 T) : Port T n → Fin 4 := fun p => (x1 p.1).2.2.2.2 p.2

/-- Blocklength-`n` projections from Sender 2's input word `Fin n → In2 T`. -/
def SOf (x2 : Fin n → In2 T) : Port T n → Fin 4 := fun p => (x2 p.1).1 p.2
def ROf (x2 : Fin n → In2 T) : Port T n → Fin 4 := fun p => (x2 p.1).2.1 p.2
def UOf (x2 : Fin n → In2 T) : Port T n → Fin (hParam T) → Bool := fun p => (x2 p.1).2.2 p.2

/-- Positive probe vector `A_s(x1)` for an arbitrary positive selector word `s`. -/
def AOf (x1 : Fin n → In1 T) (s : Port T n → Fin 4) : Port T n → Fin (hParam T) → Bool :=
  probeVec (LParam T) (mParam T) (JParam T)
    (IC.Registry.labels (ZOf x1) (RregOf x1) false) (XOf x1) s

/-- Negative probe vector `D_r(x1)` for an arbitrary negative selector word `r`. -/
def DOf (x1 : Fin n → In1 T) (r : Port T n → Fin 4) : Port T n → Fin (hParam T) → Bool :=
  probeVec (LParam T) (mParam T) (JParam T)
    (IC.Registry.labels (ZOf x1) (RregOf x1) true) (X'Of x1) r

/-- Blocklength-`n` Receiver 1 and Receiver 2 channel output maps. -/
def Y1Of (x1 : Fin n → In1 T) (x2 : Fin n → In2 T) : Fin n → Out1 T :=
  fun t => chanF1 T (x1 t) (x2 t)

def Y2Of (x1 : Fin n → In1 T) (x2 : Fin n → In2 T) : Fin n → Out2 T :=
  fun t => chanF2 T (x1 t) (x2 t)

/-- Conditional entropy of `f(X₁, X₂)` given `X₂` under a product law `μ₁ × μ₂`
equals the `μ₂`-average of `H(f(X₁, x₂))`. -/
theorem Hcond_prod_eq_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ1 : FinDist α) (μ2 : FinDist β) (f : α → β → γ) :
    Hcond ((μ1.prod μ2).map (fun p => (f p.1 p.2, p.2))) =
      ∑ b : β, μ2.p b * H (μ1.map (fun a => f a b)) := by
  let ν := (μ1.prod μ2).map (fun p => (f p.1 p.2, p.2))
  have hsnd : ν.snd = μ2 := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
    change (μ1.prod μ2).map Prod.snd = μ2
    rw [FinDist.map_snd_eq_snd, FinDist.prod_snd]
  rw [Hcond_eq_sum_condGivenSnd ν]
  apply Finset.sum_congr rfl; intro b _
  have hpb : ν.snd.p b = μ2.p b := congrFun (congrArg FinDist.p hsnd) b
  by_cases hb : 0 < ν.snd.p b
  · rw [dite_eq_left hb, hpb]
    congr 1
    have hcond : ν.condGivenSnd b hb = μ1.map (fun a => f a b) := by
      ext c
      show ν.p (c, b) / ν.snd.p b = (μ1.map (fun a => f a b)).p c
      rw [hpb]
      simp only [ν, FinDist.map, FinDist.prod]
      have hfilt : (∑ p ∈ Finset.univ.filter (fun p : α × β => (f p.1 p.2, p.2) = (c, b)),
          μ1.p p.1 * μ2.p p.2) =
          (∑ a ∈ Finset.univ.filter (fun a : α => f a b = c), μ1.p a) * μ2.p b := by
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_mul]
        have hinner : ∀ b' : β,
            (∑ a : α, if (f a b', b') = (c, b) then μ1.p a * μ2.p b' else 0) =
            if b' = b then ∑ a : α, (if f a b = c then μ1.p a else 0) * μ2.p b else 0 := by
          intro b'
          by_cases hbb' : b' = b
          · subst hbb'
            simp only [Prod.mk.injEq, and_true, ite_true, ite_mul, zero_mul]
          · simp only [Prod.mk.injEq, hbb', and_false, ite_false, Finset.sum_const_zero]
        simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hfilt, mul_div_cancel_right₀ _ (hpb ▸ hb).ne']
    rw [hcond]
  · rw [dite_eq_right hb]
    have hb0 : μ2.p b = 0 := le_antisymm (not_lt.mp (hpb ▸ hb)) (μ2.nonneg b)
    rw [hb0, zero_mul]

/-- Average conditional entropy `b̄(s, r) = H(A_s | D_r)` under `μ1`. -/
noncomputable def bBar (μ1 : FinDist (Fin n → In1 T))
    (s r : Port T n → Fin 4) : ℝ :=
  Hcond (μ1.map (fun x1 => (AOf x1 s, DOf x1 r)))

/-- **Information Budget eq. (5)**: for any independent input distributions `μ1, μ2` at
blocklength `n`,
```
n * benchB T - (I₁ + I₂) ≥
  (n * b + N * F - H(Z, X)) + (2 * N - H(S)) + ∑_{(s,r)} p_{S,R}(s,r) * H(A_s | D_r).
``` -/
theorem info_budget_eq5 (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    let μ := μ1.prod μ2
    let pSR := μ2.map (fun x2 => (SOf x2, ROf x2))
    let I1 := MI (μ.map (fun p => (p.1, Y1Of p.1 p.2)))
    let I2 := MI (μ.map (fun p => (p.2, Y2Of p.1 p.2)))
    let N := n * T.nGen
    ((n * bParam T + N * FParam T : ℕ) : ℝ) - H (μ1.map (fun x1 => (ZOf x1, XOf x1))) +
    ((2 * N : ℕ) : ℝ) - H (μ2.map SOf) +
    ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4), pSR.p sr * bBar μ1 sr.1 sr.2
      ≤ (n * benchB T : ℝ) - (I1 + I2) := by
  intro μ pSR I1 I2 N
  have hcardPort : Fintype.card (Port T n) = N := by
    simp [Port, N, Fintype.card_prod, Fintype.card_fin]
  -- Step 1: Bound `I1 = H(Y1) - H(Y1 | X1) ≤ H(Z, X) + H(S) + 2N - H(S, R)`.
  have hI1 : I1 ≤ H (μ1.map (fun x1 => (ZOf x1, XOf x1))) + H (μ2.map SOf) +
      ((2 * N : ℕ) : ℝ) - H pSR := by
    let ν1 := μ.map (fun p => (p.1, Y1Of p.1 p.2))
    have hI1_eq : I1 = H ν1.snd - Hcond ν1.swap := by
      dsimp only [I1, ν1]
      rw [← MI_swap, MI_eq_H_fst_sub_Hcond]
      rfl
    -- Upper bound `H(Y1) ≤ H(Z, X) + H(S) + 2N`.
    have hHY1 : H ν1.snd ≤ H (μ1.map (fun x1 => (ZOf x1, XOf x1))) +
        H (μ2.map SOf) + ((2 * N : ℕ) : ℝ) := by
      have hY1_eq : ν1.snd = μ.map (fun p => Y1Of p.1 p.2) := by
        rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
      rw [hY1_eq]
      let g1 : (Fin n → In1 T) × (Fin n → In2 T) →
          ((Fin n → Challenge (bParam T)) × (Port T n → Fin (FParam T) → Bool)) ×
          ((Port T n → Fin 4) × (Port T n → Fin 4)) :=
        fun p => ((ZOf p.1, XOf p.1), (SOf p.2, fun q => xor4 (TstrOf p.1 q) (ROf p.2 q)))
      have hfactor : H (μ.map (fun p => Y1Of p.1 p.2)) = H (μ.map g1) := by
        refine H_map_eq_of_factors μ _ _
          (fun w t => (w.1.1 t, fun j => w.1.2 (t, j), fun j => w.2.1 (t, j), fun j => w.2.2 (t, j)))
          (fun y => ((fun t => (y t).1, fun q => (y q.1).2.1 q.2),
            (fun q => (y q.1).2.2.1 q.2, fun q => (y q.1).2.2.2 q.2)))
          (fun _ => rfl) (fun _ => rfl)
      rw [hfactor]
      have hsub1 := H_le_H_fst_add_H_snd (μ.map g1)
      have hfst1 : (μ.map g1).fst = μ1.map (fun x1 => (ZOf x1, XOf x1)) := by
        rw [← FinDist.map_fst_eq_fst, FinDist.map_map]
        change (μ1.prod μ2).map (fun p => (ZOf p.1, XOf p.1)) = _
        have : (fun p : (Fin n → In1 T) × (Fin n → In2 T) => (ZOf p.1, XOf p.1)) =
            (fun x1 => (ZOf x1, XOf x1)) ∘ Prod.fst := rfl
        rw [this, ← FinDist.map_map, FinDist.map_fst_eq_fst, FinDist.prod_fst]
      have hsnd1 := H_le_H_fst_add_H_snd (μ.map g1).snd
      have hsnd_fst : (μ.map g1).snd.fst = μ2.map SOf := by
        rw [← FinDist.map_snd_eq_snd, ← FinDist.map_fst_eq_fst, FinDist.map_map, FinDist.map_map]
        have : ((Prod.fst ∘ Prod.snd) ∘ g1) = SOf ∘ Prod.snd := rfl
        rw [this, ← FinDist.map_map, FinDist.map_snd_eq_snd, FinDist.prod_snd]
      have hsnd_snd : H (μ.map g1).snd.snd ≤ ((2 * N : ℕ) : ℝ) := by
        have h := H_le_logb_card (μ.map g1).snd.snd
        have h4N : (4 : ℕ) ^ N = 2 ^ (2 * N) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        rw [Fintype.card_fun, Fintype.card_fin, hcardPort, h4N, logb_two_pow] at h
        exact h
      rw [hfst1] at hsub1
      rw [hsnd_fst] at hsnd1
      linarith
    -- Exact value `H(Y1 | X1) = H(S, R)`.
    have hHcond1 : Hcond ν1.swap = H pSR := by
      have hswap : ν1.swap = μ.map (fun p => (Y1Of p.1 p.2, p.1)) := by
        rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
      rw [hswap]
      unfold Hcond
      have hsnd_x1 : (μ.map (fun p => (Y1Of p.1 p.2, p.1))).snd = μ1 := by
        rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
        change μ.map Prod.fst = μ1
        rw [FinDist.map_fst_eq_fst]
        exact FinDist.prod_fst μ1 μ2
      -- `(Y1, X1)` determines and is determined by `(X1, (S, R))`.
      have hjoint1 : H (μ.map (fun p => (Y1Of p.1 p.2, p.1))) = H (μ1.prod pSR) := by
        have hprod_eq : μ1.prod pSR = μ.map (fun p => (p.1, (SOf p.2, ROf p.2))) := by
          ext ⟨x1, sr⟩
          simp only [FinDist.prod, pSR, FinDist.map, μ, Finset.sum_filter]
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          have hrow : ∀ a : Fin n → In1 T,
              (∑ b : Fin n → In2 T,
                if (a, (SOf b, ROf b)) = (x1, sr) then μ1.p a * μ2.p b else 0) =
              if a = x1 then ∑ b : Fin n → In2 T,
                if (SOf b, ROf b) = sr then μ1.p x1 * μ2.p b else 0 else 0 := by
            intro a
            by_cases ha : a = x1
            · subst ha; simp only [Prod.mk.injEq, true_and, ite_true]
            · simp only [Prod.mk.injEq, ha, false_and, ite_false, Finset.sum_const_zero]
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero]
        rw [hprod_eq]
        refine H_map_eq_of_factors μ _ _
          (fun w => (fun t => (ZOf w.1 t, fun j => XOf w.1 (t, j),
            fun j => w.2.1 (t, j), fun j => xor4 (TstrOf w.1 (t, j)) (w.2.2 (t, j))), w.1))
          (fun w => (w.2, (fun q => (w.1 q.1).2.2.1 q.2,
            fun q => xor4 (TstrOf w.2 q) ((w.1 q.1).2.2.2 q.2))))
          (fun _ => rfl) (fun p => ?_)
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext q
        change xor4 (TstrOf p.1 q) (xor4 (TstrOf p.1 q) (ROf p.2 q)) = ROf p.2 q
        rw [xor4_comm (TstrOf p.1 q) (ROf p.2 q), xor4_comm (TstrOf p.1 q)]
        exact xor4_cancel_right _ _
      rw [hjoint1, hsnd_x1, H_prod]
      ring
    linarith
  -- Step 2: Bound `I2 = H(Y2) - H(Y2 | X2) ≤ H(S, R) + N*h - ∑ pSR * bBar`.
  have hI2 : I2 ≤ H pSR + ((N * hParam T : ℕ) : ℝ) -
      ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4), pSR.p sr * bBar μ1 sr.1 sr.2 := by
    let ν2 := μ.map (fun p => (p.2, Y2Of p.1 p.2))
    have hI2_eq : I2 = H ν2.snd - Hcond ν2.swap := by
      dsimp only [I2, ν2]
      rw [← MI_swap, MI_eq_H_fst_sub_Hcond]
      rfl
    -- Upper bound `H(Y2) ≤ H(D_R, (S, R)) + N * h`.
    have hHY2 : H ν2.snd ≤ H (μ.map (fun p => (DOf p.1 (ROf p.2), (SOf p.2, ROf p.2)))) +
        ((N * hParam T : ℕ) : ℝ) := by
      have hY2_eq : ν2.snd = μ.map (fun p => Y2Of p.1 p.2) := by
        rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
      rw [hY2_eq]
      let g2 : (Fin n → In1 T) × (Fin n → In2 T) →
          ((Port T n → Fin (hParam T) → Bool) × ((Port T n → Fin 4) × (Port T n → Fin 4))) ×
          (Port T n → Fin (hParam T) → Bool) :=
        fun p => ((DOf p.1 (ROf p.2), (SOf p.2, ROf p.2)),
          fun q => xorBits (UOf p.2 q) (AOf p.1 (SOf p.2) q))
      have hfactor : H (μ.map (fun p => Y2Of p.1 p.2)) = H (μ.map g2) := by
        refine H_map_eq_of_factors μ _ _
          (fun w t => (fun j => w.1.2.1 (t, j), fun j => w.1.2.2 (t, j),
            fun j => w.1.1 (t, j), fun j => w.2 (t, j)))
          (fun y => ((fun q => (y q.1).2.2.1 q.2,
            (fun q => (y q.1).1 q.2, fun q => (y q.1).2.1 q.2)),
            fun q => (y q.1).2.2.2 q.2))
          (fun _ => rfl) (fun _ => rfl)
      rw [hfactor]
      have hsub := H_le_H_fst_add_H_snd (μ.map g2)
      have hfst2 : (μ.map g2).fst = μ.map (fun p => (DOf p.1 (ROf p.2), (SOf p.2, ROf p.2))) := by
        rw [← FinDist.map_fst_eq_fst, FinDist.map_map]; rfl
      have hsnd2 : H (μ.map g2).snd ≤ ((N * hParam T : ℕ) : ℝ) := by
        have h := H_le_logb_card (μ.map g2).snd
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcardPort,
          ← pow_mul, mul_comm (hParam T) N, logb_two_pow] at h
        exact h
      rw [hfst2] at hsub
      linarith
    -- Expand `H(D_R, (S, R)) = H(S, R) + ∑ pSR(s, r) * H(D_r)`.
    have hHDR : H (μ.map (fun p => (DOf p.1 (ROf p.2), (SOf p.2, ROf p.2)))) =
        H pSR + ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
          pSR.p sr * H (μ1.map (fun x1 => DOf x1 sr.2)) := by
      have hprod : μ.map (fun p => (DOf p.1 (ROf p.2), (SOf p.2, ROf p.2))) =
          (μ1.prod pSR).map (fun p => (DOf p.1 p.2.2, p.2)) := by
        ext ⟨d, sr⟩
        simp only [FinDist.map, FinDist.prod, μ, pSR, Finset.sum_filter]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x1 _
        dsimp only
        have hinner : ∀ x2 : Fin n → In2 T,
            (∑ sr' : (Port T n → Fin 4) × (Port T n → Fin 4),
              if (DOf x1 sr'.2, sr') = (d, sr) then
                μ1.p x1 * if (SOf x2, ROf x2) = sr' then μ2.p x2 else 0
              else 0) =
            if (DOf x1 (ROf x2), (SOf x2, ROf x2)) = (d, sr) then μ1.p x1 * μ2.p x2 else 0 := by
          intro x2
          rw [Finset.sum_eq_single sr]
          · by_cases hsr : (SOf x2, ROf x2) = sr
            · rw [← hsr]; simp
            · simp [hsr]
          · intro sr' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ sr) h
        trans (∑ x2 : Fin n → In2 T,
            ∑ sr' : (Port T n → Fin 4) × (Port T n → Fin 4),
              if (DOf x1 sr'.2, sr') = (d, sr) then
                μ1.p x1 * if (SOf x2, ROf x2) = sr' then μ2.p x2 else 0
              else 0)
        · exact (Finset.sum_congr rfl fun x2 _ => hinner x2).symm
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sr' _
          split_ifs <;> simp [Finset.mul_sum]
      rw [hprod]
      have hc := Hcond_prod_eq_sum μ1 pSR (fun x1 sr => DOf x1 sr.2)
      unfold Hcond at hc
      have hsnd : ((μ1.prod pSR).map (fun p => (DOf p.1 p.2.2, p.2))).snd = pSR := by
        rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
        change (μ1.prod pSR).map Prod.snd = pSR
        rw [FinDist.map_snd_eq_snd, FinDist.prod_snd]
      rw [hsnd] at hc
      linarith
    -- Exact value `H(Y2 | X2) = ∑ pSR(s, r) * H(A_s, D_r)`.
    have hHcond2 : Hcond ν2.swap =
        ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
          pSR.p sr * H (μ1.map (fun x1 => (AOf x1 sr.1, DOf x1 sr.2))) := by
      have hswap : ν2.swap = μ.map (fun p => (Y2Of p.1 p.2, p.2)) := by
        rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
      rw [hswap]
      -- Given `x2 = (S, R, U)`, `Y2` determines and is determined by `(A_S, D_R)`.
      have heq_cond : Hcond (μ.map (fun p => (Y2Of p.1 p.2, p.2))) =
          Hcond (μ.map (fun p => ((AOf p.1 (SOf p.2), DOf p.1 (ROf p.2)), p.2))) := by
        unfold Hcond
        have hs1 : (μ.map (fun p => (Y2Of p.1 p.2, p.2))).snd = μ2 := by
          rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
          change μ.map Prod.snd = μ2
          rw [FinDist.map_snd_eq_snd, FinDist.prod_snd]
        have hs2 : (μ.map (fun p => ((AOf p.1 (SOf p.2), DOf p.1 (ROf p.2)), p.2))).snd = μ2 := by
          rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
          change μ.map Prod.snd = μ2
          rw [FinDist.map_snd_eq_snd, FinDist.prod_snd]
        rw [hs1, hs2]
        congr 1
        refine H_map_eq_of_factors μ _ _
          (fun w => (fun t => (fun j => SOf w.2 (t, j), fun j => ROf w.2 (t, j),
            fun j => w.1.2 (t, j), fun j => xorBits (UOf w.2 (t, j)) (w.1.1 (t, j))), w.2))
          (fun w => ((fun q => xorBits (UOf w.2 q) ((w.1 q.1).2.2.2 q.2),
            fun q => (w.1 q.1).2.2.1 q.2), w.2))
          (fun _ => rfl) (fun p => ?_)
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext q
        change xorBits (UOf p.2 q) (xorBits (UOf p.2 q) (AOf p.1 (SOf p.2) q)) = AOf p.1 (SOf p.2) q
        funext i; unfold xorBits; cases UOf p.2 q i <;> cases AOf p.1 (SOf p.2) q i <;> rfl
      rw [heq_cond, Hcond_prod_eq_sum μ1 μ2 (fun x1 x2 => (AOf x1 (SOf x2), DOf x1 (ROf x2)))]
      -- Group the `x2` sum by `sr = (SOf x2, ROf x2)`.
      symm
      calc ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
            pSR.p sr * H (μ1.map (fun x1 => (AOf x1 sr.1, DOf x1 sr.2)))
          = ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
              ∑ x2 ∈ Finset.univ.filter (fun x2 => (SOf x2, ROf x2) = sr),
                μ2.p x2 * H (μ1.map (fun x1 => (AOf x1 (SOf x2), DOf x1 (ROf x2)))) := by
            apply Finset.sum_congr rfl; intro sr _
            simp only [pSR, FinDist.map, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x2 hx2
            have hsr : (SOf x2, ROf x2) = sr := (Finset.mem_filter.mp hx2).2
            rw [← hsr]
        _ = ∑ x2 : Fin n → In2 T,
              μ2.p x2 * H (μ1.map (fun x1 => (AOf x1 (SOf x2), DOf x1 (ROf x2)))) :=
            Finset.sum_fiberwise_of_maps_to (g := fun x2 => (SOf x2, ROf x2))
              (fun _ _ => Finset.mem_univ _) _
    -- Combine `H(Y2)` and `H(Y2 | X2)` using `bBar sr.1 sr.2 = H(A_s, D_r) - H(D_r)`.
    have hdiff : ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
        pSR.p sr * (H (μ1.map (fun x1 => (AOf x1 sr.1, DOf x1 sr.2))) -
          H (μ1.map (fun x1 => DOf x1 sr.2))) =
        ∑ sr, pSR.p sr * bBar μ1 sr.1 sr.2 := by
      apply Finset.sum_congr rfl; intro sr _
      congr 1
      unfold bBar Hcond
      have hsnd : (μ1.map (fun x1 => (AOf x1 sr.1, DOf x1 sr.2))).snd =
          μ1.map (fun x1 => DOf x1 sr.2) := by
        rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
      rw [hsnd]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith
  -- Step 3: Add `hI1` and `hI2` and compare with `n * benchB T`.
  have hB : ((n * benchB T : ℕ) : ℝ) =
      ((n * bParam T + N * FParam T : ℕ) : ℝ) + ((2 * N : ℕ) : ℝ) +
      ((2 * N : ℕ) : ℝ) + ((N * hParam T : ℕ) : ℝ) := by
    have hnat : n * benchB T = (n * bParam T + N * FParam T) + 2 * N + 2 * N + N * hParam T := by
      unfold benchB N; ring
    rw [hnat]; push_cast; ring
  have hcast : (n * benchB T : ℝ) = ((n * benchB T : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, hB]
  linarith

/-- Nonnegativity of each deficit term in eq. (5). -/
lemma H_ZX_le (μ1 : FinDist (Fin n → In1 T)) :
    H (μ1.map (fun x1 => (ZOf x1, XOf x1))) ≤ ((n * bParam T + (n * T.nGen) * FParam T : ℕ) : ℝ) := by
  have h := H_le_logb_card (μ1.map (fun x1 => (ZOf x1, XOf x1)))
  have hcard : Fintype.card ((Fin n → Challenge (bParam T)) × (Port T n → Fin (FParam T) → Bool)) =
      2 ^ (n * bParam T + (n * T.nGen) * FParam T) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← pow_mul, ← pow_add]
    exact congrArg (2 ^ ·) (by ring)
  rw [hcard, logb_two_pow] at h
  exact h

lemma H_Z_le (μ1 : FinDist (Fin n → In1 T)) :
    H (μ1.map ZOf) ≤ ((n * bParam T : ℕ) : ℝ) := by
  have h := H_le_logb_card (μ1.map ZOf)
  have hcard : Fintype.card (Fin n → Challenge (bParam T)) = 2 ^ (n * bParam T) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard, logb_two_pow] at h
  exact h

lemma H_X_le (μ1 : FinDist (Fin n → In1 T)) :
    H (μ1.map XOf) ≤ (((n * T.nGen) * FParam T : ℕ) : ℝ) := by
  have h := H_le_logb_card (μ1.map XOf)
  have hcard : Fintype.card (Port T n → Fin (FParam T) → Bool) = 2 ^ ((n * T.nGen) * FParam T) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard, logb_two_pow] at h
  exact h

lemma H_S_le (μ2 : FinDist (Fin n → In2 T)) :
    H (μ2.map SOf) ≤ ((2 * (n * T.nGen) : ℕ) : ℝ) := by
  have h := H_le_logb_card (μ2.map SOf)
  have hcard : Fintype.card (Port T n → Fin 4) = 2 ^ (2 * (n * T.nGen)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rw [hcard, logb_two_pow] at h
  exact h

lemma sum_bBar_nonneg (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    0 ≤ ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
      (μ2.map (fun x2 => (SOf x2, ROf x2))).p sr * bBar μ1 sr.1 sr.2 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (FinDist.nonneg _ _) (Hcond_nonneg _)

/-- Unconditional upper bound `I₁ + I₂ ≤ n * benchB T` for all independent input laws. -/
theorem sum_MI_le_benchB (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    let μ := μ1.prod μ2
    MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) + MI (μ.map (fun p => (p.2, Y2Of p.1 p.2))) ≤
      (n * benchB T : ℝ) := by
  have h5 := info_budget_eq5 μ1 μ2
  have hZX := H_ZX_le μ1
  have hS := H_S_le μ2
  have hb := sum_bBar_nonneg μ1 μ2
  linarith

/-- Product of mapped distributions equals the map of the product distribution. -/
lemma FinDist.prod_map {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (μ1 : FinDist α) (μ2 : FinDist β) (f : α → α') (g : β → β') :
    (μ1.map f).prod (μ2.map g) = (μ1.prod μ2).map (fun p => (f p.1, g p.2)) := by
  ext ⟨a', b'⟩
  simp only [FinDist.prod, FinDist.map, Finset.sum_filter]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  by_cases ha : f a = a' <;> by_cases hb : g b = b' <;> simp [ha, hb]

/-- Swapping factors of a product distribution. -/
lemma FinDist.prod_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ1 : FinDist α) (μ2 : FinDist β) :
    (μ1.prod μ2).map Prod.swap = μ2.prod μ1 := by
  ext ⟨b, a⟩
  simp only [FinDist.map, FinDist.prod, Finset.sum_filter]
  rw [Finset.sum_eq_single (a, b)]
  · simp [mul_comm]
  · intro p _ hne
    have hsw : p.swap ≠ (b, a) := by
      intro h; apply hne; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    simp [hsw]
  · intro h; exact absurd (Finset.mem_univ (a, b)) h

/-- Conditional entropy of `f(X₁, X₂)` given `X₁` under `μ₁ × μ₂`. -/
lemma Hcond_prod_fst_eq_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ1 : FinDist α) (μ2 : FinDist β) (f : α → β → γ) :
    Hcond ((μ1.prod μ2).map (fun p => (f p.1 p.2, p.1))) =
      ∑ a : α, μ1.p a * H (μ2.map (fun b => f a b)) := by
  have hmap : (μ1.prod μ2).map (fun p => (f p.1 p.2, p.1)) =
      (μ2.prod μ1).map (fun p => (f p.2 p.1, p.2)) := by
    rw [← FinDist.prod_swap μ1 μ2, FinDist.map_map]; rfl
  rw [hmap]
  exact Hcond_prod_eq_sum μ2 μ1 (fun b a => f a b)

/-- Deterministic encoding preserves mutual information across an independent partner:
`I(M₁; out(e₁(M₁), e₂(M₂))) = I(X₁; out(X₁, X₂))` where `X₁ = e₁(M₁)`, `X₂ = e₂(M₂)`. -/
lemma MI_prod_comp_fst_eq {α β α' β' γ : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] [DecidableEq γ]
    (μ1 : FinDist α) (μ2 : FinDist β) (e1 : α → α') (e2 : β → β') (out : α' → β' → γ) :
    MI ((μ1.prod μ2).map (fun p => (p.1, out (e1 p.1) (e2 p.2)))) =
      MI (((μ1.map e1).prod (μ2.map e2)).map (fun p => (p.1, out p.1 p.2))) := by
  let ν1 := (μ1.prod μ2).map (fun p => (p.1, out (e1 p.1) (e2 p.2)))
  let ν2 := ((μ1.map e1).prod (μ2.map e2)).map (fun p => (p.1, out p.1 p.2))
  rw [← MI_swap ν1, ← MI_swap ν2, MI_eq_H_fst_sub_Hcond, MI_eq_H_fst_sub_Hcond]
  have hfst : ν1.swap.fst = ν2.swap.fst := by
    have h1 : ν1.swap.fst = (μ1.prod μ2).map (fun p => out (e1 p.1) (e2 p.2)) := by
      rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, ← FinDist.map_fst_eq_fst,
        FinDist.map_map, FinDist.map_map]; rfl
    have h2 : ν2.swap.fst = (μ1.prod μ2).map (fun p => out (e1 p.1) (e2 p.2)) := by
      change ((((μ1.map e1).prod (μ2.map e2)).map (fun p => (p.1, out p.1 p.2))).swap).fst = _
      rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, ← FinDist.map_fst_eq_fst,
        FinDist.map_map, FinDist.map_map, FinDist.prod_map, FinDist.map_map]; rfl
    rw [h1, h2]
  have hcond : Hcond ν1.swap = Hcond ν2.swap := by
    have hsw1 : ν1.swap = (μ1.prod μ2).map (fun p => (out (e1 p.1) (e2 p.2), p.1)) := by
      rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
    have hsw2 : ν2.swap = ((μ1.map e1).prod (μ2.map e2)).map (fun p => (out p.1 p.2, p.1)) := by
      rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
    rw [hsw1, hsw2,
      Hcond_prod_fst_eq_sum μ1 μ2 (fun a b => out (e1 a) (e2 b)),
      Hcond_prod_fst_eq_sum (μ1.map e1) (μ2.map e2) out]
    rw [← Finset.sum_fiberwise_of_maps_to (g := e1) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro a' _
    change (∑ a ∈ Finset.univ.filter (fun a => e1 a = a'), μ1.p a * H (μ2.map (fun b => out (e1 a) (e2 b)))) =
      (∑ a ∈ Finset.univ.filter (fun a => e1 a = a'), μ1.p a) * H ((μ2.map e2).map (fun b' => out a' b'))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a ha
    have ha' : e1 a = a' := (Finset.mem_filter.mp ha).2
    rw [← ha']
    congr 1
    rw [FinDist.map_map]; rfl
  rw [hfst, hcond]

/-- Single-user Fano lower bound on `I(X₁; out(X₁, X₂))` from an upper bound `pe` on error
probability under independent uniform messages. -/
lemma fano_prod_fst {M1 M2 : ℕ} [Nonempty (Fin M1)] [Nonempty (Fin M2)]
    {α' β' γ : Type*} [Fintype α'] [Fintype β'] [Fintype γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ]
    (e1 : Fin M1 → α') (e2 : Fin M2 → β') (out : α' → β' → γ) (dec : γ → Fin M1)
    (pe : ℝ)
    (herr : (∑ p : Fin M1 × Fin M2,
        if dec (out (e1 p.1) (e2 p.2)) ≠ p.1 then
          ((FinDist.uniform (Fin M1)).prod (FinDist.uniform (Fin M2))).p p else 0) ≤ pe) :
    (1 - pe) * Real.logb 2 (M1 : ℝ) - 1 ≤
      MI ((((FinDist.uniform (Fin M1)).map e1).prod ((FinDist.uniform (Fin M2)).map e2)).map
        (fun p => (p.1, out p.1 p.2))) := by
  let μM1 := FinDist.uniform (Fin M1)
  let μM2 := FinDist.uniform (Fin M2)
  let μM := μM1.prod μM2
  let joint := μM.map (fun p => (p.1, out (e1 p.1) (e2 p.2)))
  have hfano := fano_ineq joint dec
  have hperr_eq : (∑ x : Fin M1 × γ, if dec x.2 ≠ x.1 then joint.p x else 0) =
      ∑ p : Fin M1 × Fin M2, if dec (out (e1 p.1) (e2 p.2)) ≠ p.1 then μM.p p else 0 := by
    simp only [joint, FinDist.map, Finset.sum_filter]
    have hinner : ∀ x : Fin M1 × γ,
        (if dec x.2 ≠ x.1 then
          ∑ p : Fin M1 × Fin M2, if (p.1, out (e1 p.1) (e2 p.2)) = x then μM.p p else 0
        else 0) =
        ∑ p : Fin M1 × Fin M2,
          if (p.1, out (e1 p.1) (e2 p.2)) = x then
            (if dec (out (e1 p.1) (e2 p.2)) ≠ p.1 then μM.p p else 0)
          else 0 := by
      intro x
      split_ifs with hx
      · apply Finset.sum_congr rfl; intro p _
        by_cases hp : (p.1, out (e1 p.1) (e2 p.2)) = x
        · have hx1 : p.1 = x.1 := congrArg Prod.fst hp
          have hx2 : out (e1 p.1) (e2 p.2) = x.2 := congrArg Prod.snd hp
          have hx' : dec (out (e1 p.1) (e2 p.2)) ≠ p.1 := by rw [hx2, hx1]; exact hx
          rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hx']
        · rw [ite_eq_right hp, ite_eq_right hp]
      · symm; apply Finset.sum_eq_zero; intro p _
        by_cases hp : (p.1, out (e1 p.1) (e2 p.2)) = x
        · have hx1 : p.1 = x.1 := congrArg Prod.fst hp
          have hx2 : out (e1 p.1) (e2 p.2) = x.2 := congrArg Prod.snd hp
          rw [ite_eq_left hp, hx2, hx1, ite_eq_right hx]
        · rw [ite_eq_right hp]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    simp
  have hperr_nn : 0 ≤ ∑ x : Fin M1 × γ, if dec x.2 ≠ x.1 then joint.p x else 0 :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact joint.nonneg x; exact le_rfl]
  have hperr_le1 : (∑ x : Fin M1 × γ, if dec x.2 ≠ x.1 then joint.p x else 0) ≤ 1 := by
    calc _ ≤ ∑ x : Fin M1 × γ, joint.p x :=
          Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact joint.nonneg x]
      _ = 1 := joint.sum_eq_one
  have hh2_le : h2 (∑ x : Fin M1 × γ, if dec x.2 ≠ x.1 then joint.p x else 0) ≤ 1 :=
    h2_le_one hperr_nn hperr_le1
  have hM1_pos : 0 < M1 := Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin M1)›
  have hlog_nn : 0 ≤ Real.logb 2 (M1 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hM1_pos)
  have hH1 : H joint.fst = Real.logb 2 (M1 : ℝ) := by
    have hf : joint.fst = μM1 := by
      rw [← FinDist.map_fst_eq_fst, FinDist.map_map]
      change μM.map Prod.fst = μM1
      rw [FinDist.map_fst_eq_fst, FinDist.prod_fst]
    rw [hf, H_uniform, Fintype.card_fin]
  rw [← MI_prod_comp_fst_eq μM1 μM2 e1 e2 out, MI_eq_H_fst_sub_Hcond, hH1]
  rw [Fintype.card_fin] at hfano
  have hperr_le : (∑ x : Fin M1 × γ, if dec x.2 ≠ x.1 then joint.p x else 0) ≤ pe :=
    hperr_eq.symm ▸ herr
  nlinarith [mul_le_mul_of_nonneg_right hperr_le hlog_nn]

/-- Fano bridge: any universal per-use upper bound `I₁ + I₂ ≤ n * K` over independent input laws
implies `ICSumCapacity (detIC2OfFA T) ≤ K`. -/
theorem icSumCapacity_le_of_MI_bound (T : SubgroupTestData) (K : ℝ)
    (hMI : ∀ (n : ℕ), 0 < n →
      ∀ (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)),
        let μ := μ1.prod μ2
        MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) +
        MI (μ.map (fun p => (p.2, Y2Of p.1 p.2))) ≤ (n : ℝ) * K) :
    ICSumCapacity (detIC2OfFA T) ≤ K := by
  refine csSup_le (icSumCapacity_nonempty _) ?_
  rintro s ⟨R, hR, rfl⟩
  -- For any `δ > 0`, find a code of sufficiently large length `n` and error `≤ η`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hsum_bdd : R.1 + R.2 ≤ Real.logb 2 (((detIC2OfFA T).b1 : ℝ) * (detIC2OfFA T).b2) := hR.sum_le
  set M_cap := max 1 (R.1 + R.2 + 2)
  have hM_pos : 0 < M_cap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η := min (1 / 4) (δ / (8 * M_cap))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_div : η ≤ δ / (8 * M_cap) := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := hR.2.2 η hη_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ : ℝ) (4 / δ))
  have hnN₀ : N₀ ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn.le)
  have hnd : 4 / δ < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hnd
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_rpos
  obtain ⟨M1, M2, C, hM1, hM2, hR1, hR2, herr⟩ := hN₀ n hnN₀ hn_pos
  have : Nonempty (Fin M1) := Fin.pos_iff_nonempty.mp hM1
  have : Nonempty (Fin M2) := Fin.pos_iff_nonempty.mp hM2
  -- Push uniform messages through the encoders to `In1 T` and `In2 T`.
  let eEnc1 : Fin M1 → (Fin n → In1 T) := fun i t => (in1Equiv T).symm (C.enc1 i t)
  let eEnc2 : Fin M2 → (Fin n → In2 T) := fun j t => (in2Equiv T).symm (C.enc2 j t)
  let μM1 := FinDist.uniform (Fin M1)
  let μM2 := FinDist.uniform (Fin M2)
  let μ1 := μM1.map eEnc1
  let μ2 := μM2.map eEnc2
  -- Fano for User 1.
  let dec1' : (Fin n → Out1 T) → Fin M1 := fun y => C.dec1 (fun t => out1Equiv T (y t))
  have hFano1 : (1 - C.avgJointError) * Real.logb 2 (M1 : ℝ) - 1 ≤
      MI ((μ1.prod μ2).map (fun p => (p.1, Y1Of p.1 p.2))) := by
    refine fano_prod_fst eEnc1 eEnc2 (Y1Of (T := T) (n := n)) dec1' C.avgJointError ?_
    have hsub : (∑ p : Fin M1 × Fin M2,
        if dec1' (Y1Of (eEnc1 p.1) (eEnc2 p.2)) ≠ p.1 then (μM1.prod μM2).p p else 0) ≤
        ∑ p : Fin M1 × Fin M2, if ¬ C.Correct p.1 p.2 then (μM1.prod μM2).p p else 0 := by
      apply Finset.sum_le_sum; intro p _
      by_cases h1 : dec1' (Y1Of (eEnc1 p.1) (eEnc2 p.2)) ≠ p.1
      · have hnc : ¬ C.Correct p.1 p.2 := by
          intro hc; apply h1
          have hout : (fun t => out1Equiv T (Y1Of (eEnc1 p.1) (eEnc2 p.2) t)) = C.out1 p.1 p.2 := by
            funext t; rfl
          change C.dec1 (fun t => out1Equiv T (Y1Of (eEnc1 p.1) (eEnc2 p.2) t)) = p.1
          rw [hout]; exact hc.1
        simp [h1, hnc]
      · simp only [h1, ↓reduceIte]
        by_cases hc : C.Correct p.1 p.2
        · simp [hc]
        · simp [hc, (μM1.prod μM2).nonneg p]
    refine hsub.trans_eq ?_
    simp only [ICCode.avgJointError, ICCode.errors, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, μM1, μM2, FinDist.prod, FinDist.uniform,
      Fintype.card_fin, div_eq_mul_inv, mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> ring
  -- Fano for User 2.
  let dec2' : (Fin n → Out2 T) → Fin M2 := fun y => C.dec2 (fun t => out2Equiv T (y t))
  have hFano2 : (1 - C.avgJointError) * Real.logb 2 (M2 : ℝ) - 1 ≤
      MI ((μ1.prod μ2).map (fun p => (p.2, Y2Of p.1 p.2))) := by
    have hsw : (μ2.prod μ1).map (fun p => (p.1, Y2Of p.2 p.1)) =
        (μ1.prod μ2).map (fun p => (p.2, Y2Of p.1 p.2)) := by
      rw [← FinDist.prod_swap μ1 μ2, FinDist.map_map]; rfl
    rw [← hsw]
    refine fano_prod_fst eEnc2 eEnc1 (fun x2 x1 => Y2Of x1 x2) dec2' C.avgJointError ?_
    have hsub : (∑ p : Fin M2 × Fin M1,
        if dec2' (Y2Of (eEnc1 p.2) (eEnc2 p.1)) ≠ p.1 then (μM2.prod μM1).p p else 0) ≤
        ∑ p : Fin M2 × Fin M1, if ¬ C.Correct p.2 p.1 then (μM2.prod μM1).p p else 0 := by
      apply Finset.sum_le_sum; intro p _
      by_cases h2 : dec2' (Y2Of (eEnc1 p.2) (eEnc2 p.1)) ≠ p.1
      · have hnc : ¬ C.Correct p.2 p.1 := by
          intro hc; apply h2
          have hout : (fun t => out2Equiv T (Y2Of (eEnc1 p.2) (eEnc2 p.1) t)) = C.out2 p.2 p.1 := by
            funext t; rfl
          change C.dec2 (fun t => out2Equiv T (Y2Of (eEnc1 p.2) (eEnc2 p.1) t)) = p.1
          rw [hout]; exact hc.2
        simp [h2, hnc]
      · simp only [h2, ↓reduceIte]
        by_cases hc : C.Correct p.2 p.1
        · simp [hc]
        · simp [hc, (μM2.prod μM1).nonneg p]
    refine hsub.trans_eq ?_
    rw [Fintype.sum_prod_type_right]
    simp only [ICCode.avgJointError, ICCode.errors, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, μM1, μM2, FinDist.prod, FinDist.uniform,
      Fintype.card_fin, div_eq_mul_inv, mul_inv, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  -- Combine with `hMI`.
  have hsum_MI := hMI n hn_pos μ1 μ2
  have hcomb : (1 - C.avgJointError) * (Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ)) -
      2 / (n : ℝ) ≤ K := by
    have htot : (1 - C.avgJointError) * (Real.logb 2 (M1 : ℝ) + Real.logb 2 (M2 : ℝ)) - 2 ≤
        (n : ℝ) * K := by linarith
    have hdiv := div_le_div_of_nonneg_right htot hn_rpos.le
    rw [mul_div_cancel_left₀ _ hn_rpos.ne'] at hdiv
    linarith [show ((1 - C.avgJointError) * (Real.logb 2 (M1 : ℝ) + Real.logb 2 (M2 : ℝ)) - 2) / (n : ℝ) =
      (1 - C.avgJointError) * (Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ)) -
        2 / (n : ℝ) by ring]
  have hrate_ge : R.1 + R.2 - 2 * η ≤ Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ) := by
    linarith
  have h1m_pos : 0 ≤ 1 - C.avgJointError := by linarith
  have hrate_nn : 0 ≤ Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ) :=
    add_nonneg (div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM1)) hn_rpos.le)
      (div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM2)) hn_rpos.le)
  have hstep1 : (1 - η) * (R.1 + R.2 - 2 * η) ≤
      (1 - C.avgJointError) * (Real.logb 2 (M1 : ℝ) / (n : ℝ) + Real.logb 2 (M2 : ℝ) / (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 - C.avgJointError by linarith) hrate_nn
    have h2 := mul_le_mul_of_nonneg_left hrate_ge (show (0 : ℝ) ≤ 1 - η by linarith)
    exact h2.trans h1
  have h2n : 2 / (n : ℝ) ≤ δ / 2 := by
    rw [div_le_iff₀ hn_rpos]
    have := (div_lt_iff₀ hδ).mp hnd
    linarith
  have hη_M : η * M_cap ≤ δ / 8 := by
    have := mul_le_mul_of_nonneg_right hη_le_div hM_pos.le
    have hne : M_cap ≠ 0 := hM_pos.ne'
    have hsimp : δ / (8 * M_cap) * M_cap = δ / 8 := by field_simp
    linarith
  have hR_le : R.1 + R.2 + 2 ≤ M_cap := le_max_right _ _
  have hR_nn : 0 ≤ R.1 + R.2 := add_nonneg hR.1 hR.2.1
  nlinarith

/-- Unconditional capacity upper bound `ICSumCapacity (detIC2OfFA T) ≤ benchB T`. -/
theorem sum_capacity_le_benchB (T : SubgroupTestData) :
    ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) :=
  icSumCapacity_le_of_MI_bound T (benchB T : ℝ) fun _ _ μ1 μ2 => sum_MI_le_benchB μ1 μ2

/-- Exact YES zero-error sum capacity: `C^(0)(W_T) = B`. -/
theorem yes_zero_error_sum_capacity (T : SubgroupTestData) (h : ∃ σ, K2.FA.Perfect T σ) :
    ICZeroErrorSumCapacity (detIC2OfFA T) = (benchB T : ℝ) :=
  le_antisymm ((icZeroErrorSumCapacity_le_icSumCapacity _).trans (sum_capacity_le_benchB T))
    (yes_benchB_le_zeroErrorSumCapacity T h)

/-- Exact YES sum capacity: `C(W_T) = B`. -/
theorem yes_sum_capacity (T : SubgroupTestData) (h : ∃ σ, K2.FA.Perfect T σ) :
    ICSumCapacity (detIC2OfFA T) = (benchB T : ℝ) :=
  le_antisymm (sum_capacity_le_benchB T)
    ((yes_benchB_le_zeroErrorSumCapacity T h).trans (icZeroErrorSumCapacity_le_icSumCapacity _))

/-- Exact zero-error sum capacity `C^(0)(W_T) = B` under vanishing failing-root fraction
(Section 4 closure remark). -/
theorem vanishing_failingRoots_zero_error_sum_capacity (T : SubgroupTestData)
    (hv : ∀ δ : ℝ, 0 < δ → ∃ σ : FiniteAction T.nGen,
      ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤ δ) :
    ICZeroErrorSumCapacity (detIC2OfFA T) = (benchB T : ℝ) := by
  refine le_antisymm ((icZeroErrorSumCapacity_le_icSumCapacity _).trans (sum_capacity_le_benchB T)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C : ℝ := 2 * (T.nGen : ℝ) * (hParam T : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨σ, hσ⟩ := hv (ε / C) (by positivity)
  have hloss : (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
      ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤ ε := by
    have hcoeff : 2 * (T.nGen : ℝ) * (hParam T : ℝ) ≤ C := by dsimp [C]; linarith
    have hfrac_nn : 0 ≤ ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) := by positivity
    calc (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
          ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ)
        = (2 * (T.nGen : ℝ) * (hParam T : ℝ)) *
            (((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ)) := by ring
      _ ≤ C * (ε / C) := mul_le_mul hcoeff hσ hfrac_nn hC_pos.le
      _ = ε := by field_simp
  linarith [approxYes_zeroErrorSumCapacity_ge T σ]

/-- Exact sum capacity `C(W_T) = B` under vanishing failing-root fraction
(Section 4 closure remark). -/
theorem vanishing_failingRoots_sum_capacity (T : SubgroupTestData)
    (hv : ∀ δ : ℝ, 0 < δ → ∃ σ : FiniteAction T.nGen,
      ((IC.Registry.failingRoots T σ).card : ℝ) / (σ.N : ℝ) ≤ δ) :
    ICSumCapacity (detIC2OfFA T) = (benchB T : ℝ) :=
  le_antisymm (sum_capacity_le_benchB T) <| by
    rw [← vanishing_failingRoots_zero_error_sum_capacity T hv]
    exact icZeroErrorSumCapacity_le_icSumCapacity _

end InfoBudget

end

end IC

/-! ## Axiom Checks for Section 4 Channel, YES Achievability & Information Budget -/
#print axioms IC.primrec_detIC2OfFA
#print axioms IC.computable_detIC2OfFA
#print axioms IC.computable_benchB
#print axioms IC.computable_B1OfFA
#print axioms IC.computable_B2OfFA
#print axioms IC.computable_epsNum
#print axioms IC.computable_epsDen
#print axioms IC.yesZeroErrorCode_zeroError
#print axioms IC.yes_in_capacity_region
#print axioms IC.yes_benchB_le_zeroErrorSumCapacity
#print axioms IC.approxYesZeroErrorCode_zeroError
#print axioms IC.approxYes_R2_ge
#print axioms IC.approxYes_in_capacity_region
#print axioms IC.approxYes_zeroErrorSumCapacity_ge
#print axioms IC.vanishing_failingRoots_in_capacity_region
#print axioms IC.vanishing_failingRoots_zero_error_sum_capacity
#print axioms IC.vanishing_failingRoots_sum_capacity
#print axioms IC.info_budget_eq5
#print axioms IC.sum_MI_le_benchB
#print axioms IC.icSumCapacity_le_of_MI_bound
#print axioms IC.sum_capacity_le_benchB
#print axioms IC.yes_zero_error_sum_capacity
#print axioms IC.yes_sum_capacity
