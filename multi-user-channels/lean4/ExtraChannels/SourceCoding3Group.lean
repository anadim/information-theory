module

public import ExtraChannels.SourceCoding3Defs

/-!
# Parallel grouping at distortion zero

For binary loss the grouped OR lies between the mean and the sum of the
component losses. At target zero both operational minima scale exactly,
without assuming an identity at positive distortion.

Back on the scalar source, repeated codes preserve expected distortion
exactly. Shortening them yields codes at every sufficiently large length.
-/

@[expose] public section
noncomputable section
namespace ExtraChannels.DistSource3

open Finset
open scoped Classical BigOperators

variable (W : DistSource3) (t : ℕ)

abbrev group : DistSource3 where
  Ω := Fin t → W.Ω
  S₁ := Fin t → W.S₁
  S₂ := Fin t → W.S₂
  S₃ := Fin t → W.S₃
  Out := Fin t → W.Out
  obs₁ x := W.obs₁ ∘ x
  obs₂ x := W.obs₂ ∘ x
  obs₃ x := W.obs₃ ∘ x
  d a b c y := if ∀ j, W.d (a j) (b j) (c j) (y j) = 0 then 0 else 1
  nonneg := by intros; split <;> norm_num

theorem group_loss (x : Fin t → W.Ω) (y : Fin t → W.Out) :
    (W.group t).loss x y = if ∀ j, W.loss (x j) (y j) = 0 then 0 else 1 := rfl

def Binary : Prop := ∀ x y, W.loss x y = 0 ∨ W.loss x y = 1

def Feasible : Prop := ∀ x, ∃ y, W.loss x y = 0

theorem group_feasible (h : W.Feasible) : (W.group t).Feasible := by
  intro x
  choose y hy using h
  exact ⟨fun j => y (x j), (W.group_loss ..).trans (ite_eq_left fun j => hy _)⟩

def splitWord (A : Type) (n t : ℕ) : (Fin (n*t) → A) ≃ (Fin n → Fin t → A) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by funext i j; simp

theorem unsplit {A : Type} {n t : ℕ} (x : Fin n → Fin t → A) (i : Fin n) (j : Fin t) :
    (splitWord A n t).symm x (finProdFinEquiv (i,j)) = x i j :=
  congrFun (congrFun ((splitWord A n t).apply_symm_apply x) i) j

variable {W t} {n : ℕ} {I J K : Type}

namespace Code

def serialize (C : (W.group t).Code n I J K) : W.Code (n*t) I J K where
  enc₁ x := C.enc₁ (splitWord _ _ _ x)
  enc₂ x := C.enc₂ (splitWord _ _ _ x)
  enc₃ x := C.enc₃ (splitWord _ _ _ x)
  dec i j k := (splitWord _ _ _).symm (C.dec i j k)

def parallel (t : ℕ) (C : W.Code (n*t) I J K) : (W.group t).Code n I J K where
  enc₁ x := C.enc₁ ((splitWord _ _ _).symm x)
  enc₂ x := C.enc₂ ((splitWord _ _ _).symm x)
  enc₃ x := C.enc₃ ((splitWord _ _ _).symm x)
  dec i j k := splitWord _ _ _ (C.dec i j k)

theorem parallel_zero (C : W.Code (n*t) I J K) (hc : C.ZeroDistortion) :
    (parallel t C).ZeroDistortion := by
  intro x i
  rw [W.group_loss t (x i) ((parallel t C).reconstruct x i)]
  apply ite_eq_left
  intro j
  have h := hc ((splitWord _ n t).symm x) (finProdFinEquiv (i,j))
  change W.loss (((splitWord W.Ω n t).symm x) (finProdFinEquiv (i,j))) _ = _ at h
  rw [unsplit] at h
  exact h

theorem serialize_distortion (C : (W.group t).Code n I J K) (ht : 0 < t) (h : W.Binary) :
    C.serialize.distortion ≤ C.distortion := by
  let _ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let f (x : Fin n → Fin t → W.Ω) (i : Fin n) :=
    ((W.group t).loss (x i) (C.reconstruct x i) : ℝ)
  have he : C.distortion = 𝔼 x : Fin (n*t) → W.Ω, 𝔼 i, f (splitWord _ n t x) i :=
    (Fintype.expect_equiv (splitWord W.Ω n t) _ (fun y => 𝔼 i, f y i) fun _ => rfl).symm
  rw [he, distortion]
  refine expect_le_expect fun x _ => ?_
  let a (j : Fin (n*t)) := (W.loss (x j) (C.serialize.reconstruct x j) : ℝ)
  have hr : (𝔼 j, a j) = 𝔼 i : Fin n, 𝔼 j : Fin t, a (finProdFinEquiv (i,j)) := by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun ij : Fin n × Fin t =>
      a (finProdFinEquiv ij)) a (fun _ => rfl), ← univ_product_univ, expect_product]
  rw [hr]
  refine expect_le_expect fun i _ => expect_le univ_nonempty fun j _ => ?_
  let y := splitWord W.Ω n t x
  have hr' : C.serialize.reconstruct x (finProdFinEquiv (i,j)) = C.reconstruct y i j := by
    change (splitWord W.Out n t).symm (C.reconstruct y) (finProdFinEquiv (i,j)) = _
    exact unsplit _ _ _
  change (W.loss (y i j) (C.serialize.reconstruct x (finProdFinEquiv (i,j))) : ℝ) ≤
    ((W.group t).loss (y i) (C.reconstruct y i) : ℝ)
  rw [hr', W.group_loss t (y i) (C.reconstruct y i)]
  split
  · rename_i h₀; rw [h₀]
  · rcases h (y i j) (C.reconstruct y i j) with he' | he' <;> simp [he']

theorem serialize_zero (C : (W.group t).Code n I J K) (hc : C.ZeroDistortion) :
    C.serialize.ZeroDistortion := by
  intro x i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := t)).surjective i
  let y := splitWord W.Ω n t x
  have h := hc y a
  rw [W.group_loss t (y a) (C.reconstruct y a)] at h
  split at h
  · rename_i hz
    change W.loss (y a b) ((splitWord W.Out n t).symm (C.reconstruct y) (finProdFinEquiv (a,b))) = 0
    rw [unsplit]
    exact hz b
  · norm_num at h

/-- Apply a length `n` code separately to each of the `t` columns. -/
def streams (C : W.Code n I J K) (t : ℕ) :
    (W.group t).Code n (Fin t → I) (Fin t → J) (Fin t → K) where
  enc₁ x j := C.enc₁ fun i => x i j
  enc₂ x j := C.enc₂ fun i => x i j
  enc₃ x j := C.enc₃ fun i => x i j
  dec a b c i j := C.dec (a j) (b j) (c j) i

theorem streams_zero (C : W.Code n I J K) (t : ℕ) (hc : C.ZeroDistortion) :
    (C.streams t).ZeroDistortion := by
  intro x i
  rw [W.group_loss t (x i) ((C.streams t).reconstruct x i)]
  exact ite_eq_left fun j => hc (fun k => x k j) i

private theorem mean_column {A : Type} [Fintype A] [Nonempty A] (j : Fin t)
    (f : (Fin n → A) → ℝ) :
    (𝔼 x : Fin n → Fin t → A, f (fun i => x i j)) = 𝔼 y, f y := by
  let flip : (Fin n → Fin t → A) ≃ (Fin t → Fin n → A) :=
    ⟨Function.swap, Function.swap, fun _ => rfl, fun _ => rfl⟩
  let e := flip.trans (Equiv.piSplitAt j (fun _ => Fin n → A))
  rw [Fintype.expect_equiv e (fun x => f (fun i => x i j)) (fun y => f y.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

/-- After serialization the score is the mean over all scalar positions,
not the grouped OR. This identity needs no binary-loss assumption. -/
theorem streams_serialize_distortion (C : W.Code n I J K) (ht : 0 < t) :
    (C.streams t).serialize.distortion = C.distortion := by
  let _ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let err (x : Fin n → W.Ω) (i : Fin n) := (W.loss (x i) (C.reconstruct x i) : ℝ)
  let B := (C.streams t).serialize
  let cost (x : Fin (n*t) → W.Ω) (k : Fin (n*t)) := (W.loss (x k) (B.reconstruct x k) : ℝ)
  have block (x : Fin (n*t) → W.Ω) :
      (𝔼 k, cost x k) = 𝔼 j, 𝔼 i, err (fun a => splitWord _ n t x a j) i := by
    rw [← Fintype.expect_equiv finProdFinEquiv
      (fun p : Fin n × Fin t => cost x (finProdFinEquiv p)) _ (fun _ => rfl),
      ← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl fun j _ => expect_congr rfl fun i _ => ?_
    change (W.loss (x (finProdFinEquiv (i,j))) ((splitWord W.Out n t).symm
      ((C.streams t).reconstruct (splitWord _ n t x)) (finProdFinEquiv (i,j))) : ℝ) = _
    rw [unsplit]
    rfl
  refine (Fintype.expect_equiv (splitWord W.Ω n t) (fun x => 𝔼 k, cost x k)
    (fun x => 𝔼 j, 𝔼 i, err (fun a => x a j) i) block).trans ?_
  rw [expect_comm]
  have col (j : Fin t) : (𝔼 x : Fin n → Fin t → W.Ω, 𝔼 i, err (fun a => x a j) i) =
      C.distortion := mean_column j (fun y => 𝔼 i, err y i)
  simp only [col, Fintype.expect_const]

theorem streams_distortion (C : W.Code n I J K) (t : ℕ) (hb : W.Binary) :
    (C.streams t).distortion ≤ t * C.distortion := by
  let err (y : Fin n → W.Ω) (i : Fin n) := (W.loss (y i) (C.reconstruct y i) : ℝ)
  have bound (x : Fin n → Fin t → W.Ω) (i : Fin n) :
      ((W.group t).loss (x i) ((C.streams t).reconstruct x i) : ℝ) ≤
        ∑ j, err (fun k => x k j) i := by
    have h₀ (j : Fin t) (_ : j ∈ univ) : 0 ≤ err (fun k => x k j) i :=
      Rat.cast_nonneg.mpr (W.nonneg ..)
    rw [W.group_loss t (x i) ((C.streams t).reconstruct x i)]
    split
    · rw [Rat.cast_zero]
      exact sum_nonneg h₀
    · rename_i h
      obtain ⟨j,hj⟩ := not_forall.mp h
      have he := (hb (x i j) ((C.streams t).reconstruct x i j)).resolve_left hj
      exact (congrArg (fun q : ℚ => (q : ℝ)) he.symm).le.trans (single_le_sum h₀ (mem_univ j))
  have hm (j : Fin t) : (𝔼 x : Fin n → Fin t → W.Ω, 𝔼 i, err (fun k => x k j) i) =
      C.distortion := mean_column j (fun y => 𝔼 i, err y i)
  have h := expect_le_expect (s := univ) fun x _ =>
    expect_le_expect (s := univ) fun i _ => bound x i
  simp only [expect_sum_comm, hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

end Code

variable (W)

section Scaling
open scoped Pointwise

private theorem streams_bits (t : ℕ) [Fintype I] [Fintype J] [Fintype K] {R : ℝ}
    (h : bits I + bits J + bits K ≤ n * R) :
    bits (Fin t → I) + bits (Fin t → J) + bits (Fin t → K) ≤ n * (t * R) := by
  have eq (A : Type) [Fintype A] : bits (Fin t → A) = t * bits A := by
    simp only [bits, SC3.width, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow, mul_div_assoc]
  rw [eq, eq, eq, ← mul_add, ← mul_add, mul_left_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem achievable_group_zero (ht : 0 < t) (hb : W.Binary) :
    {R | (W.group t).Achievable 0 R} = (t : ℝ) • {R | W.Achievable 0 R} := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  ext R
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨R / t, ⟨div_nonneg hr ht'.le,fun ε hε N => ?_⟩,mul_div_cancel₀ _ ht'.ne'⟩
    obtain ⟨n,I,J,K,i,j,k,C,hN,hn,hs,hd⟩ := h ε hε N
    refine ⟨n*t,I,J,K,i,j,k,C.serialize,hN.trans (Nat.le_mul_of_pos_right _ ht),
      Nat.mul_pos hn ht,hs.trans ?_,(C.serialize_distortion ht hb).trans hd⟩
    rw [Nat.cast_mul, mul_assoc, mul_add (t : ℝ), mul_div_cancel₀ _ ht'.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_left hε.le (Nat.one_le_cast.mpr ht))) (Nat.cast_nonneg _)
  · rintro ⟨r,⟨hr,h⟩,rfl⟩
    refine ⟨mul_nonneg ht'.le hr,fun ε hε N => ?_⟩
    obtain ⟨n,I,J,K,i,j,k,C,hN,hn,hs,hd⟩ := h (ε / t) (div_pos hε ht') N
    refine ⟨n,_,_,_,inferInstance,inferInstance,inferInstance,C.streams t,hN,hn,?_,
      (C.streams_distortion t hb).trans ?_⟩
    · have h' := streams_bits t hs
      rwa [mul_add (t : ℝ), mul_div_cancel₀ _ ht'.ne'] at h'
    · simpa only [zero_add, mul_div_cancel₀ _ ht'.ne'] using mul_le_mul_of_nonneg_left hd ht'.le

theorem zeroRates_group (ht : 0 < t) :
    (W.group t).zeroRates = (t : ℝ) • W.zeroRates := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  ext R
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hr,n,I,J,K,i,j,k,C,hn,hs,hz⟩
    refine ⟨R / t,⟨div_nonneg hr ht'.le,n*t,I,J,K,i,j,k,C.serialize,Nat.mul_pos hn ht,
      ?_,C.serialize_zero hz⟩,mul_div_cancel₀ _ ht'.ne'⟩
    rwa [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ ht'.ne']
  · rintro ⟨r,⟨hr,n,I,J,K,i,j,k,C,hn,hs,hz⟩,rfl⟩
    exact ⟨mul_nonneg ht'.le hr,n,_,_,_,inferInstance,inferInstance,inferInstance,
      C.streams t,hn,streams_bits t hs,C.streams_zero t hz⟩

theorem minSumRate_group_zero (ht : 0 < t) (hb : W.Binary) :
    (W.group t).minSumRate 0 = t * W.minSumRate 0 := by
  rw [minSumRate, W.achievable_group_zero ht hb]
  exact Real.sInf_smul_of_nonneg (Nat.cast_nonneg t) _

theorem zeroSumRate_group (ht : 0 < t) :
    (W.group t).zeroSumRate = t * W.zeroSumRate := by
  rw [zeroSumRate, W.zeroRates_group ht]
  exact Real.sInf_smul_of_nonneg (Nat.cast_nonneg t) _

end Scaling

section Length
variable {W} {m : ℕ}

/-- Discard a coordinate of at least average expected loss, then fix its
ticket by averaging. Each encoder inserts only its own fixed symbol. -/
private theorem Code.shorten_one (C : W.Code (n+1) I J K) (hn : 0 < n) :
    ∃ B : W.Code n I J K, B.distortion ≤ C.distortion := by
  let err (x : Fin (n+1) → W.Ω) (j : Fin (n+1)) := (W.loss (x j) (C.reconstruct x j) : ℝ)
  let f j := 𝔼 x, err x j
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  have drop : (𝔼 j, f (i.succAbove j)) ≤ 𝔼 j, f j := by
    have he : (𝔼 j, f j) * ((n : ℝ) + 1) = f i + ∑ j, f (i.succAbove j) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
        div_mul_cancel₀ _ (by positivity), Fin.sum_univ_succAbove f i]
    rw [Fintype.expect_eq_sum_div_card (fun j => f (i.succAbove j)), Fintype.card_fin,
      div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [he, expect_le univ_nonempty hi]
  let ins {A : Type} := Fin.insertNth (α := fun _ => A) i
  have comp {A B : Type} (g : A → B) (a : A) (x : Fin n → A) :
      g ∘ ins a x = ins (g a) (g ∘ x) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [ins]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
    simp [ins]
  let B (a : W.Ω) : W.Code n I J K :=
    ⟨fun x => C.enc₁ (ins (W.obs₁ a) x), fun x => C.enc₂ (ins (W.obs₂ a) x),
      fun x => C.enc₃ (ins (W.obs₃ a) x), fun u v w => C.dec u v w ∘ i.succAbove⟩
  have score (a x j) :
      (W.loss (x j) ((B a).reconstruct x j) : ℝ) = err (ins a x) (i.succAbove j) := by
    simp only [B, Code.reconstruct, Function.comp_apply, err, comp]
    rw [show ins a x (i.succAbove j) = x j from Fin.insertNth_apply_succAbove ..]
  have hav := Fintype.expect_equiv (Fin.insertNthEquiv (fun _ => W.Ω) i)
    (fun p => 𝔼 j, (W.loss (p.2 j) ((B p.1).reconstruct p.2 j) : ℝ))
    (fun x => 𝔼 j, err x (i.succAbove j)) fun p => expect_congr rfl fun j _ => score p.1 p.2 j
  rw [← univ_product_univ, expect_product] at hav
  obtain ⟨a,ha⟩ := SC3.minimize fun a => (B a).distortion
  refine ⟨B a,ha.trans (hav.le.trans ?_)⟩
  rw [expect_comm, Code.distortion, expect_comm (f := err)]
  exact drop

theorem Code.shorten (C : W.Code n I J K) (hm : 0 < m) (h : m ≤ n) :
    ∃ B : W.Code m I J K, B.distortion ≤ C.distortion := by
  induction h with
  | refl => exact ⟨C,le_rfl⟩
  | step h ih =>
    obtain ⟨A,hA⟩ := C.shorten_one (hm.trans_le h)
    obtain ⟨B,hB⟩ := ih A
    exact ⟨B,hB.trans hA⟩

def AchievableAt (W : DistSource3) (n : ℕ) (D R : ℝ) : Prop :=
  ∃ (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K) (C : W.Code n I J K),
    bits I + bits J + bits K ≤ n * R ∧ C.distortion ≤ D

/-- At most one extra block of messages suffices, with no increase in
per-letter distortion, even for an exact zero target. -/
theorem AchievableAt.eventually {D R r : ℝ} (h : W.AchievableAt n D R)
    (hn : 0 < n) (hR : 0 ≤ R) (hr : R < r) :
    ∃ N > 0, ∀ m ≥ N, W.AchievableAt m D r := by
  obtain ⟨I,J,K,i,j,k,C,hb,hd⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (n * R / (r - R))
  refine ⟨N+1,N.succ_pos,fun m hm => ?_⟩
  let t := m / n + 1
  have ht : 0 < t := Nat.succ_pos _
  have hlen : m ≤ n*t ∧ n*t ≤ m+n := by
    unfold t
    rw [Nat.mul_succ]
    have hdiv := Nat.div_add_mod m n
    have hmod := Nat.mod_lt m hn
    omega
  obtain ⟨B,hB⟩ := (C.streams t).serialize.shorten (N.succ_pos.trans_le hm) hlen.1
  rw [C.streams_serialize_distortion ht] at hB
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,B,(streams_bits t hb).trans ?_,hB.trans hd⟩
  have slack := (div_lt_iff₀ (sub_pos.mpr hr)).mp
    (hN.trans_le (Nat.cast_le.mpr (N.le_succ.trans hm)))
  rw [← mul_assoc, ← Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen.2) hR).trans ?_
  rw [Nat.cast_add]
  linarith only [slack]

end Length

def PerfectAt (n : ℕ) (R : ℝ) : Prop :=
  ∃ (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K) (C : W.Code n I J K),
    bits I + bits J + bits K ≤ n * R ∧ C.ZeroDistortion

def Converse (R : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (C : W.Code n I J K), 0 < n → C.distortion ≤ δ → n * R ≤ bits I + bits J + bits K

/-- The finite-block exclusion includes equality at both thresholds. -/
def StrictConverse (δ R : ℝ) : Prop :=
  ∀ (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (C : W.Code n I J K), 0 < n → C.distortion ≤ δ → n * R < bits I + bits J + bits K

theorem StrictConverse.weaken {W : DistSource3} {δ R : ℝ}
    (h : W.StrictConverse δ R) (hδ : 0 < δ) : W.Converse R :=
  ⟨δ,hδ,fun n I J K _ _ _ C hn hd => (h n I J K C hn hd).le⟩

theorem parallel_perfect {R : ℝ} (h : W.PerfectAt (n*t) R) :
    (W.group t).PerfectAt n (t * R) := by
  obtain ⟨I,J,K,i,j,k,C,hr,hc⟩ := h
  refine ⟨I,J,K,i,j,k,Code.parallel t C,?_,C.parallel_zero hc⟩
  rwa [← mul_assoc, ← Nat.cast_mul]

theorem parallel_converse {R : ℝ} (ht : 0 < t) (hb : W.Binary) (h : W.Converse R) :
    (W.group t).Converse (t * R) := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,fun n I J K _ _ _ C hn he => ?_⟩
  rw [← mul_assoc, ← Nat.cast_mul]
  exact h _ _ _ _ C.serialize (Nat.mul_pos hn ht) ((C.serialize_distortion ht hb).trans he)

theorem parallel_strict {δ R : ℝ} (ht : 0 < t) (hb : W.Binary) (h : W.StrictConverse δ R) :
    (W.group t).StrictConverse δ (t * R) := by
  intro n I J K _ _ _ C hn he
  rw [← mul_assoc, ← Nat.cast_mul]
  exact h _ _ _ _ C.serialize (Nat.mul_pos hn ht) ((C.serialize_distortion ht hb).trans he)

theorem Achievable.mono_distortion {W : DistSource3} {D D' R : ℝ}
    (h : W.Achievable D R) (hle : D ≤ D') : W.Achievable D' R := by
  refine ⟨h.1,fun ε hε N => ?_⟩
  obtain ⟨n,I,J,K,i,j,k,C,hN,hn,hb,hd⟩ := h.2 ε hε N
  exact ⟨n,I,J,K,i,j,k,C,hN,hn,hb,hd.trans (add_le_add_left hle _)⟩

theorem perfect_upper {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ N, ∃ n, N ≤ n ∧ 0 < n ∧ W.PerfectAt n R) :
    W.Achievable 0 R ∧ R ∈ W.zeroRates := by
  constructor
  · refine ⟨hr,fun ε hε N => ?_⟩
    obtain ⟨n,hN,hn,I,J,K,i,j,k,C,hb,hc⟩ := h N
    exact ⟨n,I,J,K,i,j,k,C,hN,hn,hb.trans (by gcongr; linarith),
      by rw [C.distortion_eq_zero hc]; linarith⟩
  · obtain ⟨n,_,hn,I,J,K,i,j,k,C,hb,hc⟩ := h 0
    exact ⟨hr,n,I,J,K,i,j,k,C,hn,hb,hc⟩

theorem upper {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ N, ∃ n, N ≤ n ∧ 0 < n ∧ W.PerfectAt n R) :
    W.minSumRate 0 ≤ R ∧ W.zeroSumRate ≤ R := by
  obtain ⟨ha,hz⟩ := W.perfect_upper hr h
  exact ⟨W.minSumRate_le ha,csInf_le ⟨0, fun _ h => h.1⟩ hz⟩

theorem nonempty (h : W.Feasible) : ∃ R, W.Achievable 0 R ∧ R ∈ W.zeroRates := by
  let _ := Fintype.ofFinite W.S₁
  let _ := Fintype.ofFinite W.S₂
  let _ := Fintype.ofFinite W.S₃
  let _ : Nonempty W.S₁ := Nonempty.map W.obs₁ inferInstance
  let _ : Nonempty W.S₂ := Nonempty.map W.obs₂ inferInstance
  let _ : Nonempty W.S₃ := Nonempty.map W.obs₃ inferInstance
  let _ : Nonempty W.Out := (h (Classical.arbitrary W.Ω)).nonempty
  have witness (a : W.S₁) (b : W.S₂) (c : W.S₃) :
      ∃ y, (∃ x, W.obs₁ x = a ∧ W.obs₂ x = b ∧ W.obs₃ x = c) → W.d a b c y = 0 := by
    by_cases hr : ∃ x, W.obs₁ x = a ∧ W.obs₂ x = b ∧ W.obs₃ x = c
    · obtain ⟨x,rfl,rfl,rfl⟩ := hr
      obtain ⟨y,hy⟩ := h x
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun hx => (hr hx).elim⟩
  choose dec hd using witness
  refine ⟨(Fintype.card W.S₁ : ℝ) + Fintype.card W.S₂ + Fintype.card W.S₃,
    W.perfect_upper (by positivity) ?_⟩
  intro N
  let n := N + 1
  let C : W.Code n (Fin n → W.S₁) (Fin n → W.S₂) (Fin n → W.S₃) :=
    ⟨id, id, id, fun a b c i => dec (a i) (b i) (c i)⟩
  refine ⟨n,N.le_succ,N.succ_pos,_,_,_,inferInstance,inferInstance,inferInstance,C,?_,
    fun x i => hd _ _ _ ⟨x i,rfl,rfl,rfl⟩⟩
  have hi (A : Type) [Fintype A] [Nonempty A] :
      bits (Fin n → A) ≤ (n : ℝ) * Fintype.card A := by
    have hl : Fintype.card (Fin n → A) ≤ 2 ^ (n * Fintype.card A) := by
      rw [Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have hb := Relay.Budget.H_le_bits (@id (Fin n → A)) hl
    rw [Relay.Budget.H_id, Nat.cast_mul] at hb
    exact hb
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (hi _) (hi _)) (hi _)

theorem lower_at {R D δ : ℝ} (hf : W.Feasible) (hD : 0 ≤ D) (hδ : D < δ)
    (h : ∀ (n : ℕ) (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (C : W.Code n I J K), 0 < n → C.distortion ≤ δ → n * R ≤ bits I + bits J + bits K) :
    R ≤ W.minSumRate D ∧ R ≤ W.zeroSumRate := by
  obtain ⟨r,ha,hz⟩ := W.nonempty hf
  constructor
  · refine le_csInf ⟨r,ha.mono_distortion hD⟩ fun s hs => ?_
    by_contra! hlt
    let ε := min (δ - D) ((R - s) / 2)
    have he : 0 < ε := lt_min (sub_pos.mpr hδ) (by linarith)
    obtain ⟨n,I,J,K,i,j,k,C,_,hn,hb,hd⟩ := hs.2 ε he 0
    have h₀ := h n I J K C hn (hd.trans (by linarith only [show ε ≤ δ - D from min_le_left ..]))
    have hh := le_of_mul_le_mul_left (h₀.trans hb) (Nat.cast_pos (α := ℝ) |>.mpr hn)
    linarith only [hh, hlt, show ε ≤ (R - s) / 2 from min_le_right ..]
  · refine le_csInf ⟨r,hz⟩ fun s hs => ?_
    obtain ⟨_,n,I,J,K,i,j,k,C,hn,hb,hc⟩ := hs
    have h₀ := h n I J K C hn ((C.distortion_eq_zero hc).trans_le (hD.trans hδ.le))
    exact le_of_mul_le_mul_left (h₀.trans hb) (Nat.cast_pos.mpr hn)

theorem lower {R : ℝ} (hf : W.Feasible) (h : W.Converse R) :
    R ≤ W.minSumRate 0 ∧ R ≤ W.zeroSumRate := by
  obtain ⟨δ,hδ,h⟩ := h
  exact W.lower_at hf le_rfl hδ h

#print axioms Code.streams_distortion
#print axioms Code.serialize_distortion
#print axioms Code.streams_serialize_distortion
#print axioms Code.shorten
#print axioms AchievableAt.eventually
#print axioms minSumRate_group_zero
#print axioms zeroSumRate_group
#print axioms parallel_perfect
#print axioms parallel_converse
#print axioms parallel_strict
#print axioms lower_at
#print axioms lower

end ExtraChannels.DistSource3
end
