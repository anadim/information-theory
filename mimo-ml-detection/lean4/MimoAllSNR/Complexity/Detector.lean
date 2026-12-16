import MimoAllSNR.MainTheorem

/-!
Scalar decision trees for the actual observation-dependent branches. The
dimension and SNR are parameters; one tree works for every channel and data
vector, including ties and rank-deficient inputs. The spectral interface
separates the cost of the numerical routine from its accuracy.
-/

noncomputable section

open Filter MeasureTheory Real
open MimoAllSNR.BitFirst MimoAllSNR.AllSNR

namespace MimoAllSNR.Complexity.Circuit

variable {Ω : Type} {S T : Bank Ω} {m n : ℕ} {ρ : ℝ} {M : ℕ → ℕ}

/-! ### Observable rejection and the pinned fallback -/

private theorem pinned_program (hm : ∀ j, SquareProduct j (M j)) (hn : 3 ≤ n)
    (ρ : ℝ) (x : Word n) :
    Decision _ (inputs n) (fun z => finish ρ z (select ρ z x (pins n ρ z)))
      (fun _ => ⌊40 * fullWork M 32 2 n⌋₊) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pins_eq]
  exact (tail_program hm ρ (fun _ _ => true) x).weaken fun _ =>
    Nat.le_floor (tailOps_le M 32 2 _)

/-- The arithmetic input is needed only for the intermediate band. In
particular, accuracy or measurability alone does not imply this bound. -/
def BandProgram (M : ℕ → ℕ) (D : Family) : Prop :=
  ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ → ρ / n < tailStart n →
    Decision _ (inputs n) (D n ρ) (fun _ => ⌊kernel M n * spectralUnits 32 2 n⌋₊)

private theorem band_le (M : ℕ → ℕ) (n : ℕ) :
    kernel M n * spectralUnits 32 2 n ≤ 40 * fullWork M 32 2 n := by
  have h : 0 ≤ kernel M n * (9 + 8 * pinUnits n) := by
    unfold kernel pinUnits sweepUnits
    positivity
  have ht : 0 ≤ kernel M n * spectralUnits 32 2 n := by
    unfold kernel spectralUnits candidates logFactor
    positivity
  unfold fullWork
  linarith only [h, ht, preliminary_nonneg n]

/-- Dispatch on the actual probe. Reuse its incumbent and pay for the
fallback only on the failed side of its comparison tree. -/
theorem high_program (hm : ∀ j, SquareProduct j (M j)) (hn : 3 ≤ n) (hρ : 0 < ρ)
    (hr : start n ≤ ρ) (D : Family)
    (hD : ρ / n < tailStart n →
      Decision _ (inputs n) (D n ρ) (fun _ => ⌊kernel M n * spectralUnits 32 2 n⌋₊)) :
    Decision _ (inputs n) (withSpectral D n ρ) (fun z => ⌊work M n ρ z⌋₊) := by
  classical
  let test := probe (n := n) ρ (fun _ => true)
  let extra := fun z => if z ∈ quickReject warm n ρ then ⌊40 * fullWork M 32 2 n⌋₊ else 0
  have hre (z) : z ∈ quickReject warm n ρ ↔ (test z).2 = false := by
    unfold start at hr
    rw [quickReject, ite_eq_left hr]
    simp only [Set.mem_ofPred_eq, test, probe, passed, decide_eq_false_iff_not]
    rfl
  refine Decision.weaken (c := fun z => frontOps n ρ + extra z) ?_ ?_
  · refine (probe_program (by omega : 1 < n) hρ (fun _ => true)).follow (d := extra) ?_
    rintro ⟨x, b⟩
    let P := fun z => test z = (x, b)
    have hx (t : Subtype P) : initial n ρ t.val = x := congrArg Prod.fst t.property
    have hb (t : Subtype P) : t.val ∈ quickReject warm n ρ ↔ b = false := by
      rw [hre, show test t.val = (x, b) from t.property]
    change Decision _ (restrict (inputs n) P) (fun t => withSpectral D n ρ t.val)
      (fun t => extra t.val)
    cases b
    · simp only [withSpectral, ite_eq_right hr.not_gt, hb, extra, ↓reduceIte]
      by_cases ht : ρ / n < tailStart n
      · simp only [ite_eq_left ht]
        exact ((hD ht).under P).weaken fun _ => Nat.floor_mono (band_le M n)
      · simp only [ite_eq_right ht, pinnedRule, hx]
        exact (pinned_program hm hn ρ x).under P
    · exact .ret x fun t => by
        simp only [withSpectral, ite_eq_right hr.not_gt, hb, Bool.true_eq_false, ↓reduceIte, hx]
  · intro z
    rw [work_eq, reservedWork]
    apply Nat.le_floor
    by_cases hz : z ∈ quickReject warm n ρ
    · simp only [extra, ite_eq_left hz, Set.indicator_of_mem hz, Nat.cast_add]
      exact add_le_add le_rfl (Nat.floor_le
        (mul_nonneg (by norm_num) ((preliminary_nonneg n).trans (preliminary_le M 32 2 n))))
    · simp [extra, hz]

theorem pinned_detector_program (hm : ∀ j, SquareProduct j (M j)) (hn : 3 ≤ n)
    (hρ : 0 < ρ) (hr : start n ≤ ρ) (ht : tailStart n ≤ ρ / n) :
    Decision _ (inputs n) (bounded n ρ) (fun z => ⌊work M n ρ z⌋₊) := by
  rw [← withSpectral_exact]
  exact high_program hm hn hρ hr _ fun h => (ht.not_gt h).elim

/-! ### Capped local search -/

private theorem absolute {x : Ω → ℝ} (hx : Known S x) : Scalar S 2 (fun t => |x t|) := by
  have a := Program.write (Gate.mul hx hx)
  have b := Program.write (Gate.sqrt (S := insert (fun t => x t * x t) S)
    (x := fun t => x t * x t) (Or.inl (Set.mem_insert _ _)) (fun _ => mul_self_nonneg _))
  simp only [← Real.sqrt_sq_eq_abs, sq]
  exact ⟨_, a.seq b, Or.inl (Set.mem_insert _ _)⟩

private theorem retain_program {u : Ω → Vec n} (hu : Coords S u) (a : ℝ) (L : ℕ) :
    Decision _ S (fun t => retain (u t) (Finset.univ.filter fun i => |u t i| ≤ a) L)
      (fun _ => 2 * n + n * (n + 1)) := by
  obtain ⟨T, q, hq⟩ := tabulate (fun i t => |u t i|) fun i => absolute (hu i)
  rw [Fintype.card_fin, mul_comm] at q
  let r := fun (ij : Fin n × Option (Fin n)) t => ij.2.elim a (fun j => |u t j|)
  have hr (ij) : Known T (r ij) := by
    rcases ij with ⟨i, _ | j⟩
    · exact Known.const _ _
    · exact hq j
  rw [show n * (n + 1) = (Finset.univ : Finset (Fin n × Option (Fin n))).card by simp]
  refine q.segment.run (tests Finset.univ (fun ij t => |u t ij.1|) r
    (fun i _ => hq _) (fun i _ => hr _) ?_)
  intro v w h
  have ha (i) : |u v i| ≤ a ↔ |u w i| ≤ a := h (i, none) (Finset.mem_univ _)
  have hl (i j) : |u v i| ≤ |u v j| ↔ |u w i| ≤ |u w j| :=
    h (i, some j) (Finset.mem_univ _)
  have he (i j) : |u v i| = |u v j| ↔ |u w i| = |u w j| := by
    rw [le_antisymm_iff, hl, hl, le_antisymm_iff]
  have ht (i j) : |u v i| < |u v j| ↔ |u w i| < |u w j| := by rw [← not_le, hl, not_le]
  have hs := Finset.filter_congr (s := Finset.univ) (fun i _ => ha i)
  unfold retain
  rw [hs]
  refine Finset.filter_congr fun i _ => ?_
  have hk (j) : toLex (|u v j|, j) < toLex (|u v i|, i) ↔
      toLex (|u w j|, j) < toLex (|u w i|, i) := by
    simp only [Prod.Lex.toLex_lt_toLex, he, ht]
  rw [Finset.filter_congr (fun j _ => hk j)]

private theorem restricted_gram {A : Ω → Design n n} (ha : Entries S (fun t => Matrix.of (A t)))
    (s : Finset (Fin n)) :
    ∃ T, Program S (2 * n * s.card ^ 2) T ∧
      ∀ i ∈ s, ∀ j ∈ s, Known T (fun t => gram (A t) i j) := by
  have h (ij : s × s) : Scalar S (2 * n) (fun t => gram (A t) ij.1.val ij.2.val) := by
    have p := dot (fun r t => A t r ij.1.val) (fun r t => A t r ij.2.val)
      (fun r => ha r _) (fun r => ha r _) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at p
    exact p.weaken (Nat.sub_le _ _)
  obtain ⟨_, p, hp⟩ := tabulate _ h
  rw [Fintype.card_prod, Fintype.card_coe, ← sq, mul_comm] at p
  exact ⟨_, p, fun i hi j hj => hp (⟨i, hi⟩, ⟨j, hj⟩)⟩

private theorem mask_score {G : Ω → Design n n} {d : Ω → Vec n} (hd : Coords S d)
    (x : Word n) (s e : Finset (Fin n)) (he : e ⊆ s)
    (hg : ∀ i ∈ s, ∀ j ∈ s, Known S (fun t => G t i j)) :
    Scalar S (4 * (1 + s.card) ^ 2) (fun t => subsetScore (G t) (d t) x e) := by
  let a := fun ij : Fin n × Fin n => signVal (x ij.1) * signVal (x ij.2)
  let b := fun (ij : Fin n × Fin n) t =>
    if ij ∈ e ×ˢ e then G t ij.1 ij.2 else 0
  have hb (ij) : Known S (b ij) := by
    by_cases h : ij ∈ e ×ˢ e
    · simp only [b, ite_eq_left h]
      exact hg _ (he (Finset.mem_product.mp h).1) _ (he (Finset.mem_product.mp h).2)
    · simp only [b, ite_eq_right h]
      exact Known.const _ _
  have h (t) : (∑ ij ∈ e ×ˢ e, a ij * b ij t) =
      ∑ i ∈ e, ∑ j ∈ e, signVal (x i) * signVal (x j) * G t i j := by
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun ij hij => by simp only [a, b, ite_eq_left hij]
  have q := dot (fun ij _ => a ij) b (fun _ => Known.const _ _) hb (e ×ˢ e)
  simp only [h, Finset.card_product] at q
  have p := dot (fun i _ => signVal (x i)) (fun i t => d t i)
    (fun _ => Known.const _ _) hd e
  have hc := Finset.card_le_card he
  have := Nat.mul_le_mul hc hc
  apply (p.add q).weaken
  rw [sq, add_mul, one_mul, mul_add s.card, mul_one]
  omega

private def maskedChoice (s : Finset (Word n)) (f : Word n → ℝ) :=
  selectWord fun y => if y ∈ s ∧ ∀ w ∈ s, f y ≤ f w then true else false

private theorem masked_min (s : Finset (Word n)) (hs : s.Nonempty)
    (f g : Ω → Word n → ℝ) (hg : ∀ y ∈ s, Known S (fun t => g t y))
    (he : ∀ t y w, f t y ≤ f t w ↔ g t y ≤ g t w) :
    Decision _ S (fun t => maskedChoice s (f t)) (fun _ => 2 * s.card) := by
  obtain ⟨_, q, hq⟩ := minimum g hs hg
  rw [two_mul]
  refine q.run (tests s (fun i t => g t i) (fun _ t => s.inf' hs (g t))
    (fun i hi => (hg i hi).mono q.incl) (fun _ _ => hq) ?_)
  intro v w h
  refine congrArg selectWord (funext fun i => ?_)
  have hm : (i ∈ s ∧ ∀ y ∈ s, f v i ≤ f v y) ↔ (i ∈ s ∧ ∀ y ∈ s, f w i ≤ f w y) := by
    refine and_congr_right fun hi => ?_
    simp only [he, ← Finset.le_inf'_iff hs]
    exact h i hi
  exact ite_congr (propext hm) (fun _ => rfl) (fun _ => rfl)

/-- Only the submatrix indexed by retained sites is computed. Even with
ties the output is exactly `localCheck`, not a new tie-breaking rule. -/
private theorem subcube_program {A : Ω → Design n n} {v : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t)))
    (x : Word n) (s : Finset (Fin n))
    (hd : Coords S (fun t => applyAT (A t) (v t - predict (A t) x))) :
    Decision _ S (fun t => maskedChoice (subcube x s) (leastSquares (A t) (v t)))
      (fun _ => localOps n s.card) := by
  let d := fun t => applyAT (A t) (v t - predict (A t) x)
  let g := fun t y => subsetScore (gram (A t)) (d t) x (errors y x)
  have hs : (subcube x s).Nonempty := ⟨x, by simp [errors]⟩
  have he (t y w) : leastSquares (A t) (v t) y ≤ leastSquares (A t) (v t) w ↔
      g t y ≤ g t w := by
    have h := score_order (A t) (v t) x (errors y x) (errors w x)
    rwa [flipSites_recover, flipSites_recover] at h
  obtain ⟨T, p, hp⟩ := restricted_gram ha s
  have h (y : subcube x s) : Scalar T (4 * (1 + s.card) ^ 2) (fun t => g t y.val) :=
    mask_score (G := fun t => gram (A t)) (hd.mono p.incl) x s _
      (mem_subcube.mp y.property) hp
  obtain ⟨_, q, hq⟩ := tabulate _ h
  have r := masked_min _ hs _ g (fun y hy => hq ⟨y, hy⟩) he
  refine (p.segment.run (q.segment.run r)).weaken fun _ => Nat.add_le_add_left ?_ _
  rw [Fintype.card_coe]
  calc
    _ = (subcube x s).card * (4 * (1 + s.card) ^ 2 + 2) := by ring
    _ ≤ 2 ^ s.card * (8 * (1 + s.card) ^ 2) :=
      Nat.mul_le_mul (subcube_card x s) (by
        have := one_le_pow₀ (by omega : 1 ≤ 1 + s.card) (n := 2)
        omega)
    _ = _ := mul_comm _ _

private theorem local_check_program (hn : 1 < n) {A : Ω → Design n n} {v : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v) (x : Word n) (a : ℝ) :
    Decision _ S (fun t => localCheck (A t) (v t) x a (Nat.clog 2 n))
      (fun _ => (13 + 18 * (1 + Nat.clog 2 n)) * n ^ 2) := by
  let L := Nat.clog 2 n
  let F := fun t => retain (field (A t) (v t) x) (near (A t) (v t) x a) L
  obtain ⟨_, p, hp⟩ := column_norms le_rfl ha
  obtain ⟨T, q, hf, _, hd⟩ := field_program le_rfl (ha.mono p.incl) (hv.mono p.incl) hp x
  have masks : Decision _ T F (fun _ => 2 * n + n * (n + 1)) := retain_program hf a L
  have r : Decision _ T (fun t => localCheck (A t) (v t) x a L)
      (fun _ => 2 * n + n * (n + 1) + 18 * (1 + L) * n ^ 2) := by
    refine masks.follow (d := fun _ => 18 * (1 + L) * n ^ 2) fun s => ?_
    let P := fun t => F t = s
    have he (t : Subtype P) : F t.val = s := t.property
    change Decision _ (restrict T P) (fun t => maskedChoice (subcube x (F t.val))
      (leastSquares (A t.val) (v t.val))) _
    simp_rw [he]
    by_cases hs : s.card ≤ L
    · exact ((subcube_program (v := v) (ha.mono (p.seq q).incl) x s hd).under P).weaken
        fun _ => (localOps_le hn hs).2
    · refine .ret x fun t => (hs ?_).elim
      rw [← he t, show F t.val = _ from rfl, retain_card]
      exact min_le_left _ _
  refine ((p.seq q).segment.run r).weaken fun _ => ?_
  unfold L
  nlinarith

theorem local_program (hn : 1 < n) (hl : (Nat.clog 2 n : ℝ) / 8 < ρ)
    (hr : 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ ∧ ρ < 6 * Nat.clog 2 n) (w : Word n) :
    Decision _ (inputs n) (localDetector ρ (fun _ => w)) (fun _ => frontOps n ρ) := by
  let L := Nat.clog 2 n
  let J := 1 + Nat.clog 2 L
  let T := min J ⌈ρ ^ (1 / 4 : ℝ)⌉₊
  obtain ⟨_, p, ha, hv⟩ := normalize n ρ
  have init := candidate_program le_rfl (by omega : 0 < n) ha hv w T (4 * J + 80)
  have q := init.bind (fun x z => localCheck (unitDesign z.1) (scaledData ρ z.2) x
    (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) L) (fun x => local_check_program hn ha hv x _)
  unfold localDetector
  simp only [parallelDetector, Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
  refine (p.segment.run q).weaken fun _ => ?_
  simp only [frontOps, hl.not_ge, and_false, hr, true_and, ↓reduceIte]
  unfold T J L
  rw [← add_mul, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### Training on the prefix and scoring on the holdout -/

private theorem activate {u : Ω → Vec n} (hu : Coords S u) :
    ∃ T, Segment S n T ∧ Coords T (fun t i => tanh (u t i)) := by
  refine ⟨S ∪ Set.range (fun i t => tanh (u t i)), ⟨Set.subset_union_left, ?_⟩,
    fun i => Or.inl (Or.inr ⟨i, rfl⟩)⟩
  intro α f c q
  refine .activate hu (fun _ => Nat.le_add_right _ _) ?_
  simpa only [Nat.add_sub_cancel_left] using q

private structure Stored (S : Bank Ω) (d : Ω → Training.State m n) : Prop where
  estimate : Coords S (fun t => (d t).1)
  residual : Coords S (fun t => (d t).2.1)
  variance : Known S (fun t => (d t).2.2)

private theorem Stored.mono {d : Ω → Training.State m n} (hd : Stored S d) (hs : S ⊆ T) :
    Stored T d := ⟨hd.estimate.mono hs, hd.residual.mono hs, hd.variance.mono hs⟩

section TrainingPath

variable {A : Ω → Design m n} {v : Ω → Vec m} {d : Ω → Training.State m n}

private def denoised (A : Design m n) (d : Training.State m n) : Vec n :=
  fun i => tanh ((d.1 i + applyAT A d.2.1 i) / d.2.2)

private theorem denoise_program (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t)))
    (hd : Stored S d) :
    ∃ T, Segment S (2 * n ^ 2 + 3 * n + 3) T ∧ Known T (fun t => (d t).2.2⁻¹) ∧
      Coords T (fun t => denoised (A t) (d t)) := by
  obtain ⟨U, p, hg⟩ := rectVec (Fintype.card_fin n).le ((Fintype.card_fin m).le.trans hm)
    ha.transpose hd.residual
  have q := (hd.variance.mono p.incl).reciprocal
  let V := insert (fun t => (d t).2.2⁻¹) U
  have hi : Known V (fun t => (d t).2.2⁻¹) := Or.inl (Set.mem_insert _ _)
  let u := fun t i => ((d t).1 i + applyAT (A t) (d t).2.1 i) / (d t).2.2
  have h (i) : Scalar V 2 (fun t => u t i) := by
    simp only [u, div_eq_mul_inv]
    exact (((hd.estimate i).mono (p.incl.trans q.incl)).read.add
      ((hg i).mono q.incl).read).mul hi.read
  obtain ⟨_, r, hr⟩ := tabulate _ h
  obtain ⟨_, a, hx⟩ := activate (u := u) hr
  rw [Fintype.card_fin] at r
  exact ⟨_, ((p.segment.seq q).seq (r.segment.seq a)).weaken (by omega),
    hi.mono (r.incl.trans a.incl), hx⟩

private def onsager (m : ℕ) (x : Vec n) : ℝ := (∑ i, (1 - x i ^ 2)) / (m : ℝ)

private theorem onsager_program {x : Ω → Vec n} (hx : Coords S x) (m : ℕ) :
    Scalar S (2 * n + 2) (fun t => onsager m (x t)) := by
  have q := dot (fun i t => x t i) (fun i t => x t i) hx hx Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at q
  simp only [onsager, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, div_eq_mul_inv, sq]
  exact (((Known.const S (n : ℝ)).read.sub q).mul (Known.const S (m : ℝ)⁻¹).read).weaken
    (by omega)

private theorem damp_program (s w : ℝ) (hd : Stored S d) (hi : Known S (fun t => (d t).2.2⁻¹))
    (hx : Coords S (fun t => denoised (A t) (d t)))
    (hc : Known S (fun t => onsager m (denoised (A t) (d t))))
    (he : Coords S (fun t => v t - applyA (A t) (denoised (A t) (d t)))) :
    ∃ T, Program S (3 * n + 6 * m + 4) T ∧
      Stored T (fun t => Training.step (A t) (v t) s w (d t)) := by
  let D := fun t => Training.step (A t) (v t) s w (d t)
  have hX (i) : Scalar S 3 (fun t => (D t).1 i) :=
    ((Known.const S (1 - w)).read.mul (hd.estimate i).read).add
      ((Known.const S w).read.mul (hx i).read)
  have hR (i) : Scalar S 6 (fun t => (D t).2.1 i) := by
    let x := fun t => denoised (A t) (d t)
    change Scalar S 6 (fun t => (1 - w) * (d t).2.1 i + w *
      ((v t - applyA (A t) (x t)) i + (onsager m (x t) / (d t).2.2) * (d t).2.1 i))
    simp only [div_eq_mul_inv]
    have h := (hd.residual i).read
    exact ((Known.const S (1 - w)).read.mul h).add
      ((Known.const S w).read.mul ((he i).read.add ((hc.read.mul hi.read).mul h)))
  have hV : Scalar S 4 (fun t => (D t).2.2) :=
    ((Known.const S (1 - w)).read.mul hd.variance.read).add
      ((Known.const S w).read.mul ((Known.const S s⁻¹).read.add hc.read))
  obtain ⟨_, p, hp⟩ := tabulate _ hX
  obtain ⟨_, q, hq⟩ := tabulate _ hR
  obtain ⟨_, r, hr⟩ := hV
  obtain ⟨_, a, ha⟩ := q.enlarge p.incl
  obtain ⟨_, b, hb⟩ := r.enlarge (p.seq a).incl
  rw [Fintype.card_fin] at p a
  exact ⟨_, ((p.seq a).seq b).weaken (by omega),
    ⟨fun i => (hp i).mono (a.incl.trans b.incl), fun i => (hq i).mono (ha.trans b.incl),
      hr.mono hb⟩⟩

private theorem training_step (hn : 3 ≤ n) (hm : m ≤ n)
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (s w : ℝ) (hd : Stored S d) :
    ∃ T, Segment S (11 * n ^ 2) T ∧ Stored T (fun t => Training.step (A t) (v t) s w (d t)) := by
  obtain ⟨_, p, hi, hx⟩ := denoise_program hm ha hd
  obtain ⟨_, q, hc⟩ := onsager_program hx m
  have a := p.seq q.segment
  obtain ⟨_, r, he⟩ := residual hm (ha.mono a.incl) (hv.mono a.incl) (hx.mono q.incl)
  have b := q.seq r
  obtain ⟨_, u, hu⟩ := damp_program (A := A) (v := v) s w (hd.mono (p.incl.trans b.incl))
    (hi.mono b.incl) (hx.mono b.incl) (hc.mono r.incl) he
  exact ⟨_, (p.seq (b.seq u).segment).weaken (by nlinarith), hu⟩

/-- Keep all earlier estimates live; asking for the whole menu does not
restart the recurrence at each depth. -/
private theorem trajectory (hn : 3 ≤ n) (hm : m ≤ n)
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (s w : ℝ) (k : ℕ) :
    ∃ T, Segment S (k * (11 * n ^ 2)) T ∧
      ∀ j ≤ k, Stored T (fun t => Training.path (A t) (v t) s w j) := by
  induction k with
  | zero =>
    refine ⟨_, (Program.idle _ _).segment, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨fun _ => Known.const _ 0, hv, Known.const _ _⟩
  | succ k ih =>
    obtain ⟨_, p, hp⟩ := ih
    obtain ⟨_, q, hq⟩ := training_step hn hm (ha.mono p.incl) (hv.mono p.incl) s w (hp k le_rfl)
    rw [Nat.succ_mul]
    refine ⟨_, p.seq q, fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · simp only [Training.path, Function.iterate_succ_apply']
      exact hq
    · exact (hp j (Nat.le_of_lt_succ hj)).mono q.incl

private theorem words_program (hn : 3 ≤ n) (hm : m ≤ n)
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (s w : ℝ) (k : ℕ) :
    Decision _ S (fun t => (rounded (Training.path (A t) (v t) s w k).1,
      Training.words (A t) (v t) s w k)) (fun _ => k * (12 * n ^ 2) + n) := by
  obtain ⟨T, p, hp⟩ := trajectory hn hm ha hv s w k
  let f := fun (i : Fin k) t => rounded (Training.path (A t) (v t) s w (i.val + 1)).1
  have h (i : Fin k) : Decision _ T (fun t => {f i t} : Ω → Finset (Word n)) (fun _ => n) :=
    (labels (hp (i.val + 1) i.isLt).estimate).map singleton
  have q := biUnion Finset.univ (fun i t => {f i t}) (fun _ _ => n) (fun i _ => h i)
  simp only [Finset.biUnion_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at q
  have r := (labels (hp k le_rfl).estimate).combine q Prod.mk
  refine (p.run r).weaken fun _ => ?_
  linarith only [Nat.mul_le_mul_left k (Nat.le_self_pow (by decide : 2 ≠ 0) n)]

end TrainingPath

private theorem rank_menu (u : Ω → Word n × Finset (Word n)) {a b c : ℕ}
    (hu : Decision _ S u (fun _ => a)) (hb : ∀ t, (insert (u t).1 (u t).2).card ≤ b)
    (f : Ω → Word n → Word n → ℝ) (hf : ∀ x y, Scalar S c (fun t => f t x y)) :
    Decision _ S (fun t => (u t, minimize (f t (u t).1) (u t).1 (u t).2))
      (fun _ => a + b * (c + 2)) := by
  refine hu.follow (d := fun _ => b * (c + 2)) fun w => ?_
  let P := fun t => u t = w
  have he (t : Subtype P) : u t.val = w := t.property
  simp_rw [he]
  let s := insert w.1 w.2
  by_cases hs : s.card ≤ b
  · obtain ⟨_, p, hp⟩ := tabulate (fun y : s => fun t => f t w.1 y.val) (fun _ => hf _ _)
    have q := min_image (fun t => f t w.1) (Finset.insert_nonempty w.1 w.2)
      (fun i hi => hp ⟨i, hi⟩)
    refine (((p.segment.run q).map (Prod.mk w)).under P).weaken fun _ => ?_
    rw [Fintype.card_coe]
    exact (le_of_eq (show s.card * c + 2 * s.card = s.card * (c + 2) by ring)).trans
      (Nat.mul_le_mul_right _ hs)
  · refine .ret (w, w.1) fun t => (hs ?_).elim
    have h := hb t.val
    rw [he t] at h
    exact h

private def two_paths (A : Design m n) (v : Vec m) (s : ℝ) (J : ℕ) :=
  (rounded (Training.path A v s 0.65 (8 * J + 16)).1,
    Training.words A v s 1 (6 * J + 8) ∪ Training.words A v s 0.65 (8 * J + 16))

private theorem two_paths_card (A : Design m n) (v : Vec m) (s : ℝ) (J : ℕ) :
    (insert (two_paths A v s J).1 (two_paths A v s J).2).card ≤ 14 * J + 26 := by
  have h (w : ℝ) (k : ℕ) : (Training.words A v s w k).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have hu := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (h 1 (6 * J + 8)) (h 0.65 (8 * J + 16)))
  exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right hu 1).trans (by omega))

private def menuOps (n J : ℕ) :=
  (16 + 8 * (J + (4 * J + 80)) + 12 * (14 * J + 24)) * n ^ 2 +
    (14 * J + 26) * (5 * n ^ 2 + 2)

private theorem menu_program (hn : 3 ≤ n) (hm : m ≤ n) {A : Ω → Design m n} {v : Ω → Vec m}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v) (s : ℝ) (J : ℕ) :
    Decision _ S (fun t => Training.menu (A t) (v t) s J) (fun _ => menuOps n J) := by
  have p := words_program hn hm ha hv s 1 (6 * J + 8)
  have q := words_program hn hm ha hv s 0.65 (8 * J + 16)
  have r := p.combine q fun x y => (y.1, x.2 ∪ y.2)
  have ranked := rank_menu (fun t => two_paths (A t) (v t) s J) r
    (fun _ => two_paths_card _ _ _ _) (fun t _ => leastSquares (A t) (v t))
    (fun _ y => score_word hm ha hv y)
  let L := min J ⌈s ^ (1 / 4 : ℝ)⌉₊
  have out := ranked.bind (fun u t =>
      (u.1.1, insert (candidate (A t) (v t) u.2 L (4 * J + 80)) u.1.2))
    (fun u => (candidate_program hm (by omega) ha hv u.2 L (4 * J + 80)).map
      fun y => (u.1.1, insert y u.1.2))
  refine out.weaken fun _ => ?_
  unfold menuOps
  have h : L ≤ J := min_le_left _ _
  linarith only [Nat.mul_le_mul_right (n ^ 2) h, Nat.le_self_pow (by decide : 2 ≠ 0) n]

private theorem training_data (hm : m ≤ n) (s : ℝ) :
    ∃ T, Program (inputs n) (2 * n ^ 2) T ∧
      Entries T (fun z => Matrix.of (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i)))) ∧
      Coords T (fun z => scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))) := by
  obtain ⟨T, q, hq⟩ := matrix (k := 1) (fun z : Observation n =>
    Matrix.of (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i))))
    fun i j => (Known.const _ (√(m : ℝ))⁻¹).read.mul ((channel n) _ j).read
  obtain ⟨_, r, hr⟩ := tabulate (k := 1) (fun i : Fin m => fun z : Observation n =>
    scaledData s (fun l : Fin m => z.2 (Fin.castLE hm l)) i)
    fun i => (Known.const T (√s)⁻¹).read.mul (((data n) _).mono q.incl).read
  refine ⟨_, (q.seq r).weaken ?_, hq.mono r.incl, hr⟩
  simp only [Fintype.card_fin, Nat.mul_one]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]

private theorem validation_score (hn : 3 ≤ n) {S : Bank (Observation n)}
    (ha : Entries S (fun z => Matrix.of (physical ρ z.1))) (hv : Coords S (fun z => z.2))
    (m : ℕ) (x y : Word n) :
    Scalar S (4 * n ^ 2) (fun z => Validation.score m ρ z x y) := by
  obtain ⟨T, p, hp⟩ := residual le_rfl (A := fun z => physical ρ z.1)
    (u := fun _ => symbols y) ha hv (fun _ => Known.const _ _)
  have he : Coords T (fun z => z.2 - signal ρ z.1 y) := by
    simp only [← predict_physical]
    exact hp
  let I := Finset.univ.filter (fun i : Fin n => m ≤ i.val)
  let e := fun i (z : Observation n) => z.2 i - signal ρ z.1 y i
  have q := dot e e he he I
  let b := if y = x then 0 else 2 * (1 + ρ) / √(n - m : ℕ)
  obtain ⟨_, r, hr⟩ := (q.mul (Known.const T ((n - m : ℕ) : ℝ)⁻¹).read).add
    (Known.const T b).read
  have hi : I.card ≤ n := by simpa using Finset.card_le_univ I
  refine ⟨_, (p.seq r).weaken ?_, ?_⟩
  · have : 2 * n + 2 ≤ n ^ 2 := by nlinarith
    omega
  · simp only [Validation.score, sq, div_eq_mul_inv]
    simp only [b, div_eq_mul_inv] at hr
    exact hr

theorem heldOut_program (hn : 3 ≤ n) (hm : m ≤ n) (ρ : ℝ) :
    let J := 1 + Nat.clog 2 (Nat.clog 2 n)
    Decision _ (inputs n) (Training.heldOut hm ρ) (fun _ => trainUnits J * n ^ 2) := by
  intro J
  let s := ρ * m / n
  obtain ⟨_, p, ha, hv⟩ := training_data hm s
  obtain ⟨_, q, hq⟩ := physical_program n ρ
  obtain ⟨T, r, hr⟩ := q.enlarge p.incl
  have base := p.seq r
  have menu : Decision _ T (Training.train hm ρ) (fun _ => menuOps n J) :=
    menu_program hn hm (ha.mono r.incl) (hv.mono r.incl) s J
  have hc (z) : (insert (Training.train hm ρ z).1 (Training.train hm ρ z).2).card ≤
      14 * J + 26 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Training.menu_card _ _ _ _) 1)
  have ranked := rank_menu _ menu hc (Validation.score m ρ)
    (validation_score hn (hq.mono hr) ((data n).mono base.incl) m)
  refine (base.segment.run (ranked.map Prod.snd)).weaken fun _ => ?_
  have h : 4 ≤ n ^ 2 := by nlinarith
  unfold menuOps trainUnits
  linarith only [Nat.mul_le_mul_left (14 * J + 26) h, Nat.zero_le (n ^ 2)]

theorem bitFirst_program (hn : 3 ≤ n) (hρ : 0 < ρ) :
    Decision _ (inputs n) (bitFirst n ρ) (fun _ => frontOps n ρ) := by
  have hn' : 1 < n := by omega
  unfold bitFirst
  by_cases hl : ρ ≤ (Nat.clog 2 n : ℝ) / 8
  · simp only [frontOps, hl, hn', and_self, ↓reduceIte]
    exact heldOut_program hn (trainingRows_le n) ρ
  simp only [ite_eq_right hl]
  split
  · exact local_program hn' (lt_of_not_ge hl) (by assumption) (fun _ => true)
  · exact (probe_program hn' hρ (fun _ => true)).map Prod.fst

end MimoAllSNR.Complexity.Circuit
