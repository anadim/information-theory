import DeletionCapacity.Structural.CutCost
import DeletionCapacity.Structural.FiniteRankBridge

/-! # Finite cylinder prices, uniform backgrounds and a renewal comparison -/

namespace DeletionCapacity.Structural

open BDCFormal Finset Information Real Trace WordSeries

noncomputable section
set_option autoImplicit false

namespace Trace

variable {q : DeletionRate} {μ : StationaryLaw}

def hit (q : DeletionRate) (u x : Word) := E q x (fun y => if y = u then 1 else 0)

theorem hit_nonneg (q : DeletionRate) (u : Word) : 0 ≤ hit q u :=
  fun x => sum_nonneg fun _ _ => mul_nonneg ((W q x).nonneg _) (by dsimp; split <;> norm_num)

theorem hit_val (q : DeletionRate) (x : Word) (u : Output x.length) :
    hit q u.val x = (W q x).mass u := by
  simp [hit, E, Subtype.val_inj, mul_ite]

theorem E_prefix (q : DeletionRate) (x u : Word) :
    E q x (fun y => if u <+: y then 1 else 0) = q.tracePrefix u x := by
  induction x generalizing u with
  | nil => cases u <;> simp
  | cons b x ih =>
    cases u with
    | nil => simp
    | cons a u =>
      rw [E_cons, q.tracePrefix_cons, ih]
      by_cases h : a = b <;> simp [List.cons_prefix_cons, h, ih]

theorem hit_le (q : DeletionRate) (u x : Word) : hit q u x ≤ q.tracePrefix u x := by
  rw [← E_prefix]
  apply E_mono
  intro y
  by_cases h : y = u
  · simp [h]
  · simp only [ite_eq_right h]; split <;> norm_num

theorem hit_nil (q : DeletionRate) (x : Word) : hit q [] x = q.d ^ x.length := by
  induction x with
  | nil => simp [hit]
  | cons a x ih =>
    unfold hit at *
    simp only [E_cons, ih, List.cons_ne_nil, ↓reduceIte, E_const, mul_zero, add_zero,
      List.length_cons, pow_succ']

theorem hit_cons (q : DeletionRate) (u x : Word) (a b : Bool) :
    hit q (a :: u) (b :: x) =
      q.d*hit q (a :: u) x + if a=b then q.s*hit q u x else 0 := by
  unfold hit
  rw [E_cons]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

def wait (q : DeletionRate) (x : Word) := q.d ^ x.length

theorem hit_eq (q : DeletionRate) (u : Word) : hit q u = q.selector u ⋆ₛ wait q := by
  funext x
  induction x generalizing u with
  | nil => cases u <;> simp [hit, wait]
  | cons b x ih =>
    cases u with
    | nil => rw [hit_nil, q.selector_empty, unit_concat]; rfl
    | cons a u =>
      have ht : tail b (q.selector (a :: u)) = q.d • q.selector (a :: u) +
          if a=b then q.s • q.selector u else 0 := by
        funext z
        by_cases h : a=b <;> simp [tail, q.selector_cons, h]
      rw [hit_cons, concat_cons, q.selector_cons_nil, zero_mul, zero_add, ht, add_concat,
        smul_concat, ih, ih]
      by_cases h : a=b <;> simp [h, smul_concat]

theorem hit_join (q : DeletionRate) (u v : Word) :
    q.selector u ⋆ₛ hit q v = hit q (u ++ v) := by
  rw [hit_eq, hit_eq, q.selector_append, concat_assoc]

theorem wait_letter (q : DeletionRate) (c : Bool) :
    q.s • (wait q ⋆ₛ WordSeries.single [c]) = q.selector [c] := by
  have he : q.gapKernel [] = q.s • wait q := by
    funext x; simp [DeletionRate.gapKernel, wait, subseq, embeddings]
  simpa only [he, smul_concat, List.length_nil, pow_zero, one_smul, List.nil_append] using
    q.gapKernel_letter [] c

theorem hit_letter (q : DeletionRate) (u : Word) (c : Bool) :
    q.s • (hit q u ⋆ₛ WordSeries.single [c]) = q.selector (u ++ [c]) := by
  rw [hit_eq, concat_assoc, ← concat_smul, wait_letter, q.selector_append]

/-- Renewal occupation formula, including the plateau at count zero. -/
theorem hit_mass (q : DeletionRate) (μ : StationaryLaw) (u : Word) :
    HasMass μ (hit q u) (q.survivor μ u / q.s) := by
  have hm (c : Bool) := (q.selector_mass μ (u ++ [c]))
  have h := (hm false).add (hm true)
  rw [← hit_letter, ← hit_letter, ← smul_add, ← concat_add, ← D_letters,
    (q.survivor μ).right] at h
  have he := h.smul q.s⁻¹
  rw [inv_smul_smul₀ q.s_pos.ne', hasMass_D_right, ← div_eq_inv_mul] at he
  exact he

theorem hit_total (q : DeletionRate) (μ : StationaryLaw) (u : Word) (M : ℕ) :
    ∑ i ∈ range M, μ.mean i (hit q u) ≤ q.survivor μ u / q.s := by
  have h : HasSum (fun n => μ.mean n (hit q u)) _ := hit_mass q μ u
  exact (h.summable.sum_le_tsum _ (fun i _ => μ.mean_nonneg i
    (hit_nonneg q u))).trans_eq h.tsum_eq

theorem E_sum {α : Type} (q : DeletionRate) (x : Word) (s : Finset α) (f : α → Word → ℝ) :
    E q x (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, E q x (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem E_gaps (q : DeletionRate) (x : Word) {M : ℕ} (hx : x.length < M) (f : Word → ℝ) :
    E q x f = ∑ u ∈ gaps M, hit q u x * f u := by
  simp only [hit, E, sum_mul, mul_assoc]
  rw [sum_comm (s := gaps M)]
  apply sum_congr rfl
  intro y _
  have hy : y.val ∈ gaps M := mem_gaps.mpr (y.property.trans_lt hx)
  simp [ite_mul, mul_ite, hy]

theorem E_snoc (q : DeletionRate) (x : Word) (a : Bool) (f : Word → ℝ) :
    E q (x ++ [a]) f = q.d * E q x f + q.s * E q x (fun y => f (y ++ [a])) := by
  rw [E_append]
  simp only [E_cons, E_nil, List.append_nil, E_add, E_mul]

theorem E_append_ignore (q : DeletionRate) (x y : Word) (f : Word → ℝ)
    (h : ∀ u v : Word, f u ≤ f (u ++ v)) :
    E q x f ≤ E q (x ++ y) f := by
  rw [E_append]
  apply E_mono
  intro a
  exact (E_const q y (f a)).symm.trans_le (E_mono q _ fun v => h a v)

theorem mean_fn (μ : StationaryLaw) (n : ℕ) (f : Word → ℝ) :
    μ.mean n f = ∑ x, (μ.block n).mass x * f (List.ofFn x) :=
  (sum_words_fn n (fun x => μ x * f x)).symm

theorem avg_const (μ : StationaryLaw) (n : ℕ) (a : ℝ) :
    μ.mean n (fun _ => a) = a := by rw [StationaryLaw.mean_apply, ← sum_mul, μ.total, one_mul]

theorem avg_add (μ : StationaryLaw) (n : ℕ) (f g : Word → ℝ) :
    μ.mean n (fun x => f x + g x) = μ.mean n f + μ.mean n g := map_add _ f g

theorem avg_sub (μ : StationaryLaw) (n : ℕ) (f g : Word → ℝ) :
    μ.mean n (fun x => f x - g x) = μ.mean n f - μ.mean n g := map_sub _ f g

theorem avg_mul (μ : StationaryLaw) (n : ℕ) (a : ℝ) (f : Word → ℝ) :
    μ.mean n (fun x => a*f x) = a*μ.mean n f := map_smul _ a f

theorem avg_sum {α : Type} (μ : StationaryLaw) (n : ℕ) (s : Finset α) (f : α → Word → ℝ) :
    μ.mean n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.mean n (f i) := by
  simp only [StationaryLaw.mean_apply, mul_sum]; rw [sum_comm]

theorem avg_mono (μ : StationaryLaw) (n : ℕ) {f g : Word → ℝ}
    (h : ∀ x : Word, x.length = n → f x ≤ g x) : μ.mean n f ≤ μ.mean n g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (mem_words.mp hx)) (μ.nonneg x)

theorem avg_congr (μ : StationaryLaw) (n : ℕ) {f g : Word → ℝ}
    (h : ∀ x : Word, x.length = n → f x = g x) : μ.mean n f = μ.mean n g :=
  sum_congr rfl fun x hx => congrArg (μ x * ·) (h x (mem_words.mp hx))

theorem mean_take (μ : StationaryLaw) {n m : ℕ} (h : n ≤ m) (f : Word → ℝ) :
    μ.mean m (fun x => f (x.take n)) = μ.mean n f :=
  Alignment.Budget.mean_strip μ false h f

theorem mean_drop (μ : StationaryLaw) (n m : ℕ) (f : Word → ℝ) :
    μ.mean (n+m) (fun x => f (x.drop n)) = μ.mean m f := by
  rw [StationaryLaw.mean_apply, sum_words_add, sum_comm, StationaryLaw.mean_apply]
  apply sum_congr rfl
  intro y _
  have e (x : Word) (hx : x ∈ words n) : (x ++ y).drop n = y :=
    by rw [← mem_words.mp hx, List.drop_left]
  rw [← μ.sum_prefix n y, sum_mul]
  exact sum_congr rfl fun x hx => by rw [e x hx]

def boundary (μ : StationaryLaw) (n m : ℕ) (f : Word → Word → ℝ) :=
  ∑ x ∈ words n, ∑ y ∈ words m, μ (x ++ y) * f x y

theorem boundary_eq (μ : StationaryLaw) (n m : ℕ) (f : Word → Word → ℝ) :
    μ.mean (n+m) (fun w => f (w.take n) (w.drop n)) = boundary μ n m f := by
  rw [StationaryLaw.mean_apply, sum_words_add]
  apply sum_congr rfl
  intro x hx
  simp only [← mem_words.mp hx, List.take_left, List.drop_left]

theorem boundary_prefix (μ : StationaryLaw) (n m i : ℕ) (hi : i ≤ m)
    (f : Word → Word → ℝ) :
    boundary μ n m (fun x y => f x (y.take i)) = boundary μ n i f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply sum_congr rfl
  intro x _
  rw [sum_words_add]
  apply sum_congr rfl
  intro y hy
  have e (z : Word) : (y ++ z).take i = y := by rw [← mem_words.mp hy, List.take_left]
  simp only [e, ← List.append_assoc, ← sum_mul, μ.sum_suffix]

theorem boundary_nn (μ : StationaryLaw) (n m : ℕ) {f : Word → Word → ℝ}
    (h : ∀ x y, 0 ≤ f x y) : 0 ≤ boundary μ n m f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (μ.nonneg _) (h _ _)

theorem boundary_left (μ : StationaryLaw) (n m : ℕ) (f : Word → ℝ) :
    boundary μ n m (fun x _ => f x) = μ.mean n f := by
  simp only [boundary, ← sum_mul, μ.sum_suffix, StationaryLaw.mean_apply]

theorem boundary_rect {A B : Series} (hA : 0 ≤ A) (hB : 0 ≤ B) (μ : StationaryLaw)
    (M N : ℕ) :
    ∑ i ∈ range M, ∑ j ∈ range N, boundary μ i j (fun x y => A x * B y) ≤
      ∑ k ∈ range (M+N), μ.mean k (A ⋆ₛ B) := by
  let F := fun i j => boundary μ i j (fun x y => A x * B y)
  have hn (i j) : 0 ≤ F i j := boundary_nn _ _ _ fun x y => mul_nonneg (hA x) (hB y)
  simp_rw [mean_concat]
  change ∑ i ∈ range M, ∑ j ∈ range N, F i j ≤
    ∑ k ∈ range (M+N), ∑ i ∈ range (k+1), F i (k-i)
  rw [← sum_product' _ _ F, ← sum_sigma _ (fun k => range (k+1)) (fun p => F p.2 (p.1-p.2))]
  refine sum_le_sum_of_injOn (fun p => ⟨p.1+p.2,p.1⟩) ?_ ?_ ?_ (fun _ _ _ => hn ..)
  · intro p _ r _ h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    simp only at h₁ h₂
    exact Prod.ext h₂ (by omega)
  · intro z hz
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hz
    simp only [mem_product, mem_range] at hij
    simp only [mem_sigma, mem_range]; omega
  · intro p _
    simp

theorem prefix_charge {A : Series} (hA : 0 ≤ A) (q : DeletionRate)
    (μ : StationaryLaw) (M n : ℕ) (v : Word) :
    ∑ i ∈ range M, boundary μ i n (fun x y => A x * q.tracePrefix v y) ≤
      ∑ k ∈ range (M+(n+1)), μ.mean k (A ⋆ₛ q.selector v) := by
  refine le_trans ?_ (boundary_rect hA (q.selector_nonneg v) μ M (n+1))
  apply sum_le_sum
  intro i _
  have e (j : ℕ) (hj : j ∈ range (n+1)) := boundary_prefix μ i n j
    (Nat.le_of_lt_succ (mem_range.mp hj)) (fun x y => A x * q.selector v y)
  rw [← sum_congr rfl e]
  simp only [boundary]
  rw [sum_comm (s := range _)]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s := range _)]
  apply sum_le_sum
  intro y hy
  simp only [DeletionRate.tracePrefix, mem_words.mp hy, mul_sum, le_refl]

theorem E_nonneg (q : DeletionRate) (x : Word) {f : Word → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ E q x f := by simpa using E_mono q x (f := fun _ => 0) h

theorem E_sub (q : DeletionRate) (x : Word) (f g : Word → ℝ) :
    E q x (fun y => f y - g y) = E q x f - E q x g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_div (q : DeletionRate) (x : Word) (a : ℝ) (f : Word → ℝ) :
    E q x (fun y => f y / a) = E q x f / a := by simp only [E, ← mul_div_assoc, sum_div]

theorem E_congr (q : DeletionRate) (x : Word) {f g : Word → ℝ}
    (h : ∀ y : Word, y.length ≤ x.length → f y = g y) : E q x f = E q x g :=
  sum_congr rfl fun y _ => congrArg (_ * ·) (h y.val y.property)

theorem mass_le {A : Series} (h : 0 ≤ A) {a : ℝ} (ha : HasMass μ A a) (n : ℕ) :
    ∑ i ∈ range n, μ.mean i A ≤ a := by
  unfold HasMass at ha
  exact (ha.summable.sum_le_tsum _ (fun i _ => μ.mean_nonneg i h)).trans_eq ha.tsum_eq

theorem geom {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    ∑ i ∈ range n, a^i ≤ (1-a)⁻¹ :=
  ((summable_geometric_of_lt_one ha ha').sum_le_tsum _ (fun _ _ =>
    pow_nonneg ha _)).trans_eq (tsum_geometric_of_lt_one ha ha')

theorem concat_mono {A B D : Series} (h : 0 ≤ A) (e : B ≤ D) : A ⋆ₛ B ≤ A ⋆ₛ D :=
  fun _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (e _) (h _)

theorem avg_price_lower (hμ : Optimal q μ) (n : ℕ) :
    n * C q - fee n ≤ μ.mean n (score q (q.survivor μ)) := by
  let P := q.survivor μ
  let V := (μ.block n).mix (row q)
  obtain ⟨_,_,h⟩ := hμ.survivor_log_bound
  have hh : ∑ y : Output n, exp (- -log (P y.val)) ≤ exp (log (1+n)) := by
    simp only [neg_neg, show ∀ y, exp (log (P y)) = P y from fun y => exp_log (h y).1]
    rw [sum_output _ P.mass, exp_log (by positivity)]
    simp [StationaryLaw.total, add_comm]
  have he := kraft V (fun y => -log (P y.val)) hh
  rw [show V = (μ.block n).mix (row q) from rfl,
    Law.mix_expectation (μ.block n) (row q) (fun y => -log (P y.val))] at he
  have hi := μ.block_lower q n
  rw [show μ.infoRate q = C q from hμ] at hi
  refine le_trans (sub_le_sub hi le_rfl) ?_
  change (V.entropy - ∑ x, (μ.block n).mass x * (row q x).entropy) / log 2 -
    log (1+n) / log 2 ≤ μ.mean n (fun x => E q x (price P) - H q x / log 2)
  rw [mean_fn]
  simp only [E_fn, H_fn, price, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib,
    ← sub_div, div_le_div_iff_of_pos_right log_two]
  linarith

end Trace

namespace Renewal

open Filter Topology

variable {q : DeletionRate} {μ : StationaryLaw}

def odds (P : StationaryLaw) (u v : Word) := √(P u * P v / P (u ++ v))

def peak (P : StationaryLaw) (u v : Word) :=
  (range (v.length+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun i => odds P u (v.take i))

def inc (P : StationaryLaw) (u v : Word) :=
  peak P u v - peak P u v.dropLast

theorem peak_ge (P : StationaryLaw) (u v : Word) : odds P u v ≤ peak P u v := by
  simpa only [List.take_length, peak] using le_sup' (s := range (v.length+1))
    (fun i => odds P u (v.take i)) (mem_range.mpr (Nat.lt_succ_self v.length))

theorem peak_nil {P : StationaryLaw} (hp : ∀ y, 0 < P y) (u : Word) :
    peak P u [] = 1 := by
  simp [peak, odds, StationaryLaw.empty, (hp u).ne']

theorem peak_snoc (P : StationaryLaw) (u v : Word) (b : Bool) :
    peak P u (v ++ [b]) = max (peak P u v) (odds P u (v ++ [b])) := by
  have e (i : ℕ) (hi : i ∈ range (v.length+1)) :
      (v ++ [b]).take i = v.take i :=
    List.take_append_of_le_length (Nat.le_of_lt_succ (mem_range.mp hi))
  apply le_antisymm
  · apply sup'_le
    intro i hi
    rcases lt_or_ge i (v.length+1) with h | h
    · rw [e i (mem_range.mpr h)]
      exact (le_sup' (s := range (v.length+1)) (fun i => odds P u (v.take i))
        (mem_range.mpr h)).trans (le_max_left ..)
    rw [List.take_of_length_le (by simpa using h)]
    exact le_max_right ..
  · refine max_le ?_ (peak_ge ..)
    apply sup'_le
    intro i hi
    rw [← e i hi]
    exact le_sup' (s := range ((v ++ [b]).length+1)) (fun i => odds P u ((v ++ [b]).take i))
      (mem_range.mpr (by simp; have h := mem_range.mp hi; omega))

theorem peak_one {P : StationaryLaw} (hp : ∀ y, 0 < P y) (u v : Word) :
    1 ≤ peak P u v := by
  induction v using List.reverseRecOn with
  | nil => exact (peak_nil hp u).ge
  | append_singleton v b ih => rw [peak_snoc]; exact ih.trans (le_max_left ..)

theorem inc_nn (P : StationaryLaw) (u v : Word) : 0 ≤ inc P u v := by
  induction v using List.reverseRecOn with
  | nil => simp [inc]
  | append_singleton v b _ =>
    rw [inc, List.dropLast_concat, peak_snoc]; exact sub_nonneg.mpr (le_max_left ..)

theorem prefix_sum (f : Word → ℝ) (y : Word) {n : ℕ} (h : y.length ≤ n) :
    ∑ v ∈ gaps (n+1), (if v <+: y then (1:ℝ) else 0) * (f v - f v.dropLast) =
      f y - f [] := by
  rw [sum_gaps, sum_range_succ']
  have e (i : ℕ) : (∑ v ∈ words (i+1),
      (if v <+: y then (1:ℝ) else 0) * (f v - f v.dropLast)) =
        f (y.take (i+1)) - f (y.take i) := by
    by_cases hi : i < y.length
    · rw [sum_eq_single_of_mem (y.take (i+1))
        (mem_words.mpr (List.length_take_of_le hi)), ite_eq_left (List.take_prefix ..), one_mul,
        List.take_succ_eq_append_getElem hi, List.dropLast_concat]
      intro v hv hne
      have h' : ¬ v <+: y := fun hp => hne ((List.prefix_iff_eq_take.mp hp).trans
        (by rw [mem_words.mp hv]))
      rw [ite_eq_right h', zero_mul]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), sub_self]
      apply sum_eq_zero
      intro v hv
      have h' : ¬ v <+: y := fun hp => by have := hp.length_le; rw [mem_words.mp hv] at this; omega
      rw [ite_eq_right h', zero_mul]
  simp only [e, sum_range_sub (fun i => f (y.take i)), List.take_of_length_le h,
    List.take_zero, show words 0 = {[]} from rfl, sum_singleton, List.dropLast_nil, sub_self,
    mul_zero, add_zero]

theorem peak_price {P : StationaryLaw} (hp : ∀ y, 0 < P y) (u : Word) (n : ℕ) :
    ∑ v ∈ gaps (n+1), P (u ++ v) * inc P u v ≤ P u := by
  let r := fun v => (peak P u v)⁻¹
  have e (v : Word) : P (u ++ v) * inc P u v ≤ P u * (P v * (r v.dropLast - r v)) := by
    induction v using List.reverseRecOn with
    | nil => simp [inc]
    | append_singleton v b _ =>
      simp only [inc, r, List.dropLast_concat, peak_snoc]
      rcases le_total (odds P u (v ++ [b])) (peak P u v) with h|h
      · rw [max_eq_left h]; simp
      rw [max_eq_right h]
      have h₀ := zero_lt_one.trans_le (peak_one hp u v)
      have h₁ := h₀.trans_le h
      have es : P u * P (v ++ [b]) =
          P (u ++ (v ++ [b])) * odds P u (v ++ [b]) ^ 2 := by
        rw [odds, sq_sqrt (div_nonneg (mul_nonneg (hp _).le (hp _).le) (hp _).le),
          mul_div_cancel₀ _ (hp _).ne']
      rw [← mul_assoc, es, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hp _).le
      field_simp
      nlinarith [sq_nonneg (odds P u (v ++ [b]) - peak P u v)]
  refine (sum_le_sum (s := gaps (n+1)) fun v _ => e v).trans ?_
  rw [← mul_sum]
  apply mul_le_of_le_one_right (hp u).le
  have ht (k : ℕ) : ∑ v ∈ words (k+1), P v * (r v.dropLast - r v) =
      P.mean k r - P.mean (k+1) r := by
    rw [← P.mean_snoc k (f := fun v => r v.dropLast) (g := r)
      (fun x b => by rw [List.dropLast_concat]), ← avg_sub]
    rfl
  rw [sum_gaps, sum_range_succ']
  simp only [ht, sum_range_sub' (fun k => P.mean k r), show words 0 = {[]} from rfl,
    sum_singleton, List.dropLast_nil, sub_self, mul_zero, add_zero, StationaryLaw.mean_zero]
  have hr : r [] = 1 := by simp [r, peak_nil hp]
  rw [hr]
  exact sub_le_self _ (P.mean_nonneg _ fun v => inv_nonneg.mpr
    (zero_le_one.trans (peak_one hp _ _)))

theorem peak_E (q : DeletionRate) {P : StationaryLaw} (hp : ∀ y, 0 < P y)
    (u y : Word) (n : ℕ) (hy : y.length ≤ n) :
    E q y (peak P u) = 1 + ∑ v ∈ gaps (n+1), q.tracePrefix v y * inc P u v := by
  have hh : E q y (fun z => ∑ v ∈ gaps (n+1),
      (if v <+: z then (1:ℝ) else 0) * inc P u v) =
        E q y (fun z => peak P u z - peak P u []) := by
    apply E_congr
    exact fun z hz => prefix_sum (peak P u) z (hz.trans hy)
  rw [E_sum q y _ (fun v z => (if v <+: z then (1:ℝ) else 0)*inc P u v), E_sub,
    E_const, peak_nil hp] at hh
  have e (v : Word) : E q y (fun z => (if v <+: z then (1:ℝ) else 0)*inc P u v) =
      q.tracePrefix v y * inc P u v := by
    rw [← E_prefix]; simp only [E, sum_mul, mul_assoc]
  simp only [e] at hh
  linarith

def lag (q : DeletionRate) (a : ℝ) (u : Word) := q.selector u ⋆ₛ (fun x => a ^ x.length)

theorem lag_nn {a : ℝ} (ha : 0 ≤ a) (q : DeletionRate) (u : Word) : 0 ≤ lag q a u :=
  concat_nonneg (q.selector_nonneg u) fun x => pow_nonneg ha x.length

theorem root (q : DeletionRate) : 0 < √q.d ∧ √q.d < 1 :=
  ⟨sqrt_pos.mpr q.pos, (sqrt_lt' zero_lt_one).mpr (by simpa using q.lt_one)⟩

theorem lag_split (q : DeletionRate) (u x : Word) {t : ℝ} (ht : 0 ≤ t) :
    hit q u x * √t ≤ lag q (√q.d) u x + lag q (√q.d*q.d) u x * t := by
  rw [hit_eq]
  simp only [lag, concat, sum_mul, ← sum_add_distrib, wait, mul_assoc]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (q.selector_nonneg ..)
  let k := (x.drop i).length
  have e : (√q.d ^ k)^2 = q.d ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt q.pos.le]
  have hl : √q.d ^ k * √t ≤ 1 + q.d ^ k * t := by
    have hh := sq_nonneg (√q.d ^ k * √t - 1)
    rw [sub_sq, mul_pow, e, sq_sqrt ht] at hh
    nlinarith [mul_nonneg (pow_nonneg q.pos.le k) ht]
  rw [mul_pow]
  simpa only [← mul_assoc, ← sq, e, mul_add, mul_one, k] using
    mul_le_mul_of_nonneg_left hl (pow_nonneg (root q).1.le k)

theorem selector_sum (q : DeletionRate) (x : Word) {M : ℕ} (hx : x.length < M) :
    ∑ u ∈ gaps M, q.selector u x ≤ 1 := by
  have hh := E_gaps q x hx (fun _ => 1)
  simp only [E_const, mul_one] at hh
  refine le_trans ?_ hh.ge
  apply sum_le_sum
  intro u _
  rw [hit_eq, concat]
  refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (q.selector_nonneg _ _)
    (pow_nonneg q.pos.le _)) (mem_range.mpr (Nat.lt_succ_self x.length)))
  simp

def scale (q : DeletionRate) := (1 - √q.d)⁻¹

theorem scale_nn (q : DeletionRate) : 0 ≤ scale q :=
  inv_nonneg.mpr (sub_nonneg.mpr (root q).2.le)

theorem lag_sum (q : DeletionRate) (x : Word) {M : ℕ} (hx : x.length < M)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ √q.d) :
    ∑ u ∈ gaps M, lag q a u x ≤ scale q := by
  simp only [lag, concat]
  rw [sum_comm]
  refine le_trans ?_ (geom (root q).1.le (root q).2 (x.length+1))
  conv_rhs => rw [← sum_range_reflect]
  apply sum_le_sum
  intro i _
  rw [← sum_mul, List.length_drop, Nat.add_sub_cancel]
  have hh := selector_sum q (x.take i) ((List.take_prefix i x).length_le.trans_lt hx)
  exact (mul_le_of_le_one_left (pow_nonneg ha _) hh).trans (pow_le_pow_left₀ ha ha' _)

theorem lag_next (q : DeletionRate) (u v : Word) (hv : v ≠ []) :
    lag q (√q.d*q.d) u ⋆ₛ q.selector v ≤ scale q • q.selector (u ++ v) := by
  rw [lag, concat_assoc, q.selector_append, ← concat_smul]
  apply concat_mono (q.selector_nonneg _)
  intro x
  simp only [concat, Pi.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (geom (root q).1.le (root q).2 (x.length+1))
    (q.selector_nonneg v x))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [List.length_take_of_le hl, mul_pow, mul_assoc]
  have hh := q.selector_dominates v hv i x
  rw [Pi.smul_apply, smul_eq_mul, Dpow_concat, ite_eq_left hl] at hh
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg (root q).1.le _)

theorem lag_prefix (q : DeletionRate) (μ : StationaryLaw) (M n : ℕ) (u v : Word) (hv : v ≠ []) :
    ∑ i ∈ range M, boundary μ i n
      (fun x y => lag q (√q.d*q.d) u x * q.tracePrefix v y) ≤ scale q * q.survivor μ (u++v) := by
  have h := (q.selector_mass μ (u++v)).smul (scale q)
  refine (prefix_charge (lag_nn (mul_nonneg (root q).1.le q.pos.le) q u) q μ M n v).trans ?_
  refine le_trans ?_ (mass_le (fun x => mul_nonneg (scale_nn q) (q.selector_nonneg _ x))
    h (M+(n+1)))
  exact sum_le_sum fun _ _ => avg_mono _ _ fun x _ => lag_next q u v hv x

def sweep (μ : StationaryLaw) (M n : ℕ) (f : Word → Word → ℝ) :=
  ∑ i ∈ range M, boundary μ i n f

theorem sweep_mono (μ : StationaryLaw) (M n : ℕ) {f g : Word → Word → ℝ}
    (h : ∀ x y : Word, x.length < M → y.length = n → f x y ≤ g x y) :
    sweep μ M n f ≤ sweep μ M n g := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro x hx
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (h x y ((mem_words.mp hx).trans_lt (mem_range.mp hi)) (mem_words.mp hy)) (μ.nonneg _)

theorem sweep_add (μ : StationaryLaw) (M n : ℕ) (f g : Word → Word → ℝ) :
    sweep μ M n (fun x y => f x y + g x y) = sweep μ M n f + sweep μ M n g := by
  simp only [sweep, boundary, mul_add, sum_add_distrib]

theorem sweep_mul (μ : StationaryLaw) (M n : ℕ) (a : ℝ) (f : Word → Word → ℝ) :
    sweep μ M n (fun x y => a*f x y) = a*sweep μ M n f := by
  simp only [sweep, boundary, mul_sum, mul_left_comm a]

theorem sweep_const (μ : StationaryLaw) (M n : ℕ) (a : ℝ) :
    sweep μ M n (fun _ _ => a) = M*a := by
  simp only [sweep, boundary_left μ _ n (fun _ => a), avg_const, sum_const, card_range,
    nsmul_eq_mul]

theorem sweep_sum {α : Type} (μ : StationaryLaw) (M n : ℕ) (s : Finset α)
    (f : α → Word → Word → ℝ) :
    sweep μ M n (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, sweep μ M n (f i) := by
  simp only [sweep, boundary, mul_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun x _ => sum_comm

def fund (q : DeletionRate) (P : StationaryLaw) (x y : Word) :=
  E q x fun u => E q y fun v => √(peak P u v)

theorem fund_nn (q : DeletionRate) (P : StationaryLaw) (x y : Word) : 0 ≤ fund q P x y :=
  E_nonneg q x fun _ => E_nonneg q y fun _ => sqrt_nonneg _

theorem fund_le (q : DeletionRate) {P : StationaryLaw} (hp : ∀ y, 0 < P y)
    (x y : Word) {M n : ℕ} (hx : x.length < M) (hy : y.length = n) :
    fund q P x y ≤ 2 * scale q + ∑ u ∈ gaps M, ∑ v ∈ gaps (n+1),
      inc P u v * (lag q (√q.d*q.d) u x * q.tracePrefix v y) := by
  rw [fund, E_gaps q x hx]
  have h (u) : hit q u x * E q y (fun v => √(peak P u v)) ≤
      lag q (√q.d) u x + lag q (√q.d*q.d) u x +
      ∑ v ∈ gaps (n+1), inc P u v * (lag q (√q.d*q.d) u x * q.tracePrefix v y) := by
    have he := E_mono q y fun v => lag_split q u x (zero_le_one.trans (peak_one hp u v))
    rw [E_mul, E_add, E_const, E_mul, peak_E _ hp _ _ n hy.le, mul_add, mul_one, mul_sum] at he
    refine he.trans_eq ?_
    rw [← add_assoc]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  refine (sum_le_sum (s := gaps M) fun u _ => h u).trans ?_
  rw [sum_add_distrib, sum_add_distrib, two_mul]
  exact add_le_add (add_le_add (lag_sum q x hx (root q).1.le le_rfl)
    (lag_sum q x hx (mul_nonneg (root q).1.le q.pos.le)
    (mul_le_of_le_one_right (root q).1.le q.lt_one.le))) le_rfl

theorem fund_bound (hμ : Optimal q μ) (M n : ℕ) :
    sweep μ M n (fund q (q.survivor μ)) ≤ M * (3*scale q) := by
  obtain ⟨_,_,h⟩ := hμ.survivor_log_bound
  let P := q.survivor μ
  have hp : ∀ u, 0 < P u := fun u => (h u).1
  let F (u v x y) := inc P u v * (lag q (√q.d*q.d) u x * q.tracePrefix v y)
  refine (sweep_mono μ M n fun x y => fund_le q hp x y).trans ?_
  rw [sweep_add, sweep_const, sweep_sum μ M n _ (fun u x y => ∑ v ∈ gaps (n+1), F u v x y)]
  have e (u v) : sweep μ M n (F u v) ≤ scale q * (P (u++v) * inc P u v) := by
    unfold F
    rw [sweep_mul]
    by_cases hv : v = []
    · simp [hv, inc]
    exact (mul_le_mul_of_nonneg_left (lag_prefix q μ M n u v hv) (inc_nn ..)).trans_eq
      (by change _ = scale q * (q.survivor μ _ * _); ring)
  have eu (u) : sweep μ M n (fun x y => ∑ v ∈ gaps (n+1), F u v x y) ≤ scale q * P u := by
    rw [sweep_sum _ _ _ _ (F u)]
    refine (sum_le_sum fun v _ => e u v).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (peak_price hp u n) (scale_nn q)
  refine (add_le_add le_rfl (sum_le_sum fun u _ => eu u)).trans_eq ?_
  rw [← mul_sum, sum_gaps]
  simp only [P.total, sum_const, card_range, nsmul_eq_mul]
  ring

theorem peak_mono (P : StationaryLaw) (u v w : Word) : peak P u v ≤ peak P u (v++w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, peak_snoc]
    exact ih.trans (le_max_left ..)

theorem price_step {P : StationaryLaw} (hp : ∀ y, 0 < P y) {p : ℝ} (h : 0 < p)
    (u v : Word) :
    price P (u++v) - price P u - price P v ≤
      (4/log 2) * (-log p + p * √(peak P u v)) := by
  have ho : 0 < odds P u v := sqrt_pos.mpr (div_pos (mul_pos (hp u) (hp v)) (hp _))
  have ht := log_le_sub_one_of_pos (mul_pos h (sqrt_pos.mpr ho))
  rw [log_mul h.ne' (sqrt_pos.mpr ho).ne', log_sqrt ho.le] at ht
  have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (peak_ge P u v)) h.le
  unfold odds at ho ht
  rw [log_sqrt (div_nonneg (mul_nonneg (hp _).le (hp _).le) (hp _).le),
    log_div (mul_pos (hp _ ) (hp _)).ne' (hp _).ne', log_mul (hp _).ne' (hp _).ne'] at ht
  unfold price
  rw [← sub_div, ← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right log_two]
  unfold odds at he
  linarith only [he,ht]

theorem fund_step (q : DeletionRate) {P : StationaryLaw} (hp : ∀ y, 0 < P y) {p : ℝ}
    (h : 0 < p) (x y z : Word) :
    E q (x++y) (price P) - E q x (price P) - E q y (price P) ≤
      (4/log 2) * (-log p + p * fund q P x (y++z)) := by
  have hh := E_mono q x fun u => E_mono q y (price_step hp h u)
  simp only [E_sub, E_const, E_mul, E_add] at hh
  rw [E_append]
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (E_mono q x ?_) h.le)) (div_nonneg (by norm_num) log_two.le))
  intro u
  exact E_append_ignore q y z _ fun v w => sqrt_le_sqrt (peak_mono P u v w)

def excess (q : DeletionRate) (μ : StationaryLaw) (x : Word) :=
  score q (q.survivor μ) x - x.length * C q

def loss (q : DeletionRate) (x y : Word) := noise q x + noise q y - noise q (x++y)

theorem loss_fn {m n : ℕ} (q : DeletionRate) (x : BitWord m) (y : BitWord n) :
    loss q (List.ofFn x) (List.ofFn y) = cut q m (List.ofFn (Fin.append x y)) := by
  rw [List.ofFn_fin_append, cut, loss, List.take_append_of_le_length (by simp),
    show (List.ofFn x).take m = List.ofFn x by simp, List.drop_append, List.length_ofFn,
    Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by simp), List.nil_append]

theorem loss_nn (q : DeletionRate) (x y : Word) : 0 ≤ loss q x y := by
  induction x using List.ofFnRec with
  | h m x =>
    induction y using List.ofFnRec with
    | h n y =>
      rw [loss_fn]
      apply nonneg_of_mul_nonneg_left _ log_two
      rw [Alignment.split_cost]
      exact sub_nonneg.mpr (Law.entropy_map_le ..)

/-- One payment controls every stopping prefix of the next piece. The
past length is averaged; no stationarity of a stopped history is assumed. -/
structure Toll (q : DeletionRate) (μ : StationaryLaw) (K : ℝ) where
  T : Word → Word → ℝ
  nn : ∀ x y, 0 ≤ T x y
  mean : ∀ M n, sweep μ M n T ≤ M * K
  step : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ x y z : Word,
    excess q μ (x++y) - excess q μ x ≤
      excess q μ y + K*(1-log p) + p * T x (y++z)

theorem toll (q : DeletionRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ, Optimal q μ → Nonempty (Toll q μ K) := by
  obtain ⟨B⟩ := Alignment.budget q
  let a := B.θ⁻¹ / log 2
  have hθ := B.θ_pos
  have ha : 0 < a := div_pos (inv_pos.mpr hθ) log_two
  let c := 4 / log 2
  have hc : 0 < c := div_pos (by norm_num) log_two
  let K := 2 + a + c + 2*a*|B.D| + c*(3*scale q)
  have hs := scale_nn q
  refine ⟨K, by unfold K; positivity, fun μ hμ => ?_⟩
  choose g hn hg hG using fun i n => B.detect_all hμ true i (i+n)
  let R := fun x y : Word => E q x (g x.length y.length x)
  have hr (x y) : 0 ≤ R x y := E_nonneg q x (hn _ _ x)
  have hm (M n) : sweep μ M n R ≤ M * |B.D| := by
    rw [show (M:ℝ) * |B.D| = ∑ _i ∈ range M, |B.D| by simp]
    unfold sweep
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ ((hG i n).trans (le_abs_self _))
    rw [← boundary_left μ i n (fun x => E q x (g i n x))]
    apply sum_le_sum
    intro x hx
    exact sum_le_sum fun y hy => by simp only [R, mem_words.mp hx, mem_words.mp hy, le_refl]
  refine ⟨⟨fun x y => (2*a)*R x y + c*fund q (q.survivor μ) x y,
    fun x y => add_nonneg (mul_nonneg (by positivity) (hr x y)) (mul_nonneg hc.le
      (fund_nn ..)), ?_, ?_⟩⟩
  · intro M n
    rw [sweep_add, sweep_mul, sweep_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hm M n) (by positivity))
      (mul_le_mul_of_nonneg_left (fund_bound hμ M n) hc.le)).trans ?_
    unfold K
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
      (by positivity : 0 ≤ 2+a+c)]
  intro p hp hp' x y z
  have hl : loss q x y ≤ 2 + a*(-log p + 2*p*R x (y++z)) := by
    induction x using List.ofFnRec with
    | h i x =>
      induction y using List.ofFnRec with
      | h j y =>
        have h := Alignment.cut_control (m := i) (n := j) B true (g i (j+z.length))
          (fun u v w k hk => hg _ _ u v w k (by omega)) hp (le_refl 1)
          (Fin.append x y)
        have e : Alignment.rawSide true (m := i) (n := j) (Fin.append x y) = List.ofFn x := by
          have ef : front i j (Fin.append x y) = x := by funext k; simp [front]
          simp [Alignment.rawSide, ef]
        rw [e, mul_one, inv_one, one_div, one_div, log_inv,
          show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat] at h
        unfold R
        rw [loss_fn, List.length_append, List.length_ofFn, List.length_ofFn, show a =
          B.θ⁻¹ / log 2 from rfl, div_mul_eq_mul_div]
        apply le_of_mul_le_mul_right _ log_two
        rwa [add_mul, div_mul_cancel₀ _ log_two.ne']
  obtain ⟨_,_,h⟩ := hμ.survivor_log_bound
  have hf := fund_step q (P := q.survivor μ) (fun u => (h u).1) hp x y z
  have hK : 2+a+c ≤ K := by
    unfold K
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hlog := log_nonpos hp.le hp'
  have hd := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ 1-log p)
  unfold excess
  simp only [List.length_append, Nat.cast_add]
  change (E q (x++y) _ - noise q (x++y) - _ - (E q x _ - noise q x - _)) ≤
    E q y _ - noise q y - _ + _ + _
  unfold loss at hl
  change _ ≤ c * _ at hf
  linarith only [hl,hf,hd,hlog,ha,hc]

theorem boundary_right (μ : StationaryLaw) (m n : ℕ) (f : Word → ℝ) :
    boundary μ m n (fun _ y => f y) = μ.mean n f := by
  rw [← boundary_eq]; exact mean_drop μ m n f

theorem boundary_whole (μ : StationaryLaw) (m n : ℕ) (f : Word → ℝ) :
    boundary μ m n (fun x y => f (x++y)) = μ.mean (m+n) f := by
  rw [← boundary_eq]; simp only [List.take_append_drop]

theorem sweep_right (μ : StationaryLaw) (M n : ℕ) (f : Word → ℝ) :
    sweep μ M n (fun _ y => f y) = M * μ.mean n f := by
  simp only [sweep, boundary_right, sum_const, card_range, nsmul_eq_mul]

theorem sweep_sub (μ : StationaryLaw) (M n : ℕ) (f g : Word → Word → ℝ) :
    sweep μ M n (fun x y => f x y - g x y) = sweep μ M n f - sweep μ M n g := by
  simp only [sweep, boundary, mul_sub, sum_sub_distrib]

theorem fee_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : fee x ≤ fee y :=
  div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) log_two.le

theorem fee_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : fee (x+y) ≤ fee x + fee y := by
  unfold fee
  rw [← add_div, ← log_mul (by positivity) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (by nlinarith [mul_nonneg hx hy])) log_two.le

theorem sublinear {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ b * fee m + c) : a ≤ 0 := by
  have ht := (potentialEnvelope_limit 0 0).const_mul b
  have hu := (tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0)).const_mul c
  have hh := ht.add hu
  simp only [zero_div, mul_zero, add_zero] at hh
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hh ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [potentialEnvelope, mul_zero, zero_add, add_comm (m:ℝ) 1, ← mul_div_assoc,
    ← add_div, mul_one]
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm), mul_comm a]
  simpa only [fee, ← mul_div_assoc] using h m hm

/-- Sliding the starting depth eliminates the terminal sublinear fee. -/
theorem sweep_balance (hμ : Optimal q μ) (n : ℕ) {a b : ℝ}
    (h : ∀ M : ℕ, n ≤ M → sweep μ M n (fun x y =>
      excess q μ (x++y) - excess q μ x) ≤ M * a + b) : 0 ≤ a := by
  let F (i) := μ.mean i (excess q μ)
  have lo (i : ℕ) : -fee i ≤ F i := by
    have e : F i = μ.mean i (score q (q.survivor μ)) - i * C q := by
      rw [← avg_const μ i (i*C q), ← avg_sub]
      exact avg_congr _ _ fun x hx => by simp only [excess,hx]
    rw [e]; linarith [avg_price_lower hμ i]
  apply neg_nonpos.mp
  apply sublinear (b := n) (c := b + ∑ i ∈ range n, F i + n*(fee n+fee n) + n*a)
  intro m _
  let M := m+n
  have hh := h M (Nat.le_add_left ..)
  rw [sweep_sub] at hh
  simp only [sweep, boundary_whole, boundary_left] at hh
  have e : ∑ i ∈ range M, F (i+n) - ∑ i ∈ range M, F i =
      ∑ i ∈ range n, F (M+i) - ∑ i ∈ range n, F i := by
    have he := sum_range_add F n M
    rw [Nat.add_comm n M, sum_range_add] at he
    simp only [Nat.add_comm _ n] at *
    linarith only [he]
  change ∑ i ∈ range M, F (i+n) - ∑ i ∈ range M, F i ≤ _ at hh
  rw [e] at hh
  have hl := sum_le_sum (s := range n) fun i hi =>
    show -(fee m + fee n + fee n) ≤ F (M+i) from le_trans (neg_le_neg (show
        fee ↑(M+i) ≤ fee m + fee n + fee n by
      rw [Nat.cast_add, show M = m+n from rfl, Nat.cast_add]
      exact (fee_add (by positivity) (by positivity)).trans
        (add_le_add (fee_add (by positivity) (by positivity))
        (fee_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_range.mp hi).le))))) (lo _)
  rw [sum_const, card_range, nsmul_eq_mul] at hl
  rw [show (M:ℝ) = m+n by simp [M]] at hh
  linarith

theorem mean_lower (hμ : Optimal q μ) {K : ℝ} (T : Toll q μ K) (n : ℕ) :
    -(2*K) ≤ μ.mean n (excess q μ) := by
  have h : 0 ≤ μ.mean n (excess q μ) + 2*K := by
    apply sweep_balance hμ n (b := 0)
    intro M _
    have he := sweep_mono μ M n (f := fun x y => excess q μ (x++y) - excess q μ x)
      (fun x y _ _ => T.step one_pos le_rfl x y [])
    simp only [List.append_nil, log_one, sub_zero, one_mul, mul_one, sweep_add, sweep_right,
      avg_const] at he
    linarith [T.mean M n]
  linarith

/-! Bounded random words, including the random input length. -/

structure Draw where
  bound : ℕ
  avg : (Word → ℝ) → ℝ
  const : ∀ a, avg (fun _ => a) = a
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  mul : ∀ a f, avg (fun x => a * f x) = a * avg f
  mono : ∀ {f g}, (∀ x : Word, x.length ≤ bound → f x ≤ g x) → avg f ≤ avg g

namespace Draw

variable (D F : Draw)

theorem eq {f g : Word → ℝ} (h : ∀ x : Word, x.length ≤ D.bound → f x = g x) :
    D.avg f = D.avg g :=
  le_antisymm (D.mono fun x hx => (h x hx).le) (D.mono fun x hx => (h x hx).ge)

theorem sub (f g : Word → ℝ) : D.avg (fun x => f x - g x) = D.avg f - D.avg g := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (D.add f (fun x => (-1)*g x)).trans (congrArg (D.avg f + ·) (D.mul (-1) g))

theorem sum_avg {α : Type} (s : Finset α) (f : α → Word → ℝ) :
    D.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, D.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.const]
  | @insert a s ha ih => simp only [sum_insert ha, D.add, ih]

def mass (x : Word) := D.avg fun y => if y=x then 1 else 0

theorem nn (x : Word) : 0 ≤ D.mass x :=
  (D.const 0).symm.trans_le (D.mono fun _ _ => by split <;> norm_num)

theorem out (x : Word) (hx : D.bound < x.length) : D.mass x = 0 := by
  refine (D.eq (g := fun _ => 0) ?_).trans (D.const _)
  intro y hy
  exact ite_eq_right (fun h => by rw [h] at hy; omega)

theorem expand {N : ℕ} (h : D.bound < N) (f : Word → ℝ) :
    D.avg f = ∑ x ∈ gaps N, D.mass x * f x := by
  simp only [mass, mul_comm (D.avg _) (f _)]
  simp_rw [← D.mul]
  rw [← D.sum_avg (gaps N) (fun x y => f x * if y=x then 1 else 0)]
  exact D.eq fun x hx => by simp [mul_ite, mem_gaps.mpr (hx.trans_lt h)]

theorem total : ∑ x ∈ gaps (D.bound+1), D.mass x = 1 := by
  simpa only [D.const, mul_one] using (D.expand (Nat.lt_succ_self D.bound)
    (fun _ => 1)).symm

theorem supported {f g : Word → ℝ} (h : ∀ x, 0 < D.mass x → f x ≤ g x) :
    D.avg f ≤ D.avg g := by
  rw [D.expand (Nat.lt_succ_self D.bound), D.expand (Nat.lt_succ_self D.bound) g]
  refine sum_le_sum fun x _ => ?_
  rcases (D.nn x).eq_or_lt with he|he
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h _ he) he.le

theorem bound_of_pos {x : Word} (h : 0 < D.mass x) : x.length ≤ D.bound :=
  le_of_not_gt fun e => h.ne' (D.out x e)

def seq : Draw where
  bound := D.bound + F.bound
  avg f := D.avg fun x => F.avg fun y => f (x++y)
  const a := by simp only [F.const, D.const]
  add f g := by simp only [F.add, D.add]
  mul a f := by simp only [F.mul, D.mul]
  mono h := D.mono fun x hx => F.mono fun y hy => h _ (by simp only [List.length_append]; omega)

def obs (q : DeletionRate) : Draw where
  bound := D.bound
  avg f := D.avg fun x => E q x f
  const a := by simp only [E_const, D.const]
  add f g := by simp only [E_add, D.add]
  mul a f := by simp only [E_mul, D.mul]
  mono h := D.mono fun x hx => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (h y.val (y.property.trans hx)) ((W q x).nonneg _)

def fixed (x : Word) : Draw where
  bound := x.length
  avg f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h _ le_rfl

theorem swap (f : Word → Word → ℝ) :
    D.avg (fun x => F.avg (f x)) = F.avg (fun y => D.avg (fun x => f x y)) := by
  simp only [D.expand (Nat.lt_succ_self D.bound), F.expand (Nat.lt_succ_self F.bound),
    mul_sum, mul_left_comm (D.mass _)]
  rw [sum_comm]

theorem obs_seq (q : DeletionRate) (f : Word → ℝ) :
    ((D.seq F).obs q).avg f =
      (D.obs q).avg fun x => (F.obs q).avg fun y => f (x++y) := by
  change D.avg (fun x => F.avg (fun y => E q (x++y) f)) = D.avg _
  apply D.eq
  intro x _
  simp only [E_append]
  exact F.swap ((fixed x).obs q) (fun y u => E q y (fun v => f (u++v)))

theorem atom_le (x y : Word) :
    D.mass x * F.mass y ≤ (D.seq F).mass (x++y) := by
  have h := D.mono (f := fun a => F.mass y * (if a=x then 1 else 0))
    (g := fun a => F.avg fun b => if a++b = x++y then 1 else 0)
  change D.avg (fun a => if a=x then 1 else 0) * F.mass y ≤ _
  rw [mul_comm, ← D.mul]
  apply h
  intro a _
  by_cases he : a=x
  · simp [he, mass]
  simp only [ite_eq_right he, mul_zero]
  exact (F.const 0).symm.trans_le (F.mono fun _ _ => by split <;> norm_num)

def Hbits := D.avg fun y => -lg (D.mass y)

def charge (q : DeletionRate) (x : Word) := noise q x + x.length*C q

def gain (q : DeletionRate) := (D.obs q).Hbits - D.avg (charge q)

theorem charge_seq (q : DeletionRate) : (D.seq F).avg (charge q) ≤
    D.avg (charge q) + F.avg (charge q) := by
  have h (x y : Word) : charge q (x++y) ≤ charge q x + charge q y := by
    have h := loss_nn q x y
    unfold charge
    rw [List.length_append, Nat.cast_add]
    unfold loss at h
    linarith
  change D.avg (fun x => F.avg fun y => charge q (x++y)) ≤ _
  refine (D.mono (g := fun x => F.avg fun y => charge q x + charge q y)
    (fun x _ => F.mono fun y _ => h x y)).trans_eq ?_
  simp only [F.add, F.const, D.add, D.const]

def layer (i : ℕ) := ∑ x ∈ words i, D.mass x

theorem layer_nn (i : ℕ) : 0 ≤ D.layer i := sum_nonneg fun _ _ => D.nn _

theorem layer_total : ∑ i ∈ range (D.bound+1), D.layer i = 1 := by
  unfold layer
  rw [← sum_gaps _ D.mass, D.total]

theorem layer_avg {i : ℕ} (hi : i ≤ D.bound) (f : Word → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ words i, D.mass x * f x ≤ D.avg f := by
  rw [D.expand (Nat.lt_succ_self _), sum_gaps]
  exact single_le_sum (f := fun j => ∑ x ∈ words j, D.mass x * f x)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (D.nn _) (hf _))
    (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem fixed_cap (q : DeletionRate) {i : ℕ} (P : Law (BitWord i)) {a : ℝ} (ha : 0 < a)
    (hd : ∀ y : Output i, a * (P.mix (row q)).mass y ≤ D.mass y.val) :
    ∑ x, P.mass x * (E q (List.ofFn x) (fun y => -lg (D.mass y)) -
        charge q (List.ofFn x)) ≤ fee i - lg a := by
  let V := P.mix (row q)
  have ht : ∑ y, V.mass y * -lg (D.mass y.val) ≤ V.entropy / log 2 - lg a := by
    rw [entropy_eq_neg, sum_div]
    have e (y : Output i) : V.mass y * -lg (D.mass y.val) ≤
        V.mass y * -log (V.mass y) / log 2 - V.mass y * lg a := by
      rcases (V.nonneg y).eq_or_lt with h|h
      · simp [← h]
      have hu := log_le_log (mul_pos ha h) (hd y)
      rw [log_mul ha.ne' h.ne'] at hu
      unfold lg
      rw [← neg_div, ← mul_div_assoc, ← mul_div_assoc, ← sub_div,
        div_le_div_iff_of_pos_right log_two]
      linarith only [mul_le_mul_of_nonneg_left hu h.le]
    refine (sum_le_sum fun y _ => e y).trans_eq ?_
    rw [sum_sub_distrib, ← sum_mul, V.total, one_mul]
  change ∑ y, (P.mix (row q)).mass y * _ ≤ _ at ht
  rw [Law.mix_expectation P (row q) (fun y => -lg (D.mass y.val))] at ht
  have hc := I_cap q P
  change (V.entropy - ∑ x, P.mass x * (row q x).entropy) / log 2 ≤ _ at hc
  rw [sub_div, sum_div] at hc
  simp only [charge, show ∀ x, noise q x = H q x / log 2 from fun _ => rfl,
    H_fn, E_fn, List.length_ofFn, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← mul_div_assoc, ← sum_mul (s := univ) (a := (i:ℝ)*C q), P.total, one_mul]
  linarith only [hc,ht]

theorem layer_cap (q : DeletionRate) {i : ℕ} (hi : i ≤ D.bound) :
    ∑ x ∈ words i, D.mass x * (E q x (fun y => -lg ((D.obs q).mass y)) - charge q x) ≤
      D.layer i * (fee D.bound - lg (D.layer i)) := by
  rcases (D.layer_nn i).eq_or_lt with h|h
  · have he := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ words i) => D.nn x)).mp h.symm
    rw [← h, zero_mul]
    exact le_of_eq (sum_eq_zero fun x hx => by rw [he x hx, zero_mul])
  let P : Law (BitWord i) := {
    mass := fun x => D.mass (List.ofFn x) / D.layer i
    nonneg := fun x => div_nonneg (D.nn _) h.le
    total := by rw [← sum_div, sum_words_fn i D.mass]; exact div_self h.ne' }
  have scale (x) : D.layer i * P.mass x = D.mass (List.ofFn x) := mul_div_cancel₀ _ h.ne'
  have hd (y : Output i) : D.layer i * (P.mix (row q)).mass y ≤ (D.obs q).mass y.val := by
    refine le_trans ?_ (D.layer_avg hi (hit q y.val) (hit_nonneg q _))
    rw [← sum_words_fn i (fun x => D.mass x * hit q y.val x)]
    simp only [Law.mix, mul_sum, ← mul_assoc, scale, hit, E_fn, Subtype.val_inj, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, le_refl]
  have he := (D.obs q).fixed_cap q P h hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (he.trans (sub_le_sub (fee_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)) le_rfl)) h.le)
  rw [mul_sum, ← sum_words_fn i (fun x =>
    D.mass x * (E q x (fun y => -lg ((D.obs q).mass y)) - charge q x))]
  simp only [← mul_assoc, scale, le_refl]

theorem cap (q : DeletionRate) : D.gain q ≤ 2 * fee D.bound := by
  let L : Law (Fin (D.bound+1)) := {
    mass := fun i => D.layer i
    nonneg := fun i => D.layer_nn i
    total := by rw [Fin.sum_univ_eq_sum_range D.layer, D.layer_total] }
  have h : ∑ i ∈ range (D.bound+1), D.layer i * -lg (D.layer i) ≤ fee D.bound := by
    have he := entropy_card L
    rw [entropy_eq_neg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_comm (D.bound:ℝ),
      Fin.sum_univ_eq_sum_range (fun i => D.layer i * -log (D.layer i))] at he
    simpa only [lg, fee, ← neg_div, ← mul_div_assoc, ← sum_div] using
      div_le_div_of_nonneg_right he log_two.le
  change D.avg (fun x => E q x (fun y => -lg ((D.obs q).mass y))) - D.avg (charge q) ≤ _
  rw [← D.sub, D.expand (Nat.lt_succ_self _), sum_gaps]
  refine (sum_le_sum fun i hi => D.layer_cap q (Nat.le_of_lt_succ (mem_range.mp hi))).trans ?_
  simp only [sub_eq_add_neg, mul_add, sum_add_distrib, ← sum_mul (a := fee D.bound),
    D.layer_total, one_mul]
  linarith

theorem obs_seq_eq (q : DeletionRate) : (D.seq F).obs q = (D.obs q).seq (F.obs q) := by
  have he : ((D.seq F).obs q).avg = ((D.obs q).seq (F.obs q)).avg := funext (D.obs_seq F q)
  have hb : ((D.seq F).obs q).bound = ((D.obs q).seq (F.obs q)).bound := rfl
  generalize (D.seq F).obs q = X at *
  generalize (D.obs q).seq (F.obs q) = Y at *
  cases X; cases Y; simp_all

def pre (v : Word) := D.avg fun z => if v <+: z then 1 else 0

theorem pre_nn (v : Word) : 0 ≤ D.pre v :=
  (D.const 0).symm.trans_le (D.mono fun _ _ => by split <;> norm_num)

theorem pre_sum (v : Word) (U : Finset Word) :
    ∑ z ∈ U, D.mass (v++z) ≤ D.pre v := by
  unfold mass pre
  rw [← D.sum_avg U (fun z w => if w = v++z then 1 else 0)]
  apply D.mono
  intro w _
  by_cases h : v <+: w
  · obtain ⟨t,rfl⟩ := h
    simp only [List.append_cancel_left_eq, List.prefix_append, ↓reduceIte, sum_ite_eq]
    split <;> norm_num
  rw [ite_eq_right h]
  exact le_of_eq (sum_eq_zero fun z _ => ite_eq_right fun e => h ⟨z,e.symm⟩)

def windowAt (i : ℕ) (y z : Word) : ℝ := if i ≤ z.length ∧ y <+: z.drop i then 1 else 0

theorem window_nn (i : ℕ) (y z : Word) : 0 ≤ windowAt i y z := by
  unfold windowAt; split <;> norm_num

theorem window_le (i : ℕ) (y z : Word) : windowAt i y z ≤ 1 := by
  unfold windowAt; split <;> norm_num

theorem window_eq (i : ℕ) (y : Word) :
    D.avg (windowAt i y) = ∑ u ∈ words i, D.pre (u++y) := by
  unfold pre
  rw [← D.sum_avg _ (fun u z => if u++y <+: z then 1 else 0)]
  apply D.eq
  intro z _
  have h (u : Word) (hu : u ∈ words i) (hp : u++y <+: z) :
      u = z.take i ∧ i ≤ z.length ∧ y <+: z.drop i := by
    obtain ⟨w,rfl⟩ := hp
    rw [List.append_assoc, ← mem_words.mp hu, List.take_left, List.drop_left]
    simp
  unfold windowAt
  split
  next he =>
    rw [sum_eq_single_of_mem (z.take i) (mem_words.mpr (List.length_take_of_le he.1))]
    · have ht : z.take i ++ y <+: z := by
        obtain ⟨w,hw⟩ := he.2
        exact ⟨w, by rw [List.append_assoc, hw, List.take_append_drop]⟩
      rw [ite_eq_left ht]
    exact fun u hu h' => ite_eq_right fun hp => h' (h u hu hp).1
  next he =>
    exact (sum_eq_zero fun u hu => ite_eq_right fun hp => he (h u hu hp).2).symm

theorem suffix_charge {P : StationaryLaw} (hp : ∀ u, 0 < P u)
    (A T : Draw) (u v : Word) (hu : 0 < A.mass u) (hv : 0 < T.mass v) :
    let L := (A.seq T).seq D
    price P u + price P v + D.Hbits - L.pre (u++v) / (P u * P v) / log 2 ≤
      D.avg (fun z => -lg (L.mass (u++v++z))) := by
  intro L
  have hb := mul_pos (hp u) (hp v)
  have he (z : Word) : D.mass z * (price P u + price P v + -lg (D.mass z)) -
      L.mass (u++v++z) / (P u * P v) / log 2 ≤ D.mass z * -lg (L.mass (u++v++z)) := by
    rcases (D.nn z).eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul]
      exact sub_le_self _ (div_nonneg (div_nonneg (L.nn _) hb.le) log_two.le)
    have hl : 0 < L.mass (u++v++z) :=
      (mul_pos ((mul_pos hu hv).trans_le (A.atom_le T u v)) h).trans_le
        ((A.seq T).atom_le D _ _)
    have hr := log_le_sub_one_of_pos (div_pos hl (mul_pos hb h))
    rw [log_div hl.ne' (mul_pos hb h).ne', log_mul hb.ne' h.ne',
      log_mul (hp u).ne' (hp v).ne'] at hr
    have hs := mul_le_mul_of_nonneg_left hr h.le
    rw [mul_sub (D.mass z) (_ / _), mul_one, mul_div_assoc', mul_comm (D.mass z) (L.mass _),
      mul_div_mul_right _ _ h.ne'] at hs
    unfold price lg
    simp only [← neg_div, ← add_div, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right log_two]
    linarith only [hs,h]
  have hs := sum_le_sum (s := gaps (D.bound+1)) fun z _ => he z
  rw [sum_sub_distrib, ← sum_div, ← sum_div, ← D.expand (Nat.lt_succ_self _),
    ← D.expand (Nat.lt_succ_self _), D.add, D.const] at hs
  exact le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (L.pre_sum _ _) hb.le) log_two.le)) hs

end Draw

open Draw

def background (μ : StationaryLaw) (M : ℕ) (hM : 0 < M) : Draw where
  bound := M-1
  avg f := (∑ i ∈ range M, μ.mean i f) / M
  const a := by
    simp only [avg_const, sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hM).ne'
  add f g := by simp only [avg_add, sum_add_distrib, add_div]
  mul a f := by simp only [avg_mul, ← mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i hi =>
    avg_mono _ _ fun x hx => h x (by have := mem_range.mp hi; omega)) (Nat.cast_nonneg _)

structure Flat (q : DeletionRate) (P : StationaryLaw) (M t : ℕ) (A : Draw) : Prop where
  small : A.bound < M
  wide : 4 ≤ q.s * M
  fits : ∀ y : Word, y.length ≤ t → 2*(t:ℝ)+1 ≤ q.s * M * P y
  atom : ∀ u, A.mass u ≤ P u / (q.s * M)
  first : ∀ i y, A.avg (windowAt i y) ≤ P y

variable {P : StationaryLaw} {A : Draw} {M t : ℕ}

theorem flat_bg (hμ : Optimal q μ) (t : ℕ) :
    ∃ (M : ℕ) (hM : 0 < M), Flat q (q.survivor μ) M t ((background μ M hM).obs q) := by
  obtain ⟨r, hr, hr', hf⟩ := hμ.survivor_floor
  obtain ⟨M,hu⟩ := exists_nat_gt (max (4/q.s) ((2*(t:ℝ)+1)/(q.s*r^t)))
  have h₁ := (div_lt_iff₀ q.s_pos).mp ((le_max_left ..).trans_lt hu)
  have hm : 0 < (M:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (M:ℝ)*q.s) q.s_pos.le
  have hM := Nat.cast_pos.mp hm
  refine ⟨M,hM,?_,?_,?_,?_,?_⟩
  · change M-1 < M; omega
  · linarith
  · intro y hy
    have h₂ := (div_lt_iff₀ (mul_pos q.s_pos (pow_pos hr t))).mp ((le_max_right ..).trans_lt hu)
    have he := (pow_le_pow_of_le_one hr.le hr'.le hy).trans (hf y)
    exact le_trans (by linarith : 2*(t:ℝ)+1 ≤ q.s*M*r^t)
      (mul_le_mul_of_nonneg_left he (mul_pos q.s_pos hm).le)
  · intro u
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hit_total q μ u M) hm.le
  · intro i y
    rw [window_eq, ← (q.survivor μ).sum_prefix i y]
    apply sum_le_sum
    intro u _
    change (∑ j ∈ range M, μ.mean j (fun x => E q x (fun z => if u++y <+: z then 1 else 0))) /
      M ≤ _
    simp only [E_prefix]
    rw [div_le_iff₀ hm, mul_comm, show (M:ℝ) * _ = ∑ _j ∈ range M, q.survivor μ (u++y) by simp]
    exact sum_le_sum fun _ _ => Switch.finite_prefix_le ..

namespace Flat

variable (hA : Flat q P M t A)
include hA

theorem width : 0 < q.s*M := (by norm_num : (0:ℝ) < 4).trans_le hA.wide

theorem count (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    A.avg (fun u => f u.length) ≤ (∑ i ∈ range M, f i) / (q.s*M) := by
  rw [A.expand hA.small, sum_gaps, sum_div]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum (s := words i) fun u hu =>
    mul_le_mul_of_nonneg_right (hA.atom u) (hf u.length)).trans ?_
  have e (u) (hu : u ∈ words i) : P u / (q.s*M) * f u.length =
      P u * (f i / (q.s*M)) := by rw [mem_words.mp hu]; ring
  rw [sum_congr rfl e, ← sum_mul, P.total, one_mul]

def rate (q : DeletionRate) (M : ℕ) := 4/(q.s*M) + 1

theorem one : 1 ≤ rate q M := le_add_of_nonneg_left (div_nonneg (by norm_num) hA.width.le)

theorem discount : A.avg (fun u => (rate q M)⁻¹ ^ u.length) ≤ 1/2 := by
  have hw := hA.width
  have hr : 1 < rate q M := lt_add_of_pos_left _ (div_pos (by norm_num) hw)
  have hd := inv_pos.mpr (zero_lt_one.trans hr)
  refine (hA.count (fun i => (rate q M)⁻¹ ^ i) (fun _ => pow_nonneg hd.le _)).trans ?_
  apply (div_le_iff₀ hw).mpr
  refine (geom hd.le (inv_lt_one_of_one_lt₀ hr) M).trans ?_
  have e : (1 - (rate q M)⁻¹)⁻¹ = 1 + (q.s*M)/4 := by
    have e : ∀ x : ℝ, 0 < x → (1 - (4/x+1)⁻¹)⁻¹ = 1+x/4 := by
      intro x hx
      apply inv_eq_of_mul_eq_one_left
      field_simp; ring
    exact e _ hw
  rw [e]; linarith [hA.wide]

theorem near (i : ℕ) {y : Word} (hy : y.length ≤ t) :
    A.avg (fun u => if u.length ∈ Icc (i-t) (i+t) then 1 else 0) ≤ P y := by
  refine (hA.count (fun j => if j ∈ Icc (i-t) (i+t) then 1 else 0)
    (fun _ => by split <;> norm_num)).trans ?_
  rw [sum_boole, div_le_iff₀ hA.width, mul_comm]
  refine le_trans ?_ (hA.fits y hy)
  have h : #{j ∈ range M | j ∈ Icc (i-t) (i+t)} ≤ 2*t+1 := by
    refine le_trans (card_le_card (t := Icc (i-t) (i+t)) (fun j hj => (mem_filter.mp hj).2)) ?_
    rw [Nat.card_Icc]; omega
  exact_mod_cast h

def Reads (q : DeletionRate) (P : StationaryLaw) (M t : ℕ) (D : Draw) :=
  ∀ (i : ℕ) (y : Word), y.length ≤ t → D.avg (windowAt i y) ≤ 4*P y*rate q M^i

theorem read_step {T D : Draw} (hT : T.bound ≤ t) (h : Reads q P M t D) :
    Reads q P M t ((A.seq T).seq D) := by
  intro i y hy
  let b := 4*P y*rate q M^i
  have hr := hA.one
  have hr' := zero_lt_one.trans_le hr
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (P.nonneg _)) (pow_nonneg hr'.le _)
  let f := fun u : Word => windowAt i y u +
    (if u.length ∈ Icc (i-t) (i+t) then 1 else 0) + b*(rate q M)⁻¹^u.length
  have aux (u v : Word) (hv : v.length ≤ t) :
      D.avg (fun z => windowAt i y (u++v++z)) ≤ f u := by
    have hh := window_nn i y u
    have hc := mul_nonneg hb (pow_nonneg (inv_pos.mpr hr').le u.length)
    by_cases hu : u.length ∈ Icc (i-t) (i+t)
    · refine le_trans (D.mono (g := fun _ => 1) fun z _ => window_le ..) ?_
      rw [D.const]; simp only [f, ite_eq_left hu]
      linarith
    simp only [f, ite_eq_right hu, add_zero]
    rw [mem_Icc] at hu
    by_cases hl : i+t < u.length
    · refine le_trans (D.mono (g := fun _ => windowAt i y u) ?_) ?_
      · intro z _
        rw [List.append_assoc, windowAt, windowAt]
        split
        next hz =>
          have he : y <+: u.drop i := by
            have e := List.prefix_iff_eq_take.mp hz.2
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)] at e
            exact List.prefix_iff_eq_take.mpr e
          simp [he, show i ≤ u.length by omega]
        split <;> norm_num
      rw [D.const]; exact le_add_of_nonneg_right hc
    have hi : (u++v).length ≤ i := by rw [List.length_append]; omega
    have e (z : Word) : windowAt i y (u++v++z) = windowAt (i-(u++v).length) y z := by
      rw [windowAt, windowAt, List.drop_append, List.drop_eq_nil_of_le hi,
        List.nil_append, List.length_append]
      simp only [Nat.sub_le_iff_le_add']
    simp_rw [e]
    refine (h _ _ hy).trans (le_add_of_nonneg_of_le hh ?_)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr' _), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr
      (by rw [List.length_append] at *; omega)) (mul_nonneg (by norm_num) (P.nonneg _))
  refine le_trans (b := A.avg f) (A.mono fun u _ => le_trans (T.mono (g := fun _ => f u)
    (fun v hv => aux u v (hv.trans hT))) (T.const _).le) ?_
  unfold f
  rw [A.add, A.add, A.mul]
  have hP : P y ≤ P y * rate q M^i :=
    le_mul_of_one_le_right (P.nonneg _) (one_le_pow₀ hr)
  have he := mul_le_mul_of_nonneg_left hA.discount hb
  unfold b at *
  linarith only [he, hP, hA.first i y, hA.near i hy]

theorem at_offset {D : Draw} (h : Reads q P M t D) {i : ℕ} (hi : i < M)
    {v : Word} (hv : v.length ≤ t) :
    D.avg (windowAt i v) ≤ 4*P v * exp (4/q.s) := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  apply (h i v hv).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (P.nonneg _))
  refine (pow_le_pow_right₀ hA.one hi.le).trans ?_
  have hs := q.s_pos
  rw [show 4/q.s = (M:ℝ)*(4/(q.s*M)) by field_simp, exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans hA.one) (add_one_le_exp _) _

theorem ratio {L : Draw} (hp : ∀ u, 0 < P u) (h : Reads q P M t L)
    (v : Word) (hv : v.length ≤ t) :
    A.avg (fun u => L.pre (u++v) / (P u * P v)) ≤ 4*exp (4/q.s)/q.s := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hA.small)
  have hs := q.s_pos
  rw [A.expand hA.small, sum_gaps]
  have e (i) (hi : i ∈ range M) :
      ∑ u ∈ words i, A.mass u * (L.pre (u++v) / (P u * P v)) ≤
        4*exp (4/q.s)/(q.s*M) := by
    have he := hA.at_offset h (mem_range.mp hi) hv
    rw [window_eq] at he
    refine le_trans ?_ ((div_le_div_of_nonneg_right he
      (mul_pos hA.width (hp v)).le).trans_eq (by field_simp [(hp v).ne']))
    rw [sum_div]
    refine sum_le_sum fun u _ => ?_
    refine (mul_le_mul_of_nonneg_right (hA.atom u)
      (div_nonneg (L.pre_nn _) (mul_pos (hp u) (hp v)).le)).trans_eq ?_
    field_simp [(hp u).ne', (hp v).ne']
  refine (sum_le_sum e).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem gain_step {T D : Draw} (hp : ∀ u, 0 < P u) (hT : T.bound ≤ t)
    (h : Reads q P M t D) :
    A.avg (price P) + T.avg (price P) + D.Hbits - (4*exp (4/q.s)/q.s)/log 2 ≤
      ((A.seq T).seq D).Hbits := by
  let L := (A.seq T).seq D
  let f := fun v u => L.pre (u++v) / (P u * P v)
  have ht := T.mono (f := fun v => A.avg (f v)) (g := fun _ => 4*exp (4/q.s)/q.s)
    (fun v hv => hA.ratio hp (hA.read_step hT h) v (hv.trans hT))
  rw [T.const, T.swap A f] at ht
  have hh := A.supported
    (f := fun u => T.avg fun v => price P u + price P v + D.Hbits -
      (log 2)⁻¹ * f v u)
    (g := fun u => T.avg fun v => D.avg (fun z => -lg (L.mass (u++v++z))))
    fun u hu => T.supported fun v hv => by
      rw [← div_eq_inv_mul]; exact D.suffix_charge hp A T u v hu hv
  simp only [T.sub, T.add, T.mul, T.const, A.sub, A.add, A.mul, A.const] at hh
  rw [← div_eq_inv_mul] at hh
  exact le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right ht log_two.le)) hh

end Flat

def series (X : Draw) : ℕ → Draw
  | 0 => fixed []
  | b+1 => X.seq (series X b)

theorem series_length (X : Draw) (b : ℕ) : (series X b).bound = b * X.bound := by
  induction b with
  | zero => simp [series, fixed]
  | succ b ih =>
    change X.bound + (series X b).bound = _
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem zero_value (q : DeletionRate) : ((fixed []).obs q).Hbits = 0 ∧
    (fixed []).gain q = 0 := by
  have he : ((fixed []).obs q).Hbits = 0 := by
    simp [Hbits, fixed, obs, mass, lg]
  refine ⟨he, ?_⟩
  have hn : noise q [] = 0 := by
    change H q [] / _ = _
    have e : H q [] = 0 := by
      change (deletionChannel 0 q.d q.pos.le q.lt_one.le _).entropy = 0
      rw [deletionChannel_zero, entropy_eq_neg]
      simp [Law.point, ite_mul]
    rw [e,zero_div]
  rw [gain, he]
  change 0 - charge q [] = _
  simp [charge, hn]

theorem read_zero (hA : Flat q P M t A) :
    Flat.Reads q P M t ((fixed []).obs q) := by
  intro i y hy
  change E q [] _ ≤ _
  rw [E_nil]
  have he := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (P.nonneg y))
    (pow_nonneg (zero_le_one.trans hA.one) i)
  unfold windowAt
  split
  next h =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h.1
    have hy' : y = [] := by simpa using h.2
    simp [hi,hy',P.empty]
  exact he

theorem gain_bound {B : Draw} (hA : Flat q P M t (B.obs q)) (hp : ∀ u, 0 < P u)
    (x : Word) (hx : x.length = t) :
    B.avg (fun y => E q y (price P) - charge q y) +
      (score q P x - x.length * C q) ≤ (4*exp (4/q.s)/q.s)/log 2 := by
  let X := B.seq (fixed x)
  let a := B.avg (fun y => E q y (price P) - charge q y) +
      (score q P x - x.length*C q) - (4*exp (4/q.s)/q.s)/log 2
  have hi (b : ℕ) : Flat.Reads q P M t ((series X b).obs q) ∧
      b * a ≤ (series X b).gain q := by
    induction b with
    | zero =>
      refine ⟨read_zero hA, ?_⟩
      rw [series, (zero_value q).2, Nat.cast_zero, zero_mul]
    | succ b ih =>
      have ht : ((fixed x).obs q).bound ≤ t := hx.le
      refine ⟨by rw [series, obs_seq_eq, show X = B.seq (fixed x) from rfl, obs_seq_eq]
                 exact hA.read_step ht ih.1, ?_⟩
      have hc := hA.gain_step hp ht ih.1
      have h₁ := B.charge_seq (fixed x) q
      have h₂ := X.charge_seq (series X b) q
      let U := (series X b).obs q
      change B.avg (fun y => E q y (price P)) + E q x (price P) + U.Hbits - _ ≤
        (((B.obs q).seq ((fixed x).obs q)).seq U).Hbits at hc
      change X.avg (charge q) ≤ B.avg _ + (noise q x + x.length*C q) at h₁
      have hl : b*a ≤ U.Hbits - (series X b).avg (charge q) := ih.2
      rw [series, gain, obs_seq_eq, Nat.cast_succ]
      have he : X.obs q = (B.obs q).seq ((fixed x).obs q) := obs_seq_eq ..
      rw [he, add_mul, one_mul]
      refine le_trans (add_le_add hl le_rfl) ?_
      unfold a
      rw [B.sub]
      change _ + (_ + ((E q x _ - noise q x) - _) - _) ≤
        (((B.obs q).seq ((fixed x).obs q)).seq U).Hbits - _
      linarith only [h₁,h₂,hc]
  apply sub_nonpos.mp
  apply sublinear (b := 2*X.bound) (c := 0)
  intro b _
  have he := (hi b).2.trans ((series X b).cap q)
  rw [series_length, Nat.mul_comm b] at he
  have hf (k : ℕ) : fee ↑(k*b) ≤ k * fee b := by
    induction k with
    | zero => simp [fee]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact (fee_add (by positivity) (by positivity)).trans (add_le_add ih le_rfl)
  linarith only [he, hf X.bound]

theorem uniform_upper (q : DeletionRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ, Optimal q μ → ∀ x : Word, excess q μ x ≤ K := by
  obtain ⟨K,hK,h⟩ := toll q
  have hs := q.s_pos
  refine ⟨2*K + (4*exp (4/q.s)/q.s)/log 2, by positivity, fun μ hμ x => ?_⟩
  obtain ⟨T⟩ := h μ hμ
  obtain ⟨M,hM,hA⟩ := flat_bg hμ x.length
  obtain ⟨_,_,hp⟩ := hμ.survivor_log_bound
  have hu := gain_bound hA (fun y => (hp y).1) x rfl
  have hl : -(2*K) ≤ (background μ M hM).avg
      (fun y => E q y (price (q.survivor μ)) - charge q y) := by
    have he (y) : E q y (price (q.survivor μ)) - charge q y = excess q μ y := by
      change _ - (noise q y + _) = E q y _ - noise q y - _
      ring
    simp_rw [he]
    refine ((background μ M hM).const _).symm.trans_le ?_
    change (∑ i ∈ range M, μ.mean i _) / _ ≤ (∑ i ∈ range M, μ.mean i _) / _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun i _ => (avg_const ..).trans_le (mean_lower hμ T i)
  unfold excess
  linarith

end Renewal

theorem score_upper {q : DeletionRate} {μ : StationaryLaw} (hμ : Optimal q μ) :
    ∃ K : ℝ, ∀ x : Word, score q (q.survivor μ) x ≤ x.length * C q + K := by
  obtain ⟨K,_,h⟩ := Renewal.uniform_upper q
  exact ⟨K, fun x => by rw [add_comm]; exact sub_le_iff_le_add.mp (h μ hμ x)⟩

end
end DeletionCapacity.Structural
