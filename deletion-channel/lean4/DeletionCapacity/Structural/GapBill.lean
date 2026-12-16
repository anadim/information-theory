import DeletionCapacity.Structural.ScoreTail

/-! # Centered slot projections and an anchored two-sided trace comparison -/

namespace DeletionCapacity.Structural

open BDCFormal Finset Information Real Trace WordSeries Renewal

noncomputable section
set_option autoImplicit false

namespace Pads

variable {q : DeletionRate} {μ : StationaryLaw} {R : Word → Word → ℝ}
  {t : ℕ} {η B : ℝ} {P Q : Law (BitWord t)}

def box (R : Word → Word → ℝ) (a b : ℕ) (f : Word → Word → ℝ) :=
  ∑ l ∈ words a, ∑ r ∈ words b, R l r * f l r

theorem left_sum (hR : Joint R) (a : ℕ) (l r : Word) :
    ∑ u ∈ words a, R (u++l) r = R l r := by
  induction a with
  | zero => simp [words]
  | succ a ih => simp only [sum_words_succ, List.cons_append, hR.2.2.1, ih]

theorem right_sum (hR : Joint R) (b : ℕ) (l r : Word) :
    ∑ u ∈ words b, R l (r++u) = R l r := by
  induction b with
  | zero => simp [words]
  | succ b ih => simp only [sum_words_snoc, ← List.append_assoc, hR.2.2.2, ih]

theorem left_zero (hR : Joint R) (a : ℕ) (r : Word) : ∑ u ∈ words a, R u r = R [] r := by
  simpa using left_sum hR a [] r

theorem right_zero (hR : Joint R) (b : ℕ) (l : Word) : ∑ u ∈ words b, R l u = R l [] := by
  simpa using right_sum hR b l []

theorem box_const (hR : Joint R) (a b : ℕ) (c : ℝ) : box R a b (fun _ _ => c) = c := by
  simp only [box, ← sum_mul, right_zero hR, left_zero hR, hR.1, one_mul]

theorem box_add (R : Word → Word → ℝ) (a b : ℕ) (f g : Word → Word → ℝ) :
    box R a b (fun l r => f l r + g l r) = box R a b f + box R a b g := by
  simp only [box, mul_add, sum_add_distrib]

theorem box_sub (R : Word → Word → ℝ) (a b : ℕ) (f g : Word → Word → ℝ) :
    box R a b (fun l r => f l r - g l r) = box R a b f - box R a b g := by
  simp only [box, mul_sub, sum_sub_distrib]

theorem box_mul (R : Word → Word → ℝ) (a b : ℕ) (c : ℝ) (f : Word → Word → ℝ) :
    box R a b (fun l r => c*f l r) = c * box R a b f := by
  simp only [box, mul_sum, mul_left_comm c]

theorem box_sum {α : Type} (R : Word → Word → ℝ) (a b : ℕ) (s : Finset α)
    (f : α → Word → Word → ℝ) :
    box R a b (fun l r => ∑ i ∈ s, f i l r) = ∑ i ∈ s, box R a b (f i) := by
  simp only [box, mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem box_congr {a b : ℕ} {f g : Word → Word → ℝ}
    (h : ∀ l r : Word, l.length = a → r.length = b → f l r = g l r) :
    box R a b f = box R a b g :=
  sum_congr rfl fun l hl => sum_congr rfl fun r hr =>
    congrArg (_ * ·) (h l r (mem_words.mp hl) (mem_words.mp hr))

theorem box_mono (hR : Joint R) {a b : ℕ} {f g : Word → Word → ℝ}
    (h : ∀ l r : Word, l.length = a → r.length = b → f l r ≤ g l r) :
    box R a b f ≤ box R a b g :=
  sum_le_sum fun l hl => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
    (h l r (mem_words.mp hl) (mem_words.mp hr)) (hR.2.1 _ _)

def slot (R : Word → Word → ℝ) (P : Law (BitWord t)) (a b : ℕ) (f : Word → ℝ) :=
  ∑ w, P.mass w * box R a b (fun l r => f (l ++ List.ofFn w ++ r))

theorem slot_const (hR : Joint R) (P : Law (BitWord t)) (a b : ℕ) (c : ℝ) :
    slot R P a b (fun _ => c) = c := by
  simp only [slot, box_const hR, ← sum_mul, P.total, one_mul]

theorem slot_sub (R : Word → Word → ℝ) (P : Law (BitWord t)) (a b : ℕ) (f g : Word → ℝ) :
    slot R P a b (fun x => f x - g x) = slot R P a b f - slot R P a b g := by
  simp only [slot, box_sub, mul_sub, sum_sub_distrib]

def grid (M : ℕ) (f : ℕ → ℕ → ℝ) := ∑ i ∈ range M, ∑ j ∈ range M, f (M+i) (M+j)

theorem grid_sub (M : ℕ) (f g : ℕ → ℕ → ℝ) :
    grid M (fun a b => f a b - g a b) = grid M f - grid M g := by
  simp only [grid, sum_sub_distrib]

theorem grid_const (M : ℕ) (c : ℝ) : grid M (fun _ _ => c) = M^2*c := by
  simp only [grid, sum_const, card_range, nsmul_eq_mul]; ring

theorem grid_mul (M : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    grid M (fun a b => c*f a b) = c * grid M f := by simp only [grid, mul_sum]

theorem grid_sum {α : Type} (M : ℕ) (s : Finset α) (f : α → ℕ → ℕ → ℝ) :
    grid M (fun a b => ∑ i ∈ s, f i a b) = ∑ i ∈ s, grid M (f i) := by
  unfold grid
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grid_mono {M : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ a b : ℕ, M ≤ a → a < 2*M → M ≤ b → b < 2*M → f a b ≤ g a b) :
    grid M f ≤ grid M g := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  exact h _ _ (by omega) (by omega) (by omega) (by omega)

/-! The first retained slot letter fixes the location of the slot in
the ordered series. This gives direct domination of the two-pad table. -/

def coin (q : DeletionRate) := min q.d q.s

theorem coin_pos (q : DeletionRate) : 0 < coin q := lt_min q.pos q.s_pos

theorem coin_lt (q : DeletionRate) : coin q < 1 := (min_le_left ..).trans_lt q.lt_one

theorem single_nn (w : Word) : 0 ≤ WordSeries.single w := by
  intro x; simp only [WordSeries.single, Pi.zero_apply]; split <;> norm_num

theorem concat_mono_left {A B C : Series} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⋆ₛ C ≤ B ⋆ₛ C :=
  fun _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (hc _)

theorem single_cons (w : Word) (a : Bool) :
    WordSeries.single (a::w) = WordSeries.single [a] ⋆ₛ WordSeries.single w :=
  (single_concat_single [a] w).symm

theorem single_nil : WordSeries.single [] = Dpow 0 := by
  funext x; simp [WordSeries.single, Dpow]

theorem cons_skip (q : DeletionRate) (a : Bool) (u : Word) :
    coin q • (WordSeries.single [a] ⋆ₛ hit q u) ≤ hit q u := by
  intro x
  cases x with
  | nil => simpa [WordSeries.single] using hit_nonneg q u []
  | cons b x =>
    have h : tail b (WordSeries.single [a]) = if b=a then Dpow 0 else 0 := by
      funext y; by_cases he : b=a <;> simp [tail, WordSeries.single, he, Dpow]
    by_cases he : b=a
    · simp only [Pi.smul_apply, smul_eq_mul, concat_cons, h, ite_eq_left he, unit_concat,
        show WordSeries.single [a] [] = 0 from rfl, zero_mul, zero_add]
      refine (mul_le_mul_of_nonneg_right (min_le_left q.d q.s) (hit_nonneg q u x)).trans ?_
      unfold hit
      rw [E_cons]
      exact le_add_of_nonneg_right (mul_nonneg q.s_pos.le (E_nonneg _ _ (by
        intro y; split <;> norm_num)))
    simpa [concat_cons, h, he, WordSeries.single] using hit_nonneg q u (b::x)

theorem cons_keep (q : DeletionRate) (a : Bool) (u : Word) :
    coin q • (WordSeries.single [a] ⋆ₛ hit q u) ≤ hit q (a::u) := by
  intro x
  cases x with
  | nil => simp [WordSeries.single, hit]
  | cons b x =>
    have h : tail b (WordSeries.single [a]) = if b=a then Dpow 0 else 0 := by
      funext y; by_cases he : b=a <;> simp [tail, WordSeries.single, he, Dpow]
    by_cases he : b=a
    · subst b
      simp only [Pi.smul_apply, smul_eq_mul, concat_cons, h, ↓reduceIte, unit_concat,
        show WordSeries.single [a] [] = 0 from rfl, zero_mul, zero_add, hit_cons]
      exact le_add_of_nonneg_of_le (mul_nonneg q.pos.le (hit_nonneg ..))
        (mul_le_mul_of_nonneg_right (min_le_right ..) (hit_nonneg ..))
    simpa [concat_cons, h, he, WordSeries.single] using hit_nonneg q (a::u) (b::x)

theorem snoc_skip (q : DeletionRate) (a : Bool) (u : Word) :
    coin q • (hit q u ⋆ₛ WordSeries.single [a]) ≤ hit q u := by
  intro x
  induction x using List.reverseRecOn with
  | nil => simpa [WordSeries.single] using hit_nonneg q u []
  | append_singleton x b _ =>
    rw [Pi.smul_apply, smul_eq_mul, concat_letter]
    split
    · refine (mul_le_mul_of_nonneg_right (min_le_left ..) (hit_nonneg ..)).trans ?_
      unfold hit
      rw [E_snoc]
      exact le_add_of_nonneg_right (mul_nonneg q.s_pos.le (E_nonneg _ _ (by
        intro y; split <;> norm_num)))
    rw [mul_zero]; exact hit_nonneg ..

theorem hit_cases {u w : Word} {a b : Bool} (h : 0 < hit q (a::u) (b::w)) :
    0 < hit q (a::u) w ∨ (a=b ∧ 0 < hit q u w) := by
  rw [hit_cons] at h
  by_cases h' : 0 < hit q (a::u) w
  · exact Or.inl h'
  have he := mul_nonpos_of_nonneg_of_nonpos q.pos.le (not_lt.mp h')
  split at h
  next hb => exact Or.inr ⟨hb, pos_of_mul_pos_right (by linarith only [h, he]) q.s_pos.le⟩
  linarith

theorem follow (q : DeletionRate) (w y v : Word) (h : 0 < hit q y w) :
    coin q ^ w.length • (WordSeries.single w ⋆ₛ hit q v) ≤ hit q (y++v) := by
  induction w generalizing y with
  | nil =>
    cases y with
    | nil => simp [single_nil]
    | cons a u => simp [hit] at h
  | cons b w ih =>
    rw [List.length_cons, pow_succ', single_cons, concat_assoc, mul_smul, ← concat_smul]
    have go (y') (hy' : 0 < hit q y' w) :=
      smul_le_smul_of_nonneg_left (concat_mono (single_nn [b]) (ih _ hy')) (coin_pos q).le
    cases y with
    | nil => exact (go [] (by rw [hit_nil]; exact pow_pos q.pos _)).trans (cons_skip q b v)
    | cons a u =>
      rcases hit_cases h with hd|⟨rfl,hk⟩
      · exact (go _ hd).trans (cons_skip q b _)
      exact (go _ hk).trans (cons_keep q a _)

theorem anchor (q : DeletionRate) (u v w y : Word) (hne : y ≠ [])
    (h : 0 < hit q y w) :
    coin q ^ w.length • (hit q u ⋆ₛ WordSeries.single w ⋆ₛ hit q v) ≤
      hit q (u++y++v) := by
  induction w with
  | nil => cases y <;> simp_all [hit]
  | cons b w ih =>
    cases y with
    | nil => contradiction
    | cons a y =>
      rw [List.length_cons, pow_succ, single_cons, ← concat_assoc, mul_smul,
        ← smul_concat (coin q), ← smul_concat (coin q)]
      rcases hit_cases h with hd|⟨rfl,hk⟩
      · exact le_trans (smul_le_smul_of_nonneg_left (concat_mono_left
          (concat_mono_left (snoc_skip q b u) (single_nn w)) (hit_nonneg q v))
          (pow_nonneg (coin_pos q).le _)) (ih hd)
      have he : coin q • (hit q u ⋆ₛ WordSeries.single [a]) ≤ q.selector (u++[a]) := by
        rw [← hit_letter]
        exact smul_le_smul_of_nonneg_right (min_le_right ..)
          (concat_nonneg (hit_nonneg q u) (single_nn _))
      rw [concat_assoc _ (WordSeries.single w), ← concat_smul, List.append_assoc,
        show u ++ (a::y ++ v) = (u++[a]) ++ (y++v) by simp, ← hit_join]
      exact (concat_mono_left he
        (smul_nonneg (pow_nonneg (coin_pos q).le _) (concat_nonneg (single_nn w) (hit_nonneg q v)))).trans
        (concat_mono (q.selector_nonneg _) (follow _ _ _ _ hk))

theorem single_eq (A : Series) (w x r : Word) (hx : x.length = w.length) :
    (WordSeries.single w ⋆ₛ A) (x++r) = if x=w then A r else 0 := by
  rw [concat, sum_eq_single_of_mem x.length (by simp)]
  · simp [WordSeries.single, ite_mul]
  intro i hi hne
  have he : (x++r).take i ≠ w := fun e => hne (by
    have hh := congrArg List.length e
    rwa [List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hi)), ← hx] at hh)
  simp [WordSeries.single, he]

theorem single_boundary (A B : Series) (μ : StationaryLaw) (w : Word) (a b : ℕ) :
    boundary μ a (w.length+b) (fun l r => A l * (WordSeries.single w ⋆ₛ B) r) =
      box (fun l r => μ (l++w++r)) a b (fun l r => A l * B r) := by
  unfold boundary box
  apply sum_congr rfl
  intro l _
  rw [sum_words_add, sum_eq_single_of_mem w (mem_words.mpr rfl)]
  · simp [single_eq, List.append_assoc]
  intro x hx he
  simp only [single_eq B w x _ (mem_words.mp hx), ite_eq_right he, mul_zero, sum_const_zero]

theorem grid_rect {A B : Series} (hA : 0 ≤ A) (hB : 0 ≤ B) (μ : StationaryLaw)
    (w : Word) (M : ℕ) :
    grid M (fun a b => box (fun l r => μ (l++w++r)) a b (fun l r => A l * B r)) ≤
      ∑ k ∈ range (2*M+(w.length+2*M)), μ.mean k (A ⋆ₛ (WordSeries.single w ⋆ₛ B)) := by
  let D := WordSeries.single w ⋆ₛ B
  have hd := concat_nonneg (single_nn w) hB
  have he (a b) := boundary_nn μ a b (f := fun l r => A l * D r)
    fun l r => mul_nonneg (hA l) (hd r)
  refine le_trans ?_ (boundary_rect hA hd μ (2*M) (w.length+2*M))
  refine sum_le_sum_of_injOn (fun i => M+i) (fun i _ j _ e => Nat.add_left_cancel e) ?_ ?_
    (fun _ _ _ => sum_nonneg fun _ _ => he ..)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  intro i _
  refine sum_le_sum_of_injOn (fun j => w.length+(M+j))
    (fun j _ k _ e => Nat.add_left_cancel (Nat.add_left_cancel e))
    ?_ (fun j _ => (single_boundary A B μ w (M+i) (M+j)).ge) (fun _ _ _ => he ..)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (by have := mem_range.mp hk; omega)

def ν (q : DeletionRate) (R : Word → Word → ℝ) (M : ℕ) (u v : Word) :=
  grid M (fun a b => box R a b (fun l r => hit q u l * hit q v r))

theorem ν_nn (q : DeletionRate) (hR : Joint R) (M : ℕ) (u v : Word) :
    0 ≤ ν q R M u v := by
  unfold ν grid box
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (hR.2.1 ..) (mul_nonneg (hit_nonneg ..) (hit_nonneg ..))

theorem anchored (q : DeletionRate) {x : BitWord t}
    (h : ∀ l r, η * R l r ≤ μ (l ++ List.ofFn x ++ r)) (M : ℕ)
    (u v y : Word) (hy : y ≠ []) (hk : 0 < hit q y (List.ofFn x)) :
    η * coin q ^ t * ν q R M u v ≤ q.survivor μ (u++y++v) / q.s := by
  let w := List.ofFn x
  let L := 2*M+(w.length+2*M)
  let D := hit q u ⋆ₛ (WordSeries.single w ⋆ₛ hit q v)
  have he : η * ν q R M u v ≤ ∑ k ∈ range L, μ.mean k D := by
    refine le_trans ?_ (grid_rect (hit_nonneg q u) (hit_nonneg q v) μ w M)
    simp only [ν, grid, box, mul_sum]
    refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun l _ =>
      sum_le_sum fun r _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h l r) (mul_nonneg (hit_nonneg ..) (hit_nonneg ..))
  rw [mul_comm η, mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (coin_pos q).le _)).trans
    (le_trans ?_ (hit_total q μ (u++y++v) L))
  have ha := anchor q u v w y hy hk
  rw [concat_assoc, show w.length = t from List.length_ofFn] at ha
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [← avg_mul]
  exact avg_mono μ _ fun z _ => ha z

def padValue (q : DeletionRate) (R : Word → Word → ℝ) (M : ℕ)
    (f : Word → Word → ℝ) :=
  grid M (fun a b => box R a b (fun l r => E q l (fun u => E q r (f u))))

theorem padValue_eq (q : DeletionRate) (R : Word → Word → ℝ) (M : ℕ)
    (f : Word → Word → ℝ) :
    padValue q R M f =
      ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), ν q R M u v * f u v := by
  let F (u v l r) := f u v * (hit q u l * hit q v r)
  have he (l r : Word) (hl : l.length < 2*M) (hr : r.length < 2*M) :
      E q l (fun u => E q r (f u)) =
        ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), F u v l r := by
    rw [E_gaps q l hl]
    apply sum_congr rfl
    intro u _
    rw [E_gaps q r hr, mul_sum]
    exact sum_congr rfl fun v _ => by unfold F; ring
  have hf : padValue q R M f = grid M (fun a b => box R a b (fun l r =>
      ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), F u v l r)) := by
    unfold padValue grid
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact box_congr fun l r hl hr => he l r (by omega) (by omega)
  rw [hf]
  simp only [box_sum R _ _ _ (fun u l r => ∑ v ∈ gaps (2*M), F u v l r), box_sum _ _ _ _ (F _)]
  rw [grid_sum M _ (fun u a b => ∑ v ∈ gaps (2*M), box R a b (F u v))]
  apply sum_congr rfl
  intro u _
  rw [grid_sum M _ (fun v a b => box R a b (F u v))]
  apply sum_congr rfl
  intro v _
  unfold F ν
  simp only [box_mul, grid_mul]
  exact mul_comm _ _

theorem ν_total (q : DeletionRate) (hR : Joint R) (M : ℕ) :
    ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), ν q R M u v = (M:ℝ)^2 := by
  simpa only [padValue, E_const, box_const hR, grid_const, mul_one] using
    (padValue_eq q R M (fun _ _ => 1)).symm

theorem cylinder_total (S : StationaryLaw) (M : ℕ) (y : Word) :
    ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), S (u++y++v) ≤ 4*(M:ℝ)^2 := by
  simp only [sum_gaps, S.sum_suffix, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, S.sum_prefix]
  have h : S y ≤ 1 := by simpa [S.empty] using S.append_le_left [] y
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (M:ℝ))]

def center (q : DeletionRate) (R : Word → Word → ℝ) (M : ℕ) :=
  ∑ u ∈ gaps (2*M), ∑ v ∈ gaps (2*M), ν q R M u v * -lg (ν q R M u v)

def cross (q : DeletionRate) (S : StationaryLaw) (R : Word → Word → ℝ) (M : ℕ) (y : Word) :=
  padValue q R M (fun u v => price S (u++y++v))

def tariff (q : DeletionRate) := (4 - log q.s - log (coin q)) / log 2

theorem tariff_pos (q : DeletionRate) : 0 < tariff q := by
  have hs := log_nonpos q.s_pos.le (show q.s ≤ 1 by unfold DeletionRate.s; linarith [q.pos])
  exact div_pos (by linarith [log_neg (coin_pos q) (coin_lt q)]) log_two

def rangeFee (q : DeletionRate) (t : ℕ) (η : ℝ) :=
  tariff q * ((t:ℝ)+1) + lg (1/η)

theorem tariff_le (q : DeletionRate) (t : ℕ) {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    4 / log 2 ≤ rangeFee q t η := by
  have hs := log_nonpos q.s_pos.le (show q.s ≤ 1 by unfold DeletionRate.s; linarith [q.pos])
  have ht : 4 / log 2 ≤ tariff q :=
    div_le_div_of_nonneg_right (by linarith [log_neg (coin_pos q) (coin_lt q)]) log_two.le
  exact le_add_of_le_of_nonneg (ht.trans (le_mul_of_one_le_right (tariff_pos q).le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))) (div_nonneg
      (log_nonneg ((one_le_div he).mpr he')) log_two.le)

theorem log_anchor {z a : ℝ} (hz : 0 < z) (ha : 0 < a) (he : 0 < η)
    (h : η * coin q ^ t * z ≤ a / q.s) :
    (log z - log a) / log 2 ≤ rangeFee q t η := by
  have hc := coin_pos q
  have hs := q.s_pos
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) hz.ne', log_mul he.ne' (by positivity), log_pow,
    log_div ha.ne' hs.ne'] at hl
  rw [rangeFee, tariff, lg, one_div, log_inv, div_mul_eq_mul_div, ← add_div,
    div_le_div_iff_of_pos_right log_two]
  have hu := log_nonpos hs.le (show q.s ≤ 1 by unfold DeletionRate.s; linarith [q.pos])
  linarith only [hl, log_neg hc (coin_lt q), Nat.cast_nonneg (α := ℝ) t,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) t) hu]

theorem cross_bound (hμ : Optimal q μ) (hR : Joint R) (he : 0 < η) (he' : η ≤ 1)
    (hP : Fits μ R η P) (M : ℕ) {x : BitWord t} (hx : 0 < P.mass x)
    {y : Word} (hy : y ≠ []) (hk : 0 < hit q y (List.ofFn x)) :
    |cross q (q.survivor μ) R M y - center q R M| ≤ M^2 * rangeFee q t η := by
  let S := q.survivor μ
  let Z := ν q R M
  obtain ⟨_,_,hp⟩ := hμ.survivor_log_bound
  have hs (w) : 0 < S w := (hp w).1
  let W := fun u v => S (u++y++v)
  let G := fun u v => Z u v * ((log (Z u v) - log (W u v))/log 2)
  let U := gaps (2*M)
  have h : cross q S R M y - center q R M = ∑ u ∈ U, ∑ v ∈ U, G u v := by
    rw [cross, padValue_eq, center, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by unfold G W Z price lg; ring
  have hl (u v) : -(W u v / log 2) ≤ G u v := by
    have hh := Law.gibbs_term (Z u v) (W u v) (ν_nn q hR ..) (hs _)
    unfold G
    rw [← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right log_two]
    linarith only [hh, show 0 ≤ Z u v from ν_nn q hR ..]
  have hu (u v) : G u v ≤ Z u v * rangeFee q t η := by
    rcases (ν_nn q hR M u v).eq_or_lt with hz|hz
    · simp only [G,Z,← hz, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_left
      (log_anchor hz (hs _) he (anchored q (hP _ hx) M u v y hy hk)) hz.le
  rw [h, abs_le]
  constructor
  · refine le_trans ?_ (sum_le_sum (s := U) fun u _ =>
      sum_le_sum (s := U) fun v _ => hl u v)
    simp only [← sum_div, sum_neg_distrib, neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right (cylinder_total S M y) log_two.le).trans
      (le_trans (by ring_nf; exact le_rfl : 4*(M:ℝ)^2/log 2 ≤ M^2*(4/log 2))
        (mul_le_mul_of_nonneg_left (tariff_le q t he he') (sq_nonneg _)))
  refine (sum_le_sum (s := U) fun u _ => sum_le_sum (s := U) fun v _ => hu u v).trans_eq ?_
  simp only [← sum_mul, Z, U, ν_total q hR]

def output (q : DeletionRate) (P : Law (BitWord t)) (y : Word) :=
  ∑ w, P.mass w * hit q y (List.ofFn w)

theorem output_nil (q : DeletionRate) (P : Law (BitWord t)) :
    output q P [] = q.d ^ t := by
  simp only [output, hit_nil, List.length_ofFn, ← sum_mul, P.total, one_mul]

theorem output_total (q : DeletionRate) (P : Law (BitWord t)) :
    ∑ y ∈ gaps (t+1), output q P y = 1 := by
  have h (w : BitWord t) : ∑ y ∈ gaps (t+1), hit q y (List.ofFn w) = 1 := by
    simpa using (E_gaps q (List.ofFn w) (M := t+1) (by simp) (fun _ => 1)).symm
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, h, mul_one, P.total]

theorem output_exists (q : DeletionRate) {y : Word} (hy : output q P y ≠ 0) :
    ∃ x, 0 < P.mass x ∧ 0 < hit q y (List.ofFn x) := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact ⟨x, lt_of_le_of_ne (P.nonneg _) (left_ne_zero_of_mul hx).symm,
    lt_of_le_of_ne (hit_nonneg ..) (right_ne_zero_of_mul hx).symm⟩

theorem output_atom (q : DeletionRate) (P : Law (BitWord t)) (y : Word) :
    (Packet.channel q (raw P)).coeff (FreeMonoid.ofList y) = output q P y := by
  classical
  rw [raw, Packet.channel_encode]
  open MonoidAlgebra in
    simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, Packet.emit, Packet.row, Packet.encode, coeff_single,
      Finsupp.single_apply, Equiv.apply_eq_iff_eq]
  unfold output
  apply sum_congr rfl
  intro w _
  simp only [hit, E, W, mul_ite, mul_one, mul_zero]
  rfl

theorem output_tv (q : DeletionRate) (P Q : Law (BitWord t)) :
    ∑ y ∈ gaps (t+1), |output q Q y - output q P y| ≤ 2 * gapTV q P Q := by
  classical
  let D := Packet.channel q (raw P) - Packet.channel q (raw Q)
  let s := (gaps (t+1)).image FreeMonoid.ofList
  have h : ∑ w ∈ s, |D.coeff w| ≤ Packet.variation D := by
    have he : ∑ w ∈ s ∪ D.coeff.support, |D.coeff w| = Packet.variation D := by
      symm
      exact sum_subset subset_union_right fun w _ hw => by
        rw [Finsupp.notMem_support_iff.mp hw, abs_zero]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
  unfold s at h
  rw [sum_image FreeMonoid.ofList.injective.injOn] at h
  simp only [D, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, output_atom,
    abs_sub_comm (output q P _)] at h
  unfold gapTV Packet.TV
  linarith only [h]

def pay (q : DeletionRate) (S : StationaryLaw) (x : Word) := E q x (price S)

def atText (q : DeletionRate) (S : StationaryLaw) (y l r : Word) :=
  E q l fun u => E q r fun v => price S (u++y++v)

theorem pay_word (q : DeletionRate) (S : StationaryLaw) (w : BitWord t) (l r : Word) :
    pay q S (l ++ List.ofFn w ++ r) =
      ∑ y ∈ gaps (t+1), hit q y (List.ofFn w) * atText q S y l r := by
  rw [pay, E_append, E_append]
  simp only [E_gaps q (List.ofFn w) (M := t+1) (by simp)]
  rw [E_sum q l _ (fun y u => hit q y (List.ofFn w) *
    E q r fun v => price S (u++y++v))]
  simp only [E_mul, atText]

theorem pay_box (q : DeletionRate) (S : StationaryLaw) (R : Word → Word → ℝ)
    (P : Law (BitWord t)) (a b : ℕ) :
    slot R P a b (pay q S) =
      ∑ y ∈ gaps (t+1), output q P y * box R a b (atText q S y) := by
  have h (w : BitWord t) :
      box R a b (fun l r => pay q S (l++List.ofFn w++r)) =
        ∑ y ∈ gaps (t+1), hit q y (List.ofFn w) * box R a b (atText q S y) := by
    simp only [pay_word, box_sum R a b _ (fun y l r =>
      hit q y (List.ofFn w) * atText q S y l r), box_mul]
  simp only [slot, h, mul_sum]
  rw [sum_comm]
  simp only [output, sum_mul, mul_assoc]

def tally (R : Word → Word → ℝ) (P : Law (BitWord t)) (M : ℕ) (f : Word → ℝ) :=
  grid M fun a b => slot R P a b f

theorem pay_all (q : DeletionRate) (S : StationaryLaw) (R : Word → Word → ℝ)
    (P : Law (BitWord t)) (M : ℕ) :
    tally R P M (pay q S) =
      ∑ y ∈ gaps (t+1), output q P y * cross q S R M y := by
  unfold tally
  simp_rw [pay_box]
  rw [grid_sum M _ (fun y a b => output q P y * box R a b (atText q S y))]
  exact sum_congr rfl fun y _ => grid_mul M _ _

theorem price_bound (hμ : Optimal q μ) (hR : Joint R) (he : 0 < η) (he' : η ≤ 1)
    (hP : Fits μ R η P) (hQ : Fits μ R η Q) (M : ℕ) :
    |tally R Q M (pay q (q.survivor μ)) - tally R P M (pay q (q.survivor μ))| ≤
      M^2 * (2 * gapTV q P Q * rangeFee q t η) := by
  let d := fun y => output q Q y - output q P y
  let L := cross q (q.survivor μ) R M
  let F := rangeFee q t η
  have hf : 0 ≤ F := (div_nonneg (by norm_num) log_two.le).trans (tariff_le q t he he')
  have h (y : Word) : |d y * (L y - center q R M)| ≤ |d y| * (M^2*F) := by
    by_cases hz : d y = 0
    · simp [hz]
    have hy : y ≠ [] := by rintro rfl; simp [d,output_nil] at hz
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases hp : output q P y = 0
    · obtain ⟨_,hx,hk⟩ := output_exists q (P := Q) (y := y) (by simpa [d,hp] using hz)
      exact cross_bound hμ hR he he' hQ M hx hy hk
    obtain ⟨_,hx,hk⟩ := output_exists q hp
    exact cross_bound hμ hR he he' hP M hx hy hk
  rw [pay_all, pay_all, ← sum_sub_distrib]
  simp only [← sub_mul]
  have hd : ∑ y ∈ gaps (t+1), d y = 0 := by simp [d,sum_sub_distrib,output_total]
  have e : ∑ y ∈ gaps (t+1), d y * L y =
      ∑ y ∈ gaps (t+1), d y * (L y - center q R M) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ => h y).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (output_tv q P Q) (by positivity : 0 ≤ (M:ℝ)^2*F)).trans_eq
    (by unfold F; ring)

/-! The slot measure on a single cylinder space. Both cut estimates below
use the exterior marginal, never the mass of the specified filling. -/

def readBits (t : ℕ) (x : Word) : BitWord t :=
  fun i => if h : i.val < x.length then x[i.val] else false

theorem read_ofFn (w : BitWord t) : readBits t (List.ofFn w) = w := by
  funext i
  simp [readBits]

def weight (R : Word → Word → ℝ) (P : Law (BitWord t)) (a : ℕ) (x : Word) :=
  R (x.take a) (x.drop (a+t)) * P.mass (readBits t ((x.drop a).take t))

theorem weight_nn (hR : Joint R) (P : Law (BitWord t)) (a : ℕ) (x : Word) :
    0 ≤ weight R P a x := mul_nonneg (hR.2.1 _ _) (P.nonneg _)

theorem cut_out (a t : ℕ) (x : Word) (hx : a+t ≤ x.length) :
    x.take a ++ List.ofFn (readBits t ((x.drop a).take t)) ++ x.drop (a+t) = x := by
  have h (v : Word) (hv : v.length = t) : List.ofFn (readBits t v) = v := by
    induction v using List.ofFnRec with
    | h n v =>
      simp only [List.length_ofFn] at hv
      subst n
      rw [read_ofFn]
  rw [h _ (by simp only [List.length_take, List.length_drop]; omega), ← List.take_add,
    List.take_append_drop]

theorem weight_le (hR : Joint R) (he : 0 < η) (hp : Fits μ R η P)
    (a : ℕ) (x : Word) (hx : a+t ≤ x.length) :
    η * weight R P a x ≤ μ x := by
  let w := readBits t ((x.drop a).take t)
  rcases (P.nonneg w).eq_or_lt with h|h
  · change η * (_ * P.mass w) ≤ _
    rw [← h, mul_zero, mul_zero]
    exact μ.nonneg _
  have hh := hp w h (x.take a) (x.drop (a+t))
  rw [cut_out a t x hx] at hh
  unfold weight
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg he.le (hR.2.1 _ _)) (P.mass_le_one w)).trans hh

theorem weigh (R : Word → Word → ℝ) (P : Law (BitWord t)) (a b : ℕ) (f : Word → ℝ) :
    ∑ x ∈ words (a+t+b), weight R P a x * f x = slot R P a b f := by
  rw [sum_words_add, sum_words_add, sum_comm]
  rw [← sum_words_fn t (fun w => ∑ l ∈ words a, ∑ r ∈ words b,
    weight R P a (l++w++r) * f (l++w++r))]
  unfold slot box
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  have hr : (l ++ List.ofFn w ++ r).drop (a+t) = r := by
    rw [← show (l++List.ofFn w).length = a+t by simp [mem_words.mp hl], List.drop_left]
  have h (u : Word) : (l ++ u).take a = l ∧ (l ++ u).drop a = u := by
    rw [← mem_words.mp hl, List.take_left, List.drop_left]; exact ⟨rfl,rfl⟩
  have hw : (List.ofFn w ++ r).take t = List.ofFn w := by simp
  rw [weight, hr, List.append_assoc, (h _).1, (h _).2, hw, read_ofFn]
  simp only [List.append_assoc]
  ring

def rawLaw (hR : Joint R) (P : Law (BitWord t)) {a b n : ℕ} (hn : n = a+t+b) :
    Law (BitWord n) where
  mass x := weight R P a (List.ofFn x)
  nonneg _ := weight_nn hR P _ _
  total := by
    subst n
    rw [sum_words_fn _ (weight R P a)]
    simpa only [mul_one, slot_const hR] using weigh R P a b (fun _ => 1)

theorem rawLaw_mean (hR : Joint R) (P : Law (BitWord t)) {a b n : ℕ} (hn : n = a+t+b)
    (f : Word → ℝ) :
    ∑ x, (rawLaw hR P hn).mass x * f (List.ofFn x) = slot R P a b f := by
  subst n
  rw [← weigh, ← sum_words_fn _ (fun x => weight R P a x * f x)]
  rfl

theorem slot_left (R : Word → Word → ℝ) (hR : Joint R) (P : Law (BitWord t))
    (a b : ℕ) (f : Word → ℝ) :
    slot R P a b (fun x => f (x.take a)) = ∑ l ∈ words a, R l [] * f l := by
  have e (w : BitWord t) : box R a b (fun l r => f ((l++List.ofFn w++r).take a)) =
      ∑ l ∈ words a, R l [] * f l := by
    unfold box
    apply sum_congr rfl
    intro l hl
    simp only [List.append_assoc, ← mem_words.mp hl, List.take_left, ← sum_mul, right_zero hR]
  simp only [slot, e, ← sum_mul, P.total, one_mul]

theorem slot_right (R : Word → Word → ℝ) (hR : Joint R) (P : Law (BitWord t))
    (a b : ℕ) (f : Word → ℝ) :
    slot R P a b (fun x => f (x.drop (a+t))) = ∑ r ∈ words b, R [] r * f r := by
  have e (w : BitWord t) : box R a b (fun l r => f ((l++List.ofFn w++r).drop (a+t))) =
      ∑ r ∈ words b, R [] r * f r := by
    unfold box
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [← left_zero hR a, sum_mul]
    exact sum_congr rfl fun l hl => by
      simp only [← show (l++List.ofFn w).length = a+t by simp [mem_words.mp hl], List.drop_left]
  simp only [slot, e, ← sum_mul, P.total, one_mul]

theorem slot_truncate (hR : Joint R) (P : Law (BitWord t)) (a b : ℕ) (f : Word → ℝ) :
    slot R P a b (fun x => f (x.take (a+t))) = slot R P a 0 f := by
  unfold slot box
  apply sum_congr rfl
  intro w _
  congr 1
  apply sum_congr rfl
  intro l hl
  have h : (l++List.ofFn w).length = a+t := by simp [mem_words.mp hl]
  simp only [← h, List.take_left, ← sum_mul, right_zero hR, words, sum_singleton,
    List.append_nil]

theorem slot_middle (hR : Joint R) (P : Law (BitWord t)) (a : ℕ) (f : Word → ℝ) :
    slot R P a 0 (fun x => f (x.drop a)) = ∑ w, P.mass w * f (List.ofFn w) := by
  unfold slot
  apply sum_congr rfl
  intro w _
  rw [← box_const hR a 0 (f (List.ofFn w))]
  exact congrArg (P.mass w * ·) (box_congr fun l r hl hr => by
    simp only [List.length_eq_zero_iff.mp hr, List.append_nil, ← hl, List.drop_left])

theorem read_sides {m n : ℕ} (x : BitWord (m+n)) :
    (List.ofFn x).take m = List.ofFn (front m n x) ∧
    (List.ofFn x).drop m = List.ofFn (back m n x) := by
  have e : List.ofFn x = List.ofFn (front m n x) ++ List.ofFn (back m n x) := by
    rw [← List.ofFn_fin_append, show Fin.append (front m n x) (back m n x) = x from
      Fin.append_castAdd_natAdd]
  rw [e]
  generalize List.ofFn (back m n x) = y
  have h (l : Word) (hl : l.length = m) :
      (l++y).take m = l ∧ (l++y).drop m = y := by
    rw [← hl, List.take_left, List.drop_left]; exact ⟨rfl,rfl⟩
  exact h _ List.length_ofFn

theorem marginal (hR : Joint R) (P : Law (BitWord t)) {a b n i : ℕ} (hn : n = a+t+b)
    (g : BitWord n → BitWord i) (f : Word → Word) (V : Word → ℝ)
    (hg : ∀ x, f (List.ofFn x) = List.ofFn (g x))
    (hv : ∀ F : Word → ℝ, slot R P a b (fun x => F (f x)) = ∑ x ∈ words i, V x * F x)
    (y : BitWord i) :
    ((rawLaw hR P hn).map g).mass y = V (List.ofFn y) := by
  let F := fun x => if x = List.ofFn y then (1:ℝ) else 0
  have h := (rawLaw_mean hR P hn (fun x => F (f x))).trans (hv F)
  simp only [hg, F, List.ofFn_injective.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_words, List.length_ofFn, ↓reduceIte] at h
  exact h

theorem cost_nn (q : DeletionRate) (hR : Joint R) (P : Law (BitWord t)) (a b i : ℕ) :
    0 ≤ slot R P a b (cut q i) := by
  rw [← weigh]
  refine sum_nonneg fun x _ => mul_nonneg (weight_nn hR P a x) ?_
  simpa only [loss,cut,List.take_append_drop] using loss_nn q (x.take i) (x.drop i)

theorem slot_add (R : Word → Word → ℝ) (P : Law (BitWord t)) (a b : ℕ) (f g : Word → ℝ) :
    slot R P a b (fun x => f x + g x) = slot R P a b f + slot R P a b g := by
  simp only [slot, box_add, mul_add, sum_add_distrib]

theorem split_noise (q : DeletionRate) (hR : Joint R) (P : Law (BitWord t)) (a b : ℕ) :
    slot R P a b (noise q) = (∑ l ∈ words a, R l [] * noise q l) +
      bill q P + (∑ r ∈ words b, R [] r * noise q r) -
        (slot R P a 0 (cut q a) + slot R P a b (cut q (a+t))) := by
  have hl : slot R P a 0 (cut q a) = (∑ l ∈ words a, R l [] * noise q l) +
      bill q P - slot R P a 0 (noise q) := by
    unfold cut bill
    rw [slot_sub, slot_add, slot_left _ hR, slot_middle hR]
  have hr : slot R P a b (cut q (a+t)) = slot R P a 0 (noise q) +
      (∑ r ∈ words b, R [] r * noise q r) - slot R P a b (noise q) := by
    unfold cut
    rw [slot_sub, slot_add, slot_truncate hR, slot_right _ hR]
  rw [hl,hr]; ring

theorem noise_bound (q : DeletionRate) :
    ∃ K : ℝ, ∀ μ, Optimal q μ → ∀ R, Joint R → ∀ B : ℝ, 1 ≤ B →
      (∀ x, R x [] ≤ B * μ x) → (∀ x, R [] x ≤ B * μ x) →
      ∀ {t} (P Q : Law (BitWord t)) (M : ℕ),
        |tally R Q M (noise q) - tally R P M (noise q) - M^2 * (bill q Q - bill q P)| ≤
          M^2 * (2*K + 2*fee (lg B)) := by
  obtain ⟨K,hK⟩ := cutBound q
  refine ⟨K, fun μ hμ R hR B hB hl hr t P Q M => ?_⟩
  have hb := zero_lt_one.trans_le hB
  have hw : 0 < 1/B := by positivity
  have hw' : 1/B ≤ 1 := (div_le_one hb).mpr hB
  have h (A : Law (BitWord t)) (a b : ℕ) :
      slot R A a 0 (cut q a) + slot R A a b (cut q (a+t)) ≤ 2*K + 2*fee (lg B) := by
    have ha := hK μ hμ a t (rawLaw hR A (a := a) (b := 0) rfl) (1/B) hw hw'
      (Or.inl (fun y => by
        rw [marginal hR A _ _ (fun x => x.take a) (fun l => R l [])
          (fun x => (read_sides x).1) (slot_left _ hR A a 0), one_div, inv_mul_le_iff₀ hb]
        exact hl _))
    have hd := hK μ hμ (a+t) b (rawLaw hR A (a := a) (b := b) rfl) (1/B) hw hw'
      (Or.inr (fun y => by
        rw [marginal hR A _ _ (fun x => x.drop (a+t)) (R [])
          (fun x => (read_sides x).2) (slot_right _ hR A a b), one_div, inv_mul_le_iff₀ hb]
        exact hr _))
    rw [rawLaw_mean, one_div_one_div] at ha hd
    linarith only [ha,hd]
  have hi (a b : ℕ) :
      |slot R Q a b (noise q) - slot R P a b (noise q) - (bill q Q - bill q P)| ≤
        2*K + 2*fee (lg B) := by
    rw [split_noise q hR, split_noise q hR, abs_le]
    constructor <;> linarith only [h P a b, h Q a b, cost_nn q hR P a 0 a,
      cost_nn q hR Q a 0 a, cost_nn q hR P a b (a+t), cost_nn q hR Q a b (a+t)]
  unfold tally
  rw [← grid_const, ← grid_sub, ← grid_sub, ← grid_const, abs_le]
  constructor
  · rw [grid_const, ← mul_neg, ← grid_const]
    exact grid_mono fun a b _ _ _ _ => (abs_le.mp (hi a b)).1
  exact grid_mono fun a b _ _ _ _ => (abs_le.mp (hi a b)).2

/-! Finite conditional projections. Only the ratio on the full length
is conditioned when cancelling a distant local test. -/

def crop (i n : ℕ) (f : Word → ℝ) (x : Word) := f ((x.drop i).take n)

theorem trim (hR : Joint R) (P : Law (BitWord t)) (i c d j : ℕ) (f : Word → ℝ) :
    slot R P (i+c) (d+j) (crop i (c+t+d) f) = slot R P c d f := by
  unfold slot box
  apply sum_congr rfl
  intro w _
  congr 1
  rw [sum_words_add, sum_comm]
  apply sum_congr rfl
  intro l hl
  simp only [sum_words_add d j]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have e (u : Word) (hu : u ∈ words i) (v : Word) :
      crop i (c+t+d) f (u++l++List.ofFn w++(r++v)) = f (l++List.ofFn w++r) := by
    have h : (l++List.ofFn w++r).length = c+t+d := by
      simp [mem_words.mp hl,mem_words.mp hr, Nat.add_assoc]
    rw [crop, List.append_assoc (u++l), List.append_assoc u, ← mem_words.mp hu, List.drop_left,
      ← List.append_assoc l, ← List.append_assoc _ r, ← h, List.take_left]
  rw [← left_sum hR i l r, sum_mul]
  apply sum_congr rfl
  intro u hu
  simp only [e u hu, ← sum_mul, right_sum hR]

theorem away (R : Word → Word → ℝ) (P : Law (BitWord t)) (a b i n : ℕ)
    (f : Word → ℝ) (h : i+n ≤ a ∨ a+t ≤ i) :
    slot R P a b (crop i n f) =
      box R a b (fun l r => if i+n ≤ a then crop i n f l else crop (i-(a+t)) n f r) := by
  have e (w : BitWord t) :
      box R a b (fun l r => crop i n f (l++List.ofFn w++r)) =
        box R a b (fun l r => if i+n ≤ a then crop i n f l else crop (i-(a+t)) n f r) := by
    apply box_congr
    intro l r hl _
    split
    next hi =>
      rw [crop, crop, List.take_drop, List.take_drop, List.append_assoc,
        List.take_append_of_le_length (by omega)]
    next hi =>
      have hx : (l++List.ofFn w).length = a+t := by simp [hl]
      rw [crop, crop, List.drop_append, hx, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [slot, e, ← sum_mul, P.total, one_mul]

theorem schwarz (μ : StationaryLaw) (n : ℕ) (f g : Word → ℝ) :
    (μ.mean n (fun x => f x * g x))^2 ≤
      μ.mean n (fun x => (f x)^2) * μ.mean n (fun x => (g x)^2) := by
  simp only [StationaryLaw.mean_apply]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)) fun _ _ => by
      exact le_of_eq (by ring)

structure Design (t : ℕ) where
  μ : StationaryLaw
  R : Word → Word → ℝ
  P : Law (BitWord t)
  Q : Law (BitWord t)
  η : ℝ
  joint : Joint R
  pos : 0 < η
  fitsP : Fits μ R η P
  fitsQ : Fits μ R η Q

namespace Design

variable (D : Design t)

def Z (a : ℕ) (x : Word) := (weight D.R D.Q a x - weight D.R D.P a x) / D.μ x

def cap := (2/D.η)^2

theorem cap_pos : 0 < D.cap := by
  have := D.pos
  unfold cap
  positivity

theorem density (a : ℕ) (x : Word) (hx : a+t ≤ x.length) :
    D.μ x * D.Z a x = weight D.R D.Q a x - weight D.R D.P a x ∧
      (D.Z a x)^2 ≤ D.cap := by
  have hp := weight_le D.joint D.pos D.fitsP a x hx
  have hq := weight_le D.joint D.pos D.fitsQ a x hx
  have np := weight_nn D.joint D.P a x
  have nq := weight_nn D.joint D.Q a x
  have he := D.pos
  rcases (D.μ.nonneg x).eq_or_lt with h|h
  · rw [← h] at hp hq
    have hp' := le_antisymm (nonpos_of_mul_nonpos_right hp he) np
    have hq' := le_antisymm (nonpos_of_mul_nonpos_right hq he) nq
    simp only [Z, hp', hq', sub_self, zero_div, mul_zero, zero_pow (by decide : 2 ≠ 0),
      le_of_lt D.cap_pos, and_self]
  unfold Z cap
  refine ⟨mul_div_cancel₀ _ h.ne', sq_le_sq' ?_ ?_⟩
  · rw [le_div_iff₀ h, ← neg_div, div_mul_eq_mul_div, div_le_iff₀ he]
    linarith only [hp, mul_nonneg he.le nq, h]
  rw [div_le_iff₀ h, div_mul_eq_mul_div, le_div_iff₀ he]
  linarith only [hq, mul_nonneg he.le np, h]

theorem contrast {a b n : ℕ} (hn : n = a+t+b) (f : Word → ℝ) :
    D.μ.mean n (fun x => D.Z a x * f x) = slot D.R D.Q a b f - slot D.R D.P a b f := by
  subst n
  rw [StationaryLaw.mean_apply, ← weigh, ← weigh, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← mul_assoc, (D.density a x (by have := mem_words.mp hx; omega)).1, sub_mul]

def energy (a b : ℕ) := D.μ.mean (a+t+b) (fun x => (D.Z a x)^2)

theorem energy_le (a b : ℕ) : D.energy a b ≤ D.cap :=
  D.μ.mean_le _ fun x hx => (D.density a x (by omega)).2

theorem radius {δ : ℝ} (hd : 0 < δ) :
    ∃ c d, ∀ a b, D.energy a b ≤ D.energy c d + δ := by
  let s := Set.range (fun z : ℕ × ℕ => D.energy z.1 z.2)
  have hs : BddAbove s := ⟨D.cap, by rintro _ ⟨⟨a,b⟩,rfl⟩; exact D.energy_le a b⟩
  obtain ⟨_,⟨⟨c,d⟩,rfl⟩,hc⟩ := exists_lt_of_lt_csSup
    (show s.Nonempty from Set.range_nonempty _) (sub_lt_self (sSup s) hd)
  exact ⟨c,d,fun a b => (le_csSup hs (show D.energy a b ∈ s from ⟨(a,b),rfl⟩)).trans
    (sub_lt_iff_lt_add.mp hc).le⟩

def localZ (a c d : ℕ) := crop (a-c) (c+t+d) (D.Z c)

theorem projection {a b c d n : ℕ} (hn : n = a+t+b) (hc : c ≤ a) (hd : d ≤ b) :
    D.μ.mean n (fun x => (D.Z a x - D.localZ a c d x)^2) = D.energy a b - D.energy c d := by
  have h (P : Law (BitWord t)) :
      slot D.R P a b (D.localZ a c d) = slot D.R P c d (D.Z c) := by
    simpa only [localZ, Nat.sub_add_cancel hc, Nat.add_sub_of_le hd] using
      trim D.joint P (a-c) c d (b-d) (D.Z c)
  have e : D.μ.mean n (fun x => D.Z a x * D.localZ a c d x) = D.energy c d := by
    rw [D.contrast hn, h, h, ← D.contrast (n := c+t+d) rfl, energy]
    simp only [sq]
  have e' : D.μ.mean n (fun x => (D.localZ a c d x)^2) = D.energy c d :=
    Calibration.window_avg D.μ (fun x => (D.Z c x)^2)
      (i := a-c) (n := c+t+d) (N := n) (by omega)
  have hsq (u v : ℝ) : (u-v)^2 = u^2 - 2*(u*v) + v^2 := by ring
  simp only [hsq, avg_add, avg_sub, avg_mul, e, e']
  rw [hn]
  unfold energy
  ring

theorem distant {a b j c d n : ℕ} (hn : n = a+t+b) (hc : c ≤ j)
    (h : j+t+d ≤ a ∨ a+t+c ≤ j) :
    D.μ.mean n (fun x => D.Z a x * D.localZ j c d x) = 0 := by
  have hh : j-c+(c+t+d) ≤ a ∨ a+t ≤ j-c := by omega
  rw [D.contrast hn, localZ, away _ _ _ _ _ _ _ hh, away _ _ _ _ _ _ _ hh, sub_self]

theorem decorrelate {ρ : ℝ} (hr : 0 < ρ) :
    ∃ L : ℕ, ∀ n i j : ℕ, L ≤ i → i+t+L ≤ n → L ≤ j → j+t+L ≤ n →
      D.μ.mean n (fun x => D.Z i x * D.Z j x) ≤
        ρ + if j ∈ Icc (i-L) (i+L) then D.cap else 0 := by
  have hb := D.cap_pos
  obtain ⟨c,d,h⟩ := D.radius (show 0 < ρ^2/D.cap by positivity)
  refine ⟨c+t+d,fun n i j hi hi' hj hj' => ?_⟩
  have ei : n = i+t+(n-(i+t)) := by omega
  have ej : n = j+t+(n-(j+t)) := by omega
  have hz : D.μ.mean n (fun x => (D.Z i x)^2) ≤ D.cap :=
    D.μ.mean_le _ fun x hx => (D.density i x (by omega)).2
  have cs (f : Word → ℝ) (y : ℝ) (hy : 0 < y)
      (hf : D.μ.mean n (fun x => (f x)^2) ≤ y^2/D.cap) :
      D.μ.mean n (fun x => D.Z i x * f x) ≤ y := by
    have hcs := (schwarz D.μ n (D.Z i) f).trans
      (mul_le_mul hz hf (D.μ.mean_nonneg n fun x => sq_nonneg _) hb.le)
    rw [mul_div_cancel₀ _ hb.ne'] at hcs
    exact (le_abs_self _).trans ((sq_le_sq.mp hcs).trans_eq (abs_of_pos hy))
  split
  · refine le_add_of_nonneg_of_le hr.le (cs (D.Z j) D.cap hb ?_)
    rw [sq, mul_div_cancel_right₀ _ hb.ne']
    exact D.μ.mean_le _ fun x hx => (D.density j x (by omega)).2
  next hfar =>
    rw [mem_Icc] at hfar
    have he := D.distant (j := j) (c := c) (d := d) ei (by omega) (by omega)
    have hs := cs (fun x => D.Z j x - D.localZ j c d x) ρ hr (by
      rw [D.projection ej (by omega) (by omega)]
      exact sub_le_iff_le_add'.mpr (h _ _))
    simp only [mul_sub, avg_sub, he, sub_zero] at hs
    rwa [add_zero]

end Design

def stripe (M k : ℕ) := (range M).filter fun i => i ≤ k ∧ k-i < M

theorem stripes (M : ℕ) (f : ℕ → ℕ → ℝ) :
    grid M f = ∑ k ∈ range (2*M), ∑ i ∈ stripe M k, f (M+i) (M+(k-i)) := by
  simp only [grid, stripe, sum_filter]
  rw [sum_comm (s := range (2*M))]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have := mem_range.mp hi
  refine sum_bij (fun j _ => i+j) ?_ (fun _ _ _ _ e => Nat.add_left_cancel e) ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at *
    omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    exact ⟨k-i,mem_range.mpr hk.2.2,Nat.add_sub_of_le hk.2.1⟩
  intro j _
  simp

theorem band_card (I : Finset ℕ) (i L : ℕ) :
    ((I.filter fun j => j ∈ Icc (i-L) (i+L)).card:ℝ) ≤ 2*(L:ℝ)+1 := by
  have h : (I.filter fun j => j ∈ Icc (i-L) (i+L)) ⊆ Icc (i-L) (i+L) :=
    fun j hj => (mem_filter.mp hj).2
  have hc : (I.filter fun j => j ∈ Icc (i-L) (i+L)).card ≤ 2*L+1 :=
    (card_le_card h).trans (by rw [Nat.card_Icc]; omega)
  exact_mod_cast hc

namespace Design

variable (D : Design t)

def bundle (M k : ℕ) (x : Word) := ∑ i ∈ stripe M k, D.Z (M+i) x

theorem bundle_bound {ρ : ℝ} (hr : 0 < ρ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ k : ℕ,
      D.μ.mean (M+t+M+k) (fun x => (D.bundle M k x)^2) ≤ 2*ρ*M^2 := by
  obtain ⟨L,hL⟩ := D.decorrelate hr
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*(L:ℝ)+1)*D.cap / ρ)
  refine ⟨max N L, fun M hM k => ?_⟩
  let I := stripe M k
  let n := M+t+M+k
  let f := fun i j x => D.Z (M+i) x * D.Z (M+j) x
  have hm : (2*(L:ℝ)+1)*D.cap ≤ M*ρ := (div_le_iff₀ hr).mp
    (hN.le.trans (Nat.cast_le.mpr (le_of_max_le_left hM)))
  have hi : (I.card:ℝ) ≤ M := Nat.cast_le.mpr
    ((card_le_card (filter_subset _ _)).trans_eq (card_range M))
  have h (i : ℕ) (hi' : i ∈ I) :
      ∑ j ∈ I, D.μ.mean n (f i j) ≤ 2*M*ρ := by
    have he (j : ℕ) (hj : j ∈ I) :
        D.μ.mean n (f i j) ≤ ρ + if j ∈ Icc (i-L) (i+L) then D.cap else 0 := by
      have h₁ := (mem_filter.mp hi').2.1
      have h₂ := (mem_filter.mp hj).2.1
      have he : M+j ∈ Icc (M+i-L) (M+i+L) ↔ j ∈ Icc (i-L) (i+L) := by
        simp only [mem_Icc]; omega
      simpa only [he] using hL (M+t+M+k) (M+i) (M+j) (by omega) (by omega) (by omega) (by omega)
    refine (sum_le_sum he).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hi hr.le,
      mul_le_mul_of_nonneg_right (band_card I i L) D.cap_pos.le, hm]
  have e : D.μ.mean n (fun x => (D.bundle M k x)^2) =
      ∑ i ∈ I, ∑ j ∈ I, D.μ.mean n (f i j) := by
    simp only [bundle, sq, sum_mul_sum]
    rw [avg_sum _ _ I (fun i x => ∑ j ∈ I, f i j x)]
    exact sum_congr rfl fun i _ => avg_sum _ _ I (f i)
  rw [e]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2*(M:ℝ)*ρ)).trans_eq (by ring)

theorem score_cancel (hμ : Optimal q D.μ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      |tally D.R D.Q M (score q (q.survivor D.μ)) -
        tally D.R D.P M (score q (q.survivor D.μ))| ≤ M^2 * ε := by
  let S := score q (q.survivor D.μ)
  obtain ⟨K,hK⟩ := scoreTail q
  let A := |K|+1
  have ha : 0 < A := by unfold A; positivity
  let ρ := ε^2/(8*A)
  obtain ⟨N,hN⟩ := D.bundle_bound (show 0 < ρ by unfold ρ; positivity)
  refine ⟨N,fun M hM => ?_⟩
  have h (k : ℕ) :
      |∑ i ∈ stripe M k, (slot D.R D.Q (M+i) (M+(k-i)) S -
        slot D.R D.P (M+i) (M+(k-i)) S)| ≤ M*ε/2 := by
    let n := M+t+M+k
    let G := fun x => S x - n*C q
    have hg : D.μ.mean n (fun x => (G x)^2) ≤ A :=
      ((hK _ hμ).2 n).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
    have e (i : ℕ) (hi : i ∈ stripe M k) :
        D.μ.mean n (fun x => D.Z (M+i) x * G x) =
          slot D.R D.Q (M+i) (M+(k-i)) S - slot D.R D.P (M+i) (M+(k-i)) S := by
      have hn : n = M+i+t+(M+(k-i)) := by
        have := (mem_filter.mp hi).2.1
        unfold n; omega
      rw [D.contrast hn]
      unfold G
      rw [slot_sub, slot_sub, slot_const D.joint, slot_const D.joint]
      ring
    rw [← sum_congr rfl e, ← avg_sum _ _ _ (fun i x => D.Z (M+i) x * G x)]
    simp only [← sum_mul]
    have hh := (schwarz D.μ n (D.bundle M k) G).trans (mul_le_mul (hN M hM k) hg
      (D.μ.mean_nonneg _ fun x => sq_nonneg _) (by unfold ρ; positivity))
    have ee : 2*ρ*(M:ℝ)^2*A = (M*ε/2)^2 := by unfold ρ; field_simp; ring
    rw [ee] at hh
    exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity))
  unfold tally
  rw [← grid_sub, stripes]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k _ => h k).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

end Design

theorem tally_score (q : DeletionRate) (S : StationaryLaw) (R : Word → Word → ℝ)
    (P : Law (BitWord t)) (M : ℕ) :
    tally R P M (score q S) = tally R P M (pay q S) - tally R P M (noise q) := by
  change tally R P M (fun x => pay q S x - noise q x) = _
  simp only [tally, slot_sub, grid_sub]

theorem combine {u v p r x A F ε : ℝ} (M : ℕ) (hm : 0 < M)
    (hs : |(u-p)-(v-r)| ≤ M^2 * ε)
    (hn : |p-r-M^2*x| ≤ M^2 * A) (hp : |u-v| ≤ M^2 * F) :
    |x| ≤ A + F + ε := by
  have h : 0 < (M:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h]
  rw [abs_le] at hs hn hp ⊢
  constructor <;> linarith only [hs,hn,hp]

end Pads

open Pads

theorem gapBill (q : DeletionRate) : GapBill q := by
  obtain ⟨K,hK⟩ := noise_bound q
  let L := max (2*K) (tariff q)
  refine ⟨L, (tariff_pos q).trans_le (le_max_right ..), ?_⟩
  intro μ hμ t P Q R η B hR he he' hB hP hQ hl hr
  let D : Design t := ⟨μ,R,P,Q,η,hR,he,hP,hQ⟩
  have h : |bill q Q - bill q P| ≤
      2*K + 2*fee (lg B) + 2 * gapTV q P Q * rangeFee q t η := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N,hN⟩ := D.score_cancel hμ hε
    let M := N+1
    have hs := hN M (Nat.le_succ _)
    rw [tally_score, tally_score] at hs
    exact combine M (Nat.succ_pos _) hs (hK μ hμ R hR B hB hl hr P Q M)
      (price_bound hμ hR he he' hP hQ M)
  have ht : 0 ≤ gapTV q P Q := div_nonneg (Packet.variation_nonneg _) (by norm_num)
  exact h.trans (add_le_add (add_le_add (le_max_left ..) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)) le_rfl) (by positivity)))

end
end DeletionCapacity.Structural
