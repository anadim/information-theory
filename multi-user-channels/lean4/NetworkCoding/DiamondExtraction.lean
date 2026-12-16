module

public import NetworkCoding.DiamondCoupling
public import K2.BoolAndTransfer.Achievability

@[expose] public section

/-!
Finite-block private-message extraction. A low log-loss reader gives a short list.
A random tag separates candidates; one tag class is retained, so no side
information is actually sent. After doing this on each arm, bin the neighbors
of every high-degree row. This implements the needed binning on the original
block, without assuming a general broadcast coding theorem.
-/

noncomputable section

namespace NetworkCoding.Diamond

open K2.BoolAndTransfer Finset Real
open scoped Classical

variable {I J V : Type} [Fintype J] [DecidableEq J] [Fintype V]

private lemma tag_collision {T : ℕ} [NeZero T] {i j : J} (h : i ≠ j) :
    (∑ φ : J → Fin T, if φ i = φ j then (1 : ℝ) else 0) =
      (Fintype.card (J → Fin T) : ℝ) / T := by
  let c (φ : J → Fin T) : ℝ := if φ i = φ j then 1 else 0
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  rw [eq_div_iff hT.ne', mul_comm]
  calc
    _ = ∑ d : Fin T, ∑ φ : J → Fin T, c (φ + Pi.single i d) := by
      have hs (d : Fin T) : ∑ φ : J → Fin T, c (φ + Pi.single i d) = ∑ φ, c φ :=
        Equiv.sum_comp (Equiv.addRight (Pi.single i d : J → Fin T)) c
      simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      have hs (φ : J → Fin T) : ∑ d : Fin T, c (φ + Pi.single i d) = 1 := by
        simp only [c, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm,
          add_zero, ← eq_sub_iff_add_eq']
        simp
      simp [hs]

variable {T : ℕ}

private def clash (R : Reader V J) (φ : J → Fin T) (j : J) (v : V) : ℝ :=
  ∑ i ∈ univ.erase j, R.q v i * (if φ i = φ j then 1 else 0)

omit [Fintype V] in
private lemma clash_nonneg (R : Reader V J) (φ : J → Fin T) (j : J) (v : V) :
    0 ≤ clash R φ j v :=
  sum_nonneg fun i _ => mul_nonneg (R.nonneg _ _) (by split <;> norm_num)

omit [Fintype V] in
private lemma sum_clash [NeZero T] (R : Reader V J) (j : J) (v : V) :
    (∑ φ : J → Fin T, clash R φ j v) ≤ (Fintype.card (J → Fin T) : ℝ) / T := by
  unfold clash
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl (fun i hi => congrArg (fun z => R.q v i * z)
    (tag_collision (T := T) (mem_erase.mp hi).1)), ← sum_mul]
  exact mul_le_of_le_one_left (by positivity)
    ((sum_le_univ_sum_of_nonneg (R.nonneg v)).trans (R.budget v))

private lemma good_tag [NeZero T] (E : Finset I) (a : I → J) (P : I → FinDist V)
    (R : Reader V J) :
    ∃ φ : J → Fin T, ∑ e ∈ E, ∑ v, (P e).p v * clash R φ (a e) v ≤ (E.card : ℝ) / T := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  let C := (Fintype.card (J → Fin T) : ℝ)
  have h (e : I) : (∑ φ : J → Fin T, ∑ v, (P e).p v * clash R φ (a e) v) ≤ C / T := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ v, (P e).p v * (C / T) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_clash R _ _) ((P e).nonneg _)
      _ = _ := by rw [← sum_mul, FinDist.sum_eq_one, one_mul]
  have hall :
      (∑ φ : J → Fin T, ∑ e ∈ E, ∑ v, (P e).p v * clash R φ (a e) v) ≤
        ∑ _φ : J → Fin T, (E.card : ℝ) / T := by
    rw [sum_comm]
    refine (sum_le_sum (s := E) fun e _ => h e).trans_eq ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, C]
    ring
  obtain ⟨φ, _, hφ⟩ := exists_le_of_sum_le univ_nonempty hall
  exact ⟨φ, hφ⟩

private lemma half_good (E : Finset I) (g : I → ℝ) (t : ℝ) (ht : 0 < t)
    (hg : ∀ e, 0 ≤ g e) (h : ∑ e ∈ E, g e ≤ E.card * t / 2) :
    E.card ≤ 2 * (E.filter fun e => g e ≤ t).card := by
  have hs : ∑ _e ∈ E.filter (fun e => ¬ g e ≤ t), t ≤ ∑ e ∈ E, g e :=
    (sum_le_sum (fun e he => (lt_of_not_ge (mem_filter.mp he).2).le)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hg e)
  rw [sum_const, nsmul_eq_mul] at hs
  have ha : 2 * (E.filter (fun e => ¬ g e ≤ t)).card ≤ E.card := by
    have : 2 * ((E.filter (fun e => ¬ g e ≤ t)).card : ℝ) ≤ E.card :=
      (mul_le_mul_iff_left₀ ht).mp (by linarith)
    exact_mod_cast this
  have := card_filter_add_card_filter_not (s := E) (fun e => g e ≤ t)
  omega

omit [Fintype V] in
private lemma recover [Nonempty J] (R : Reader V J) (φ : J → Fin T) (b : Fin T)
    (r : ℝ) :
    ∃ d : V → J, ∀ j, φ j = b → ∀ v, 1 - (if d v = j then (1 : ℝ) else 0) ≤
        (if R.miss j r v = true then 1 else 0) + exp r * clash R φ j v := by
  let good (v : V) (i : J) := φ i = b ∧ exp (-r) ≤ R.q v i
  let d (v : V) := if h : ∃ i, good v i then h.choose else Classical.arbitrary J
  refine ⟨d, fun j hj v => ?_⟩
  have hc := mul_nonneg (exp_pos r).le (clash_nonneg R φ j v)
  have hd : (0 : ℝ) ≤ (if R.miss j r v = true then 1 else 0) := by split <;> norm_num
  by_cases h : d v = j
  · rw [ite_eq_left h]; linarith
  rw [ite_eq_right h]
  by_cases hv : exp (-r) ≤ R.q v j
  · have hex : ∃ i, good v i := ⟨j, hj, hv⟩
    have hm : good v (d v) := by rw [show d v = hex.choose by simp [d, hex]]; exact hex.choose_spec
    have hcl : exp (-r) ≤ clash R φ j v := by
      refine hm.2.trans ?_
      unfold clash
      have hs := single_le_sum (s := univ.erase j)
        (f := fun i => R.q v i * (if φ i = φ j then (1 : ℝ) else 0))
        (fun i _ => mul_nonneg (R.nonneg _ _) (by split <;> norm_num))
        (mem_erase.mpr ⟨h, mem_univ (d v)⟩)
      rwa [ite_eq_left (hm.1.trans hj.symm), mul_one] at hs
    have hc' := mul_le_mul_of_nonneg_left hcl (exp_pos r).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hc'
    linarith
  · have hh : R.miss j r v = true := decide_eq_true (lt_of_not_ge hv)
    rw [ite_eq_left hh]
    linarith

/-- Deterministic thinning on one shore, valid with repeated target indices.
The error bound holds separately for every retained edge. -/
theorem thin [Nonempty J] (E : Finset I) (a : I → J) (P : I → FinDist V)
    (R : Reader V J) {r ε : ℝ}
    (hT : 0 < T) (hsize : 4 * exp r ≤ ε * T)
    (h : ∀ e ∈ E, ((P e).map (R.miss (a e) r)).p true ≤ ε / 2) :
    ∃ S ⊆ E, E.card ≤ 2 * T * S.card ∧ ∃ d : V → J,
      ∀ e ∈ S, 1 - ε ≤ ((P e).map d).p (a e) := by
  let _ : NeZero T := ⟨hT.ne'⟩
  have hp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨φ, hφ⟩ := good_tag (T := T) E a P R
  let g e := ∑ v, (P e).p v * clash R φ (a e) v
  let S := E.filter fun e => g e ≤ 2 / T
  have hs : E.card ≤ 2 * S.card := half_good E g _ (by positivity : (0 : ℝ) < 2 / T)
    (fun e => sum_nonneg fun v _ => mul_nonneg ((P e).nonneg _) (clash_nonneg _ _ _ _))
    (hφ.trans_eq (by ring))
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := univ) (f := fun e => φ (a e)) (b := (S.card : ℝ) / T)
    (fun _ _ => mem_univ _) univ_nonempty (by
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'])
  let U := S.filter fun e => φ (a e) = b
  have hu : S.card ≤ T * U.card := by
    have : (S.card : ℝ) ≤ (T : ℝ) * U.card := by
      rw [mul_comm]; exact (div_le_iff₀ hp).mp hb
    exact_mod_cast this
  obtain ⟨d, hd⟩ := recover R φ b r
  refine ⟨U, (filter_subset _ _).trans (filter_subset _ _), ?_, d, ?_⟩
  · rw [mul_assoc]; exact hs.trans (Nat.mul_le_mul_left _ hu)
  intro e he
  obtain ⟨heS, heφ⟩ := mem_filter.mp he
  obtain ⟨heE, hg⟩ := mem_filter.mp heS
  have hsum := sum_le_sum (s := univ) fun v _ =>
    mul_le_mul_of_nonneg_left (hd _ heφ v) ((P e).nonneg v)
  simp only [mul_sub, mul_one, sum_sub_distrib, FinDist.sum_eq_one, mul_add,
    sum_add_distrib, ← map_mass] at hsum
  have hcl : exp r * g e ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hg (exp_pos r).le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hp]; linarith
  simp only [g, mul_sum] at hcl
  simp_rw [mul_left_comm (exp r)] at hcl
  linarith [h e heE]

variable {A B : ℕ}

private lemma rows (E : Finset (Fin A × Fin B)) (ha : 0 < A) (he : 0 < E.card) :
    ∃ (S : Finset (Fin A)) (D : ℕ) (N : Fin A → Finset (Fin B)),
      0 < S.card ∧ 0 < D ∧ E.card ≤ 2 * S.card * B ∧ E.card ≤ 2 * A * D ∧
      ∀ a ∈ S, (N a).card = D ∧ ∀ b ∈ N a, (a,b) ∈ E := by
  let M (a : Fin A) := univ.filter fun b => (a,b) ∈ E
  let r := (E.card : ℝ) / (2 * A)
  let D := ⌈r⌉₊
  let S := univ.filter fun a => D ≤ (M a).card
  have hp : (0 : ℝ) < A := Nat.cast_pos.mpr ha
  have hd : 0 < D := Nat.ceil_pos.mpr (by dsimp [r]; positivity)
  have hD : E.card ≤ 2 * A * D := by
    have : (E.card : ℝ) ≤ (D : ℝ) * (2 * A) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil r)
    rw [mul_comm] at this
    exact_mod_cast this
  have hM : ∑ a, ((M a).card : ℝ) = E.card := by
    have eq (a) : ((M a).card : ℝ) = ∑ b, if (a,b) ∈ E then (1 : ℝ) else 0 :=
      (sum_boole _ _).symm
    simp_rw [eq]
    rw [← Fintype.sum_prod_type (fun p => if p ∈ E then (1 : ℝ) else 0), sum_boole]
    simp
  have hr (a) : ((M a).card : ℝ) ≤ (if D ≤ (M a).card then (B : ℝ) else 0) + r := by
    split_ifs with h
    · have : (M a).card ≤ B := by simpa using card_le_univ (M a)
      exact le_add_of_le_of_nonneg (by exact_mod_cast this) (by dsimp [r]; positivity)
    · rw [zero_add]
      exact le_of_not_ge (fun H => h (Nat.ceil_le.mpr H))
  have hS : E.card ≤ 2 * S.card * B := by
    have h := sum_le_sum (s := univ) (fun a _ => hr a)
    rw [hM, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    have hhalf : (A : ℝ) * r = E.card / 2 := by dsimp [r]; field_simp
    rw [hhalf] at h
    change (E.card : ℝ) ≤ S.card * (B : ℝ) + E.card / 2 at h
    have : (E.card : ℝ) ≤ 2 * (S.card : ℝ) * B := by linarith
    exact_mod_cast this
  have hsub (a) : ∃ N : Finset (Fin B), a ∈ S → N ⊆ M a ∧ N.card = D := by
    by_cases h : a ∈ S
    · obtain ⟨N, hN, hn⟩ := exists_subset_card_eq (mem_filter.mp h).2
      exact ⟨N, fun _ => ⟨hN, hn⟩⟩
    · exact ⟨∅, fun ha => (h ha).elim⟩
  choose N hN using hsub
  refine ⟨S, D, N, ?_, hd, hS, hD, fun a h => ⟨(hN a h).2, fun b hb =>
    (mem_filter.mp ((hN a h).1 hb)).2⟩⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero, zero_mul] at hS
  omega

private lemma bins (S : Finset (Fin A)) {D : ℕ} (N : Fin A → Finset (Fin B))
    (hS : 0 < S.card) (hD : 0 < D) (hN : ∀ a ∈ S, (N a).card = D)
    (ht : 0 < T) (hs : log (A : ℝ) + log (B : ℝ) < T) :
    ∃ (L : ℕ) (d : Fin B → Fin L), 0 < L ∧ D ≤ 2 * T * L ∧
      ∀ a ∈ S, ∀ l : Fin L, ∃ b ∈ N a, d b = l := by
  let L := max 1 (D / T)
  have hL : 0 < L := Nat.one_pos.trans_le (le_max_left _ _)
  have hcost : D ≤ 2 * T * L := by
    have h1 := Nat.mul_le_mul_left T (show D / T ≤ L from le_max_right _ _)
    have h2 := Nat.mul_le_mul_left T (show 1 ≤ L from hL)
    have := Nat.div_add_mod D T
    rw [mul_assoc]
    have := Nat.mod_lt D ht
    omega
  rcases (show L = 1 ∨ 2 ≤ L by omega) with h | h
  · rw [h] at hcost
    refine ⟨1, fun _ => 0, Nat.one_pos, hcost, fun a ha l => ?_⟩
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (N a).card by rwa [hN a ha])
    exact ⟨b, hb, Subsingleton.elim _ _⟩
  have hl : L = D / T := by dsimp [L] at *; omega
  have hlt : L * T ≤ D := by rw [hl]; exact Nat.div_mul_le_self _ _
  have hA : S.card ≤ A := by simpa using card_le_univ S
  obtain ⟨a, ha⟩ := card_pos.mp hS
  have hB : D ≤ B := by simpa [hN a ha] using card_le_univ (N a)
  have hLB : L ≤ B := hl ▸ (Nat.div_le_self D T).trans hB
  have ha' : 0 < A := hS.trans_le hA
  have hb' : 0 < B := hD.trans_le hB
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpw : (1 - 1 / (L : ℝ))^D ≤ exp (-(T : ℝ)) := by
    have hz : 0 ≤ 1 - 1 / (L : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1) hx |>.trans (by norm_num))
    have he := pow_le_pow_left₀ hz (show (1 : ℝ) - 1 / L ≤ exp (-(1 / (L : ℝ))) by
      linarith [add_one_le_exp (-(1 / (L : ℝ)))]) D
    rw [← exp_nat_mul] at he
    apply he.trans
    rw [exp_le_exp, mul_neg, neg_le_neg_iff, ← mul_div_assoc, mul_one, le_div_iff₀ hp, mul_comm]
    exact_mod_cast hlt
  have hsmall : S.card * (L : ℝ) * (1 - 1 / (L : ℝ))^D < 1 := by
    calc
      _ ≤ S.card * (L : ℝ) * exp (-(T : ℝ)) :=
        mul_le_mul_of_nonneg_left hpw (by positivity)
      _ ≤ (A : ℝ) * B * exp (-(T : ℝ)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul hA hLB) (exp_pos _).le
      _ < 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _), ← log_lt_log_iff (by positivity)
          (exp_pos _), log_mul (by positivity) (by positivity), log_exp]
        exact hs
  obtain ⟨d, hd⟩ := exists_good_bin_map S N D L hN h hsmall
  exact ⟨L, d, hL, hcost, hd⟩

/-- A large bipartite edge set supports two independent message sets.
This includes the cases when either of the delivered rates is zero. -/
theorem rectangle (E : Finset (Fin A × Fin B)) (ha : 0 < A) (he : 0 < E.card)
    (ht : 0 < T) (hs : log (A : ℝ) + log (B : ℝ) < T) :
    ∃ (U L : ℕ) (p : Fin U → Fin L → Fin A × Fin B)
      (d : Fin A → Fin U) (d' : Fin B → Fin L),
      0 < U ∧ 0 < L ∧ E.card ≤ 2 * U * B ∧ E.card ≤ 4 * A * T * L ∧
      ∀ u l, p u l ∈ E ∧ d (p u l).1 = u ∧ d' (p u l).2 = l := by
  obtain ⟨S, D, N, hS, hD, h1, h2, hN⟩ := rows E ha he
  obtain ⟨L, d', hL, hcost, hd'⟩ := bins S N hS hD (fun a h => (hN a h).1) ht hs
  let e := S.equivFin
  let d (a : Fin A) := if h : a ∈ S then e ⟨a, h⟩ else ⟨0, hS⟩
  choose b hb using fun (u : Fin S.card) => hd' (e.symm u).1 (e.symm u).2
  refine ⟨S.card, L, fun u l => ((e.symm u).1, b u l), d, d', hS, hL, h1, ?_,
    fun u l => ⟨(hN _ (e.symm u).2).2 _ (hb u l).1, ?_, (hb u l).2⟩⟩
  · exact h2.trans ((Nat.mul_le_mul_left _ hcost).trans_eq (by ring))
  · simp [d, (e.symm u).2]

end NetworkCoding.Diamond

end
