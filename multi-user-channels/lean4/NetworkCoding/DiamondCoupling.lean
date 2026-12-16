module

public import K2.BoolAndTransfer.Entropy

@[expose] public section

/-!
The transport step for a primitive diamond. The reference word has independent,
not necessarily identically distributed, letters. The other word is conditioned
on one relay index. We construct the sequential maximal coupling recursively;
in particular there is no assumption that the conditioned letters are independent.
Log likelihoods in the transport calculation are in nats.
-/

noncomputable section

namespace NetworkCoding.Diamond

open K2.BoolAndTransfer Finset Real
open scoped Classical

private lemma pinsker_scalar (x : ℝ) (hx : 0 < x) :
    3 / 2 * (x - 1)^2 / (x + 2) ≤ x * log x + 1 - x := by
  let g (y : ℝ) := log y - 3 / 2 + 27 / 2 / (y + 2)^2
  have dg (y : ℝ) (hy : 0 < y) : HasDerivAt g (y⁻¹ - 27 / (y + 2)^3) y := by
    have d := ((hasDerivAt_log hy.ne').sub_const (3 / 2)).add
      ((hasDerivAt_const y (27 / 2 : ℝ)).div (((hasDerivAt_id' y).add_const 2).pow 2)
        (by simp only [Pi.pow_apply]; positivity))
    convert d using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have mg : MonotoneOn g (Set.Ioi 0) := by
    have hd : DifferentiableOn ℝ g (Set.Ioi 0) :=
      fun y hy => (dg y hy).differentiableAt.differentiableWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuousOn
      (hd.mono interior_subset)
    intro y hy
    have hp : 0 < y := interior_subset hy
    rw [(dg y hp).deriv, sub_nonneg, inv_eq_one_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ y + 8 by linarith)]
  let f (y : ℝ) := y * log y + 1 - y - 3 / 2 * (y - 1)^2 / (y + 2)
  have df (y : ℝ) (hy : 0 < y) : HasDerivAt f (g y) y := by
    have d := ((((hasDerivAt_id' y).mul (hasDerivAt_log hy.ne')).add_const 1).sub
      (hasDerivAt_id' y)).sub (((((hasDerivAt_id' y).sub_const 1).pow 2).const_mul
        (3 / 2)).div ((hasDerivAt_id' y).add_const 2) (by positivity))
    convert d using 1
    dsimp [g]
    field_simp
    ring
  have hd : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun y hy => (df y hy).differentiableAt.differentiableWithinAt
  have g1 : g 1 = 0 := by norm_num [g]
  have f1 : f 1 = 0 := by norm_num [f]
  change 0 < x at hx
  suffices f 1 ≤ f x by
    rw [f1] at this
    exact sub_nonneg.mp this
  rcases le_total x 1 with h | h
  · have d := hd.mono (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ a => a.1)
    have hm : AntitoneOn f (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) d.continuousOn (d.mono interior_subset)
      intro y hy
      have a : y ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hy
      rw [(df y a.1).deriv, ← g1]
      exact mg a.1 zero_lt_one a.2
    exact hm ⟨hx, h⟩ ⟨zero_lt_one, le_rfl⟩ h
  · have d := hd.mono (show Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 from fun _ a => lt_of_lt_of_le zero_lt_one a)
    have hm : MonotoneOn f (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) d.continuousOn (d.mono interior_subset)
      intro y hy
      have a : 1 ≤ y := interior_subset hy
      have b := lt_of_lt_of_le zero_lt_one a
      rw [(df y b).deriv, ← g1]
      exact mg zero_lt_one b a
    exact hm le_rfl h h

private lemma pinsker_atom {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hac : 0 < u → 0 < v) (t : ℝ) :
    t * ((u + v) / 2 - min u v) ≤
      u * log (u / v) - u + v + t^2 * (u + 2*v) / 24 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [min_eq_left hv]
    nlinarith only [hv, mul_nonneg hv (sq_nonneg (t - 3))]
  have h' := hac h
  have a := mul_le_mul_of_nonneg_right (pinsker_scalar _ (div_pos h h')) hv
  have b : 3 / 2 * (u - v)^2 / (u + 2*v) ≤ u * log (u / v) - u + v := by
    convert a using 1 <;> field_simp
    ring
  refine le_trans ?_ (add_le_add_left b _)
  rcases le_total u v with hle | hle
  · rw [min_eq_left hle]
    field_simp
    nlinarith only [sq_nonneg (t * (u + 2*v) - 6 * (v - u))]
  · rw [min_eq_right hle]
    field_simp
    nlinarith only [sq_nonneg (t * (u + 2*v) - 6 * (u - v))]

variable {Y J X : Type} [Fintype Y] [Fintype J] [Fintype X]

/-- The one-step coupling puts the full overlap on the diagonal, then matches
the two disjoint remainders. The last bound is Pinsker in its linearized form,
simultaneously for all slopes `t`. -/
theorem maximal_pinsker [DecidableEq Y] (p q : FinDist Y)
    (hac : ∀ a, 0 < p.p a → 0 < q.p a) :
    ∃ C : Y → Y → ℝ, (∀ a b, 0 ≤ C a b) ∧ (∀ a, ∑ b, C a b = p.p a) ∧
      (∀ b, ∑ a, C a b = q.p b) ∧ (∀ a, C a a = min (p.p a) (q.p a)) ∧
      ∀ t : ℝ, (∑ a, ∑ b, C a b * (if a = b then 0 else t)) ≤
        (∑ a, p.p a * log (p.p a / q.p a)) + t^2 / 8 := by
  let m a := min (p.p a) (q.p a)
  let u a := p.p a - m a
  let v a := q.p a - m a
  let r := 1 - ∑ a, m a
  have hu (a) : 0 ≤ u a := sub_nonneg.mpr (min_le_left _ _)
  have hv (a) : 0 ≤ v a := sub_nonneg.mpr (min_le_right _ _)
  have su : ∑ a, u a = r := by simp [u, sum_sub_distrib, p.sum_eq_one, r]
  have sv : ∑ a, v a = r := by simp [v, sum_sub_distrib, q.sum_eq_one, r]
  have hr : 0 ≤ r := su ▸ sum_nonneg (fun a _ => hu a)
  let C a b := (if a = b then m a else 0) + u a * v b / r
  have row (a) : ∑ b, C a b = p.p a := by
    simp only [C, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div, ← mul_sum, sv]
    rcases hr.eq_or_lt with h | h
    · have h0 : u a ≤ r := su ▸ single_le_sum (fun b _ => hu b) (mem_univ a)
      simp [← h]
      linarith [show u a = p.p a - m a from rfl, hu a]
    · rw [mul_div_cancel_right₀ _ h.ne']
      dsimp [u]; ring
  have col (b) : ∑ a, C a b = q.p b := by
    simp only [C, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div, ← sum_mul, su]
    rcases hr.eq_or_lt with h | h
    · have h0 : v b ≤ r := sv ▸ single_le_sum (fun a _ => hv a) (mem_univ b)
      simp [← h]
      linarith [show v b = q.p b - m b from rfl, hv b]
    · rw [mul_comm r, mul_div_cancel_right₀ _ h.ne']
      dsimp [v]; ring
  have diag (a) : C a a = m a := by
    rcases le_total (p.p a) (q.p a) with h | h
    · simp [C, u, m, min_eq_left h]
    · simp [C, v, m, min_eq_right h]
  refine ⟨C, fun a b => add_nonneg ?_ (div_nonneg (mul_nonneg (hu a) (hv b)) hr),
    row, col, diag, fun t => ?_⟩
  · split
    · exact le_min (p.nonneg _) (q.nonneg _)
    · exact le_rfl
  have step (a : Y) : (∑ b, C a b * (if a = b then 0 else t)) = (p.p a - m a) * t := by
    have h (b) : C a b * (if a = b then 0 else t) =
        C a b * t - if a = b then C a b * t else 0 := by split <;> ring
    simp [h, sum_sub_distrib, ← sum_mul, row, diag, sub_mul]
  have hs := sum_le_sum (s := univ) fun a _ =>
    pinsker_atom (p.nonneg a) (q.nonneg a) (hac a) t
  change (∑ a, t * ((p.p a + q.p a) / 2 - m a)) ≤ _ at hs
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div,
    p.sum_eq_one, q.sum_eq_one] at hs
  simp only [step, ← sum_mul, sum_sub_distrib, p.sum_eq_one]
  linarith

abbrev Word (Y : Type) (n : ℕ) := Fin n → Y

def ham [DecidableEq Y] {n : ℕ} (u v : Word Y n) : ℝ :=
  ∑ i, if u i = v i then (0 : ℝ) else 1

variable [DecidableEq J] [DecidableEq Y]

omit [DecidableEq Y] in
private lemma expect_cons {n : ℕ} (P : Fin (n+1) → FinDist Y)
    (g : Word Y (n+1) → ℝ) :
    ∑ w, (FinDist.pi P).p w * g w =
      ∑ a, (P 0).p a * ∑ w, (FinDist.pi (fun i : Fin n => P i.succ)).p w * g (Fin.cons a w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y)), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change (∏ i, (P i).p ((Fin.cons a w : Word Y (n+1)) i)) * g (Fin.cons a w) = _
  rw [Fin.prod_univ_succ]
  simp [FinDist.pi, mul_assoc]

lemma map_mass {A : Type} [Fintype A] (p : FinDist A) (f : A → J) (j : J) :
    (p.map f).p j = ∑ a, p.p a * (if f a = j then (1 : ℝ) else 0) := by
  simp [FinDist.map, sum_filter]

def meanHam {n : ℕ} (L : FinDist (Word Y n × Word Y n)) : ℝ :=
  ∑ u, ∑ v, L.p (u,v) * ham u v

omit [DecidableEq Y] in
private lemma sum_cons {n : ℕ} (g : Word Y (n+1) → ℝ) :
    ∑ u, g u = ∑ a, ∑ u : Word Y n, g (Fin.cons a u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y)), Fintype.sum_prod_type]
  rfl

/-- The tail coupling is selected by the old head alone. Its second
marginal is the same for every head, so the fresh word is still product. -/
private lemma join_coupling {n : ℕ} (p q : FinDist Y) (ν : FinDist (Word Y n))
    (C : Y → Y → ℝ) (hc : ∀ a b, 0 ≤ C a b) (row : ∀ a, ∑ b, C a b = p.p a)
    (col : ∀ b, ∑ a, C a b = q.p b) (K : Y → FinDist (Word Y n × Word Y n))
    (hK : ∀ a, (K a).snd = ν) :
    ∃ L : FinDist (Word Y (n+1) × Word Y (n+1)),
      (∀ a u, L.fst.p (Fin.cons a u) = p.p a * (K a).fst.p u) ∧
      (∀ b v, L.snd.p (Fin.cons b v) = q.p b * ν.p v) ∧
      ∀ t : ℝ, t * meanHam L = (∑ a, ∑ b, C a b * (if a = b then 0 else t)) +
        ∑ a, p.p a * (t * meanHam (K a)) := by
  let l (x y : Word Y (n+1)) := C (x 0) (y 0) * (K (x 0)).p (Fin.tail x, Fin.tail y)
  have step (a b : Y) (u v : Word Y n) :
      l (Fin.cons a u) (Fin.cons b v) = C a b * (K a).p (u,v) := by simp [l]
  have left (a : Y) (u : Word Y n) : ∑ y, l (Fin.cons a u) y = p.p a * (K a).fst.p u := by
    rw [sum_cons]
    simp only [step, ← mul_sum, ← sum_mul, row]
    rfl
  let L : FinDist (Word Y (n+1) × Word Y (n+1)) := {
    p := fun z => l z.1 z.2
    nonneg := fun _ => mul_nonneg (hc _ _) (FinDist.nonneg _ _)
    sum_eq_one := by
      rw [Fintype.sum_prod_type, sum_cons]
      simp only [left, ← mul_sum, FinDist.sum_eq_one, mul_one] }
  refine ⟨L, left, ?_, fun t => ?_⟩
  · intro b v
    have hk (a) : ∑ u, (K a).p (u,v) = ν.p v := congrArg (fun ρ => ρ.p v) (hK a)
    change ∑ x, l x (Fin.cons b v) = _
    rw [sum_cons]
    simp only [step, ← mul_sum, hk, ← sum_mul, col]
  have inner (a b : Y) :
      (∑ u : Word Y n, ∑ v : Word Y n, l (Fin.cons a u) (Fin.cons b v) *
        ham (Fin.cons a u) (Fin.cons b v)) =
        C a b * (if a = b then 0 else 1) + C a b * meanHam (K a) := by
    have ht : ∑ u, ∑ v, (K a).p (u,v) = 1 := (K a).fst.sum_eq_one
    simp only [step, ham, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_add, mul_assoc, sum_add_distrib, ← mul_sum, ← sum_mul, ht, one_mul, meanHam]
  have hcost : meanHam L = (∑ a, ∑ b, C a b * (if a = b then 0 else 1)) +
      ∑ a, p.p a * meanHam (K a) := by
    change (∑ x, ∑ y, l x y * ham x y) = _
    rw [sum_cons, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [sum_cons (n := n) (Y := Y)]
    rw [sum_comm]
    simp only [inner, sum_add_distrib, ← sum_mul, row]
  rw [hcost, mul_add]
  simp only [mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split <;> ring
  · exact sum_congr rfl fun a _ => mul_left_comm _ _ _

/-- Couple the product law conditioned on `f = j` to a fresh product draw
by maximally coupling each next letter. The old marginal is stated after
multiplication by the fiber mass, so zero-probability prefixes are harmless.
The same joint law satisfies the transport inequality at every slope. -/
theorem sequential_coupling {n : ℕ} (P : Fin n → FinDist Y)
    (f : Word Y n → J) (j : J) :
    ∃ L : FinDist (Word Y n × Word Y n),
      (∀ u, ((FinDist.pi P).map f).p j * L.fst.p u =
        if f u = j then (FinDist.pi P).p u else 0) ∧
      L.snd = FinDist.pi P ∧
      (0 < ((FinDist.pi P).map f).p j → ∀ t : ℝ, t * meanHam L ≤
        n * t^2 / 8 - log (((FinDist.pi P).map f).p j)) := by
  induction n with
  | zero =>
    let ν := FinDist.pi P
    refine ⟨ν.prod ν, fun u => ?_, ν.prod_snd ν, fun hp t => ?_⟩
    · have hf (v : Word Y 0) : f v = f u := congrArg f (Subsingleton.elim _ _)
      rw [FinDist.prod_fst, map_mass]
      simp only [hf, ← sum_mul, FinDist.sum_eq_one, one_mul]
      split <;> simp [ν]
    · simpa [meanHam, ham] using log_nonpos hp.le (((FinDist.pi P).map f).le_one j)
  | succ n ih =>
    let Q := fun i : Fin n => P i.succ
    let F (a : Y) (u : Word Y n) := f (Fin.cons a u)
    let m (a : Y) := ((FinDist.pi Q).map (F a)).p j
    let r := ((FinDist.pi P).map f).p j
    by_cases hp : 0 < r
    case neg =>
      let ν := FinDist.pi P
      refine ⟨ν.prod ν, fun u => ?_, ν.prod_snd ν, fun h => (hp h).elim⟩
      have h0 : (ν.map f).p j = 0 := le_antisymm (le_of_not_gt hp) ((ν.map f).nonneg j)
      rw [h0, zero_mul]
      split_ifs with hu
      · exact (ν.nonneg u).antisymm ((single_le_sum (fun i _ => ν.nonneg i)
          (mem_filter.mpr ⟨mem_univ u, hu⟩)).trans_eq h0)
      · rfl
    have hr : r = ∑ a, (P 0).p a * m a := by
      dsimp only [r, m]
      simp_rw [map_mass]
      exact expect_cons P (fun w => if f w = j then 1 else 0)
    let p : FinDist Y := {
      p := fun a => (P 0).p a * m a / r
      nonneg := fun a => div_nonneg (mul_nonneg ((P 0).nonneg a)
        (((FinDist.pi Q).map (F a)).nonneg j)) hp.le
      sum_eq_one := by rw [← sum_div, ← hr, div_self hp.ne'] }
    have pos (a) (ha : 0 < p.p a) : 0 < (P 0).p a ∧ 0 < m a := by
      constructor
      · exact ((P 0).nonneg a).lt_of_ne (fun h => by simp [p, ← h] at ha)
      · have hm : 0 ≤ m a := ((FinDist.pi Q).map (F a)).nonneg j
        exact hm.lt_of_ne (fun h => by simp [p, ← h] at ha)
    obtain ⟨C, hc, row, col, _, hd⟩ := maximal_pinsker p (P 0) (fun a h => (pos a h).1)
    choose K hfst hsnd hcost using fun a => ih Q (F a)
    obtain ⟨L, left, right, cost⟩ := join_coupling p (P 0) (FinDist.pi Q) C hc row col K hsnd
    have hcons (a : Y) (u : Word Y n) :
        (FinDist.pi P).p (Fin.cons a u) = (P 0).p a * (FinDist.pi Q).p u := by
      simp [FinDist.pi, Fin.prod_univ_succ, Q]
    refine ⟨L, ?_, ?_, fun _ t => ?_⟩
    · intro x
      obtain ⟨⟨a,u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Y)).surjective x
      change r * L.fst.p (Fin.cons a u) = if F a u = j then (FinDist.pi P).p (Fin.cons a u) else 0
      have hscale : r * p.p a = (P 0).p a * m a := mul_div_cancel₀ _ hp.ne'
      rw [left, ← mul_assoc, hscale, mul_assoc, hfst, hcons, mul_ite_zero]
    · ext x
      obtain ⟨⟨b,v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Y)).surjective x
      exact (right b v).trans (hcons b v).symm
    have hstep (a : Y) : p.p a * (t * meanHam (K a)) ≤
        p.p a * ((n : ℝ) * t^2 / 8 - log (m a)) := by
      rcases (p.nonneg a).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hcost a (pos a h).2 t) h.le
    have hlog (a) : p.p a * log (p.p a / (P 0).p a) =
        p.p a * log (m a) - p.p a * log r := by
      rcases (p.nonneg a).eq_or_lt with h | h
      · simp [← h]
      obtain ⟨ha, hm⟩ := pos a h
      have e : p.p a / (P 0).p a = m a / r := by
        dsimp [p]
        field_simp
      rw [e, log_div hm.ne' hp.ne', mul_sub]
    have hs := sum_le_sum (s := univ) fun a _ => hstep a
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.sum_eq_one] at hs
    have hd' := hd t
    simp only [hlog, sum_sub_distrib, ← sum_mul, p.sum_eq_one] at hd'
    change t * meanHam L ≤ (↑(n+1) : ℝ) * t^2 / 8 - log r
    rw [cost]
    push_cast
    linarith

/-- Integrate a cost controlled on the conditioning fiber against the
fresh marginal. The optimal slope gives the sharp square-root estimate. -/
theorem sequential_pinsker {n : ℕ} (P : Fin n → FinDist Y)
    (f : Word Y n → J) (j : J) (hp : 0 < ((FinDist.pi P).map f).p j)
    (g : Word Y n → ℝ) (B t : ℝ)
    (hg : ∀ u, f u = j → ∀ v, g v ≤ B + t * ham u v) :
    ∑ v, (FinDist.pi P).p v * g v ≤
      B + n * t^2 / 8 - log (((FinDist.pi P).map f).p j) := by
  obtain ⟨L, left, right, cost⟩ := sequential_coupling P f j
  have hs (u v) (h : 0 < L.p (u,v)) : f u = j := by
    have hx : 0 < L.fst.p u := h.trans_le
      (single_le_sum (fun b _ => L.nonneg (u,b)) (mem_univ v))
    by_contra hn
    exact (mul_pos hp hx).ne' ((left u).trans (ite_eq_right hn))
  calc
    _ = ∑ u, ∑ v, L.p (u,v) * g v := by
      rw [sum_comm]
      simp_rw [← sum_mul]
      rw [← right]
      rfl
    _ ≤ ∑ u, ∑ v, L.p (u,v) * (B + t * ham u v) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      rcases (L.nonneg (u,v)).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hg u (hs u v h) v) h.le
    _ = B + t * meanHam L := by
      have h : ∑ u, ∑ v, L.p (u,v) = 1 := L.fst.sum_eq_one
      simp only [mul_add, sum_add_distrib, ← sum_mul, h, one_mul, meanHam, mul_sum]
      simp_rw [mul_left_comm t]
    _ ≤ _ := by linarith [cost hp t]

/-- A subprobability table, usable both for log loss and for list decoding. -/
structure Reader (V J : Type) [Fintype J] where
  q : V → J → ℝ
  nonneg : ∀ v j, 0 ≤ q v j
  budget : ∀ v, ∑ j, q v j ≤ 1

omit [DecidableEq J] in
lemma Reader.le_one {V : Type} (R : Reader V J) (v : V) (j : J) : R.q v j ≤ 1 :=
  (single_le_sum (fun i _ => R.nonneg v i) (mem_univ j)).trans (R.budget v)

private lemma ham_sum {n : ℕ} (v : Word Y n) (k : ℝ) :
    ∑ u : Word Y n, exp (-k * ham u v) ≤ (1 + Fintype.card Y * exp (-k))^n := by
  let w (i : Fin n) (y : Y) := exp (-k * (if y = v i then (0 : ℝ) else 1))
  have h (u : Word Y n) : exp (-k * ham u v) = ∏ i, w i (u i) := by
    simp only [ham, mul_sum, exp_sum, w]
  rw [sum_congr rfl (fun u _ => h u), ← Fintype.prod_sum w]
  calc
    _ ≤ ∏ _i : Fin n, (1 + Fintype.card Y * exp (-k)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      intro i _
      calc
        _ ≤ ∑ y, ((if y = v i then (1 : ℝ) else 0) + exp (-k)) := by
          apply sum_le_sum
          intro y _
          by_cases hy : y = v i
          · simp [hy, (exp_pos (-k)).le]
          · simp [hy]
        _ = _ := by simp [sum_add_distrib]
    _ = _ := by simp

private lemma scaled_transport {n : ℕ} (P : Fin n → FinDist Y) (f : Word Y n → J)
    (j : J) (hp : 0 < ((FinDist.pi P).map f).p j) (g : Word Y n → ℝ) (B : ℝ)
    {η k : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hg : ∀ u, f u = j → ∀ v, g v ≤ B + k * ham u v) :
    ∑ v, (FinDist.pi P).p v * g v ≤
      B + n * η / 2 - (k^2 / (4 * η)) * log (((FinDist.pi P).map f).p j) := by
  let L := k^2 / (4 * η)
  have hL : 0 < L := by dsimp [L]; positivity
  have hs := sequential_pinsker P f j hp (fun v => g v / L) (B / L) (k / L) (by
    intro a ha b
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (hg a ha b) hL.le)
  simp only [← mul_div_assoc, ← sum_div] at hs
  refine ((div_le_iff₀ hL).mp hs).trans_eq ?_
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hL.ne']
  dsimp [L]; field_simp; ring

omit [Fintype Y] in
private lemma ham_triangle {n : ℕ} (x u v : Word Y n) : ham x u ≤ ham x v + ham u v := by
  unfold ham
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> norm_num
  grind

private theorem smooth {η k : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hk' : (Fintype.card Y : ℝ) * exp (-k) ≤ η / 2) (n : ℕ) (f : Word Y n → J) :
    ∃ R : Reader (Word Y n) J,
      ∀ (P : Fin n → FinDist Y) (j : J), 0 < ((FinDist.pi P).map f).p j →
        (∀ v, 0 < R.q v j) ∧
        (∀ u v, log (R.q v j) ≤ log (R.q u j) + k * ham u v) ∧
        ∑ v, (FinDist.pi P).p v * (-log (R.q v j)) ≤
          n * η - (k^2 / (4*η)) * log (((FinDist.pi P).map f).p j) := by
  let w (v u : Word Y n) := exp (-k * ham u v) / exp (n * (η / 2))
  let q (v : Word Y n) (j : J) := ∑ u ∈ univ.filter (fun u => f u = j), w v u
  have hw (v u) : 0 < w v u := div_pos (exp_pos _) (exp_pos _)
  have hbudget (v) : ∑ j, q v j ≤ 1 := by
    dsimp [q]
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
    dsimp only [w]
    rw [← sum_div, div_le_iff₀ (exp_pos _), one_mul, exp_nat_mul]
    exact (ham_sum v k).trans (pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (η / 2)]) _)
  refine ⟨⟨q, fun v j => sum_nonneg fun u _ => (hw v u).le, hbudget⟩, fun P j hj => ?_⟩
  have hwq (u) (hu : f u = j) (v) : w v u ≤ q v j :=
    single_le_sum (fun a _ => (hw v a).le) (mem_filter.mpr ⟨mem_univ _, hu⟩)
  have hex : ∃ u, f u = j := by
    by_contra! h
    simp [FinDist.map, h] at hj
  obtain ⟨u, hu⟩ := hex
  have hpos (v) := (hw v u).trans_le (hwq u hu v)
  refine ⟨hpos, ?_, ?_⟩
  · intro a b
    have hi : q b j ≤ q a j * exp (k * ham a b) := by
      dsimp only [q]
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      unfold w
      rw [div_mul_eq_mul_div, ← exp_add]
      apply div_le_div_of_nonneg_right _ (exp_pos _).le
      rw [exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (ham_triangle x a b) hk.le]
    have hl := log_le_log (hpos b) hi
    rw [log_mul (hpos a).ne' (exp_pos _).ne', log_exp] at hl
    exact hl
  · refine (scaled_transport P f j hj (fun v => -log (q v j)) (n * (η/2)) hη hk ?_).trans_eq
      (by ring)
    intro a ha b
    have hl := log_le_log (hw b a) (hwq a ha b)
    dsimp only [w] at hl
    rw [log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp] at hl
    linarith

private lemma smoothing_parameter (Y : Type) [Fintype Y] {η m : ℝ} (hη : 0 < η)
    (hm : 0 < m) (hc : Fintype.card Y ≤ m) :
    (Fintype.card Y : ℝ) * exp (-(2 * m / η)) ≤ η / 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc
    (Fintype.card Y : ℝ) ≤ m := hc
    _ = η / 2 * (2 * m / η) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (2 * m / η)]) (by positivity)

/-- One table works for every input and every supported index. `L` depends
only on the letter alphabet and the tolerance, not on the block or relay. -/
theorem soft_reader (Y : Type) [Fintype Y] [DecidableEq Y] {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ {J : Type} [Fintype J] [DecidableEq J]
      (n : ℕ) (f : Word Y n → J), ∃ R : Reader (Word Y n) J,
      ∀ (P : Fin n → FinDist Y) (j : J), 0 < ((FinDist.pi P).map f).p j →
        (∀ v, 0 < R.q v j) ∧
        ∑ v, (FinDist.pi P).p v * (-log (R.q v j)) ≤
          n * η - L * log (((FinDist.pi P).map f).p j) := by
  let m := (Fintype.card Y : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hk : 0 < 2 * m / η := by positivity
  refine ⟨(2*m/η)^2 / (4*η), by positivity, ?_⟩
  intro J _ _ n f
  obtain ⟨R, hR⟩ := smooth hη hk (smoothing_parameter Y hη hm (by dsimp [m]; linarith)) n f
  exact ⟨R, fun P j hp => ⟨(hR P j hp).1, (hR P j hp).2.2⟩⟩

def Reader.miss {V : Type} (R : Reader V J) (j : J) (r : ℝ) (v : V) : Bool :=
  decide (R.q v j < exp (-r))

/-- A second application of the same coupling, now conditioning on the list
miss event, gives an effective modulus. This makes it possible to filter a
finite rate grid at a *known* precision without testing equality of reals. -/
theorem reader_tail {α m : ℝ} (hα : 0 < α) (hm : 0 < m) (hc : Fintype.card Y ≤ m)
    (n : ℕ) (f : Word Y n → J) :
    ∃ R : Reader (Word Y n) J, ∀ (P : Fin n → FinDist Y) (j : J),
      let q := ((FinDist.pi P).map f).p j
      0 < q → -log q ≤ n * (α^4 / (256 * m^2)) →
      ((FinDist.pi P).map (R.miss j (n * α))).p true ≤ exp (-(n * (α^4 / (256 * m^2)))) := by
  let η := α / 4
  let k := 2 * m / η
  let L := k^2 / (4*η)
  let δ := α^4 / (256 * m^2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hid : L * δ = α / 4 := by dsimp [L, δ, k, η]; field_simp; ring
  obtain ⟨R, hR⟩ := smooth hη hk (smoothing_parameter Y hη hm hc) n f
  refine ⟨R, ?_⟩
  intro P j q hq hgap
  obtain ⟨hpos, hlip, hloss⟩ := hR P j hq
  let bad := R.miss j (n * α)
  let b := ((FinDist.pi P).map bad).p true
  change b ≤ exp (-(n * δ))
  by_cases hb : 0 < b
  · have hi := scaled_transport P bad true hb (fun v => log (R.q v j)) (-(n * α))
      hη hk (by
        intro u hu v
        have hq' : R.q u j < exp (-(n * α)) := of_decide_eq_true hu
        have hlog := log_le_log (hpos u) hq'.le
        rw [log_exp] at hlog
        exact (hlip u v).trans (add_le_add_left hlog _))
    rw [← log_le_log_iff hb (exp_pos _), log_exp]
    change (∑ v, (FinDist.pi P).p v * log (R.q v j)) ≤
      -(n * α) + n * η / 2 - L * log b at hi
    change (∑ v, (FinDist.pi P).p v * -log (R.q v j)) ≤
      n * η - L * log q at hloss
    simp only [mul_neg, sum_neg_distrib] at hloss
    apply (mul_le_mul_iff_right₀ hL).mp
    change -log q ≤ n * δ at hgap
    have hs := mul_le_mul_of_nonneg_left hgap hL.le
    have he : L * (n * δ) = n * (α / 4) := by rw [mul_left_comm, hid]
    rw [mul_neg, he]
    rw [mul_neg, he] at hs
    dsimp only [η] at hi hloss
    linarith [mul_nonneg (Nat.cast_nonneg n) hα.le]
  · exact (le_of_not_gt hb).trans (exp_pos _).le

private lemma H_nats {A : Type} [Fintype A] (p : FinDist A) :
    H p * log 2 = ∑ a, p.p a * (-log (p.p a)) := by
  have hn : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [H, sum_mul]
  apply sum_congr rfl
  intro a _
  unfold hTerm logb
  field_simp

private lemma cross_entropy {A : Type} [Fintype A] (p : FinDist A) (q : A → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a ≤ 1) (hs : ∀ a, 0 < p.p a → 0 < q a) :
    H p * log 2 ≤ ∑ a, p.p a * (-log (q a)) := by
  have h := gibbs_log_ineq p q hq hs
  rw [sum_filter_of_ne (fun a _ ha => (p.nonneg a).lt_of_ne
    (fun e => ha (by rw [← e, zero_mul])))] at h
  have hterm (a) : p.p a * log (q a / p.p a) =
      p.p a * (-log (p.p a)) - p.p a * (-log (q a)) := by
    rcases (p.nonneg a).eq_or_lt with e | e
    · simp [← e]
    rw [log_div (hs a e).ne' e.ne']
    ring
  simp_rw [hterm, sum_sub_distrib] at h
  rw [H_nats]
  linarith

omit [DecidableEq J] in
private lemma conditional_loss {V : Type} [Fintype V] (μ : FinDist (J × V))
    (R : Reader V J) (hpos : ∀ j v, 0 < μ.p (j, v) → 0 < R.q v j) :
    Hcond μ * log 2 ≤ ∑ j, ∑ v, μ.p (j, v) * (-log (R.q v j)) := by
  let q (a : J × V) := μ.snd.p a.2 * R.q a.2 a.1
  have hm (j v) : μ.p (j,v) ≤ μ.snd.p v :=
    single_le_sum (fun i _ => μ.nonneg (i, v)) (mem_univ j)
  have hb : ∑ a, q a ≤ 1 := by
    rw [Fintype.sum_prod_type_right]
    refine le_trans ?_ μ.snd.sum_eq_one.le
    apply sum_le_sum
    intro v _
    dsimp only [q]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (μ.snd.nonneg _) (R.budget v)
  have hc := cross_entropy μ q (fun a => mul_nonneg (μ.snd.nonneg _) (R.nonneg _ _)) hb
    (fun a h => mul_pos (lt_of_lt_of_le h (hm a.1 a.2)) (hpos _ _ h))
  have ht (j v) : μ.p (j,v) * (-log (q (j,v))) =
      μ.p (j,v) * (-log (μ.snd.p v)) + μ.p (j,v) * (-log (R.q v j)) := by
    rcases (μ.nonneg (j,v)).eq_or_lt with h | h
    · simp [← h]
    dsimp only [q]
    rw [log_mul (h.trans_le (hm j v)).ne' (hpos _ _ h).ne']
    ring
  rw [Fintype.sum_prod_type_right] at hc
  simp only [ht, sum_add_distrib, ← sum_mul] at hc
  rw [Hcond, sub_mul, H_nats μ.snd, sum_comm (f := fun j v => μ.p (j,v) * -log (R.q v j))]
  exact sub_le_iff_le_add'.mpr hc

/-- Joint law of the old index and the input. -/
def indexLaw {n : ℕ} (μ : FinDist X) (P : X → Fin n → FinDist Y)
    (f : Word Y n → J) : FinDist (J × X) :=
  (μ.bindJoint (fun x => (FinDist.pi (P x)).map f)).swap

/-- Same old index, but a conditionally independent fresh channel draw. -/
def freshLaw {n : ℕ} (μ : FinDist X) (P : X → Fin n → FinDist Y)
    (f : Word Y n → J) : FinDist (J × Word Y n) where
  p a := ∑ x, (indexLaw μ P f).p (a.1, x) * (FinDist.pi (P x)).p a.2
  nonneg a := sum_nonneg fun x _ => mul_nonneg ((indexLaw μ P f).nonneg _)
    ((FinDist.pi (P x)).nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    trans ∑ j, ∑ x, (indexLaw μ P f).p (j, x)
    · apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp_rw [← mul_sum, FinDist.sum_eq_one, mul_one]
    · rw [← Fintype.sum_prod_type]; exact (indexLaw μ P f).sum_eq_one

omit [DecidableEq J] in
lemma cond_kernel (μ : FinDist X) (K : X → FinDist J) :
    Hcond (μ.bindJoint K).swap = ∑ x, μ.p x * H (K x) := by
  let ν := (μ.bindJoint K).swap
  have hv (j x) : ν.p (j, x) = μ.p x * (K x).p j := rfl
  have hm (x) : ν.snd.p x = μ.p x := by
    change ∑ j, ν.p (j,x) = _
    simp_rw [hv, ← mul_sum, FinDist.sum_eq_one, mul_one]
  rw [Hcond_eq_sum_condGivenSnd]
  apply sum_congr rfl
  intro x _
  change (if h : 0 < ν.snd.p x then ν.snd.p x * H (ν.condGivenSnd x h) else 0) = _
  split_ifs with h
  · have he : ν.condGivenSnd x h = K x := by
      ext j
      change ν.p (j, x) / ν.snd.p x = _
      rw [hv, ← hm, mul_div_cancel_left₀ _ h.ne']
    rw [he, hm]
  · rw [← hm, le_antisymm (le_of_not_gt h) (ν.snd.nonneg _), zero_mul]

private lemma bind_average {A B : Type} [Fintype A] [Fintype B] (μ : FinDist A)
    (K : A → FinDist B) (g : B → ℝ) :
    ∑ b, (μ.bindJoint K).snd.p b * g b = ∑ a, μ.p a * ∑ b, (K a).p b * g b := by
  simp only [FinDist.snd, FinDist.bindJoint, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Average the joint laws over the input and its original index. The
result has the old word as first marginal, and pushing it forward by
`(u,v) ↦ (f u,v)` gives exactly the conditionally independent fresh law. -/
theorem fresh_coupling {n : ℕ} (μ : FinDist X) (P : X → Fin n → FinDist Y)
    (f : Word Y n → J) :
    ∃ L : FinDist (Word Y n × Word Y n),
      (∀ u, L.fst.p u = ∑ x, μ.p x * (FinDist.pi (P x)).p u) ∧
      L.map (fun z => (f z.1,z.2)) = freshLaw μ P f ∧
      ∀ t : ℝ, t * meanHam L ≤ n * t^2 / 8 + Hcond (indexLaw μ P f) * log 2 := by
  let Q x := FinDist.pi (P x)
  let q x := (Q x).map f
  choose K hfst hsnd hcost using fun x j => sequential_coupling (P x) f j
  let L := (μ.bindJoint fun x => ((q x).bindJoint (K x)).snd).snd
  have mix (u v) : L.p (u,v) = ∑ x, μ.p x * ∑ j, (q x).p j * (K x j).p (u,v) := rfl
  have row (x j u) : (q x).p j * ∑ v, (K x j).p (u,v) =
      if f u = j then (Q x).p u else 0 := hfst x j u
  refine ⟨L, ?_, ?_, fun t => ?_⟩
  · intro u
    change ∑ v, L.p (u,v) = _
    simp_rw [mix]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_comm]
    simp only [← mul_sum, row, sum_ite_eq, mem_univ, ite_true]
    rfl
  · have off (x j u v) (h : f u ≠ j) : (q x).p j * (K x j).p (u,v) = 0 := by
      have hb := mul_le_mul_of_nonneg_left
        (single_le_sum (fun b _ => (K x j).nonneg (u,b)) (mem_univ v)) ((q x).nonneg j)
      rw [row, ite_eq_right h] at hb
      exact hb.antisymm (mul_nonneg ((q x).nonneg j) ((K x j).nonneg _))
    have fiber (j u v) : (if f u = j then L.p (u,v) else 0) =
        ∑ x, μ.p x * ((q x).p j * (K x j).p (u,v)) := by
      by_cases h : f u = j
      · rw [ite_eq_left h, mix]
        refine sum_congr rfl fun x _ => congrArg (μ.p x * ·) ?_
        exact sum_eq_single_of_mem j (mem_univ j) (fun i _ hi => off x i u v (h.trans_ne hi.symm))
      · simp [h, fun x => off x j u v h]
    ext ⟨j,v⟩
    have proj : (L.map (fun z => (f z.1,z.2))).p (j,v) =
        ∑ u, if f u = j then L.p (u,v) else 0 := by
      simp [FinDist.map, sum_filter, Fintype.sum_prod_type, ite_and, sum_ite_irrel]
    rw [proj]
    simp_rw [fiber]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have col : ∑ u, (K x j).p (u,v) = (Q x).p v := congrArg (fun ρ => ρ.p v) (hsnd x j)
    rw [← mul_sum, ← mul_sum, col, ← mul_assoc]
    rfl
  have avg : meanHam L = ∑ x, μ.p x * ∑ j, (q x).p j * meanHam (K x j) := by
    have he (D : FinDist (Word Y n × Word Y n)) :
        meanHam D = ∑ z, D.p z * ham z.1 z.2 := by rw [Fintype.sum_prod_type]; rfl
    simp only [he, L, bind_average]
  have cost (x) : t * (∑ j, (q x).p j * meanHam (K x j)) ≤
      n * t^2 / 8 + H (q x) * log 2 := by
    have step (j) : t * ((q x).p j * meanHam (K x j)) ≤
        (q x).p j * (n * t^2 / 8 - log ((q x).p j)) := by
      rcases ((q x).nonneg j).eq_or_lt with h | h
      · simp [← h]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hcost x j h t) h.le
    rw [mul_sum]
    refine (sum_le_sum fun j _ => step j).trans_eq ?_
    simp only [H_nats, sub_eq_add_neg, mul_add, sum_add_distrib, ← sum_mul,
      FinDist.sum_eq_one, one_mul]
  rw [avg, mul_sum]
  calc
    _ ≤ ∑ x, μ.p x * (n * t^2 / 8 + H (q x) * log 2) := sum_le_sum fun x _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (cost x) (μ.nonneg x)
    _ = _ := by
      rw [indexLaw, cond_kernel]
      simp only [mul_add, sum_add_distrib, ← sum_mul, μ.sum_eq_one, one_mul, ← mul_assoc]
      rfl

private lemma sqrt_transport {n : ℕ} (L : FinDist (Word Y n × Word Y n)) {D : ℝ}
    (h : ∀ t : ℝ, t * meanHam L ≤ n * t^2 / 8 + D) :
    meanHam L ≤ √(n * D / 2) := by
  rcases n.eq_zero_or_pos with hn | hn
  · subst n; simp [meanHam, ham]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht := h (4 * meanHam L / n)
  field_simp at ht
  exact le_sqrt_of_sq_le (by linarith)

/-- The conditional Hamming bound for a supported index, in nats. -/
theorem fiber_transport {n : ℕ} (P : Fin n → FinDist Y) (f : Word Y n → J)
    (j : J) (hp : 0 < ((FinDist.pi P).map f).p j) :
    ∃ L : FinDist (Word Y n × Word Y n),
      (∀ u, L.fst.p u = (if f u = j then (FinDist.pi P).p u else 0) /
        ((FinDist.pi P).map f).p j) ∧ L.snd = FinDist.pi P ∧
      meanHam L ≤ √(n * (-log (((FinDist.pi P).map f).p j)) / 2) := by
  obtain ⟨L, h, h', hcost⟩ := sequential_coupling P f j
  exact ⟨L, fun u => (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans (h u)), h',
    sqrt_transport L (fun t => by rw [← sub_eq_add_neg]; exact hcost hp t)⟩

private lemma meanHam_bounds {n : ℕ} (L : FinDist (Word Y n × Word Y n)) :
    0 ≤ meanHam L ∧ meanHam L ≤ n := by
  have hh (u v : Word Y n) : 0 ≤ ham u v ∧ ham u v ≤ n := by
    refine ⟨sum_nonneg (fun i _ => by split <;> norm_num), ?_⟩
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by split <;> norm_num
      _ = _ := by simp
  refine ⟨sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (L.nonneg (u,v)) (hh u v).1, ?_⟩
  have ht : ∑ u, ∑ v, L.p (u,v) = 1 := L.fst.sum_eq_one
  calc
    _ ≤ ∑ u, ∑ v, L.p (u,v) * n := sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hh u v).2 (L.nonneg _)
    _ = _ := by simp only [← sum_mul, ht, one_mul]

private lemma hamming_loss {n : ℕ} (L : FinDist (Word Y n × Word Y n)) (k : ℝ) :
    Hcond L * log 2 ≤ n * log (1 + Fintype.card Y * exp (-k)) + k * meanHam L := by
  let z := 1 + Fintype.card Y * exp (-k)
  have hz : 0 < z := by dsimp [z]; positivity
  let R : Reader (Word Y n) (Word Y n) := {
    q := fun v u => exp (-k * ham u v) / z^n
    nonneg := fun _ _ => by positivity
    budget := fun v => by
      rw [← sum_div, div_le_one (by positivity)]
      exact ham_sum v k }
  have hr (u v) : -log (R.q v u) = n * log z + k * ham u v := by
    dsimp only [R]
    rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_pow]; ring
  have ht : ∑ u, ∑ v, L.p (u,v) = 1 := L.fst.sum_eq_one
  refine (conditional_loss L R (fun _ _ _ => by dsimp only [R]; positivity)).trans_eq ?_
  simp only [hr, mul_add, sum_add_distrib, ← sum_mul, ht, one_mul, meanHam, mul_sum]
  simp_rw [mul_left_comm k]
  rfl

/-- Describe the mismatch pattern and the original symbols at the
mismatches. The parameter is the actual mean distance divided by `n`. -/
theorem entropy_hamming {n : ℕ} (L : FinDist (Word Y n × Word Y n)) (hn : 0 < n) :
    let t := meanHam L / n
    Hcond L ≤ n * (h2 t + t * logb 2 (Fintype.card Y : ℝ)) := by
  intro t
  let m := (Fintype.card Y : ℝ)
  have hm : 0 < m := by
    obtain ⟨u, _, _⟩ := exists_ne_zero_of_sum_ne_zero (L.fst.sum_eq_one.trans_ne one_ne_zero)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u ⟨0,hn⟩⟩)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ t := div_nonneg (meanHam_bounds L).1 hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (meanHam_bounds L).2
  have hd : meanHam L = n * t := (mul_div_cancel₀ _ hp.ne').symm
  rcases ht.eq_or_lt with hz | ht
  · rw [← hz, h2_zero, zero_mul, add_zero, mul_zero]
    rw [← hz, mul_zero] at hd
    by_contra! h
    let η := Hcond L * log 2 / n
    have hη : 0 < η := div_pos (mul_pos h hlog) hp
    have hs := smoothing_parameter Y hη hm le_rfl
    have hb := hamming_loss L (2 * m / η)
    rw [hd, mul_zero, add_zero] at hb
    have hl : log (1 + m * exp (-(2 * m / η))) ≤ η / 2 := by
      have hi := log_le_sub_one_of_pos (show 0 < 1 + m * exp (-(2 * m / η)) by positivity)
      change m * exp (-(2 * m / η)) ≤ _ at hs
      linarith
    have he : (n : ℝ) * η = Hcond L * log 2 := mul_div_cancel₀ _ hp.ne'
    change Hcond L * log 2 ≤ n * log (1 + m * exp (-(2 * m / η))) at hb
    linarith [mul_le_mul_of_nonneg_left hl hp.le, mul_pos h hlog]
  rcases ht'.eq_or_lt with ho | ht'
  · rw [ho]
    have hh := (Hcond_le_H_fst L).trans (H_le_logb_card L.fst)
    simpa [Word, Fintype.card_fun, logb_pow, h2, hTerm] using hh
  have ht1 : 0 < 1 - t := sub_pos.mpr ht'
  let k := -log (t / (m * (1 - t)))
  have hk : k = -log t + log m + log (1 - t) := by
    dsimp only [k]
    rw [log_div ht.ne' (mul_pos hm ht1).ne', log_mul hm.ne' ht1.ne']; ring
  have hz : 1 + m * exp (-k) = (1 - t)⁻¹ := by
    dsimp only [k]
    rw [neg_neg, exp_log (by positivity)]
    field_simp; ring
  apply (mul_le_mul_iff_left₀ hlog).mp
  refine (hamming_loss L k).trans_eq ?_
  change n * log (1 + m * exp (-k)) + k * meanHam L =
    n * (h2 t + t * logb 2 m) * log 2
  rw [hz, log_inv, hk, hd]
  unfold h2 hTerm logb
  field_simp
  ring

private lemma entropy_of_projection {n : ℕ} (L : FinDist (Word Y n × Word Y n))
    (f : Word Y n → J) :
    Hcond (L.map (fun z => (f z.1,z.2))) ≤ Hcond L := by
  have hs : (L.map (fun z => (f z.1,z.2))).snd = L.snd := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
    exact FinDist.map_snd_eq_snd L
  rw [Hcond, Hcond, hs]
  exact sub_le_sub (H_map_le _ _) le_rfl

/-- Equation (5) before passing to the limit. The conditional entropies are
in bits; `log 2` converts the old-index entropy to nats in Pinsker's bound. -/
theorem fresh_entropy_hamming {n : ℕ} (μ : FinDist X) (P : X → Fin n → FinDist Y)
    (f : Word Y n → J) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t ≤ √(log 2 * Hcond (indexLaw μ P f) / (2 * n)) ∧
      Hcond (freshLaw μ P f) ≤ n * (h2 t + t * logb 2 (Fintype.card Y : ℝ)) := by
  obtain ⟨L, _, hf, hcost⟩ := fresh_coupling μ P f
  have he := entropy_of_projection L f
  rw [hf] at he
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    refine ⟨0, le_rfl, zero_le_one, sqrt_nonneg _, he.trans ((Hcond_le_H_fst _).trans
      ((H_le_logb_card _).trans ?_))⟩
    simp [Word]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨h0, h1⟩ := meanHam_bounds L
  refine ⟨meanHam L / n, div_nonneg h0 hp.le, (div_le_one hp).mpr h1, ?_,
    he.trans (entropy_hamming L hn)⟩
  rw [div_le_iff₀ hp]
  refine (sqrt_transport L hcost).trans_eq ?_
  rw [show (n : ℝ) * (Hcond (indexLaw μ P f) * log 2) / 2 =
      log 2 * Hcond (indexLaw μ P f) / (2 * n) * (n : ℝ)^2 by field_simp,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hp.le]

omit [DecidableEq J] in
private lemma posterior_miss {V : Type} [Fintype V] (μ : FinDist (J × V)) (r : ℝ) :
    ∃ R : Reader V J, r * (∑ j, ∑ v, μ.p (j,v) *
      (if R.miss j r v then (1 : ℝ) else 0)) ≤ Hcond μ * log 2 := by
  let R : Reader V J := {
    q := fun v j => μ.p (j,v) / μ.snd.p v
    nonneg := fun v j => div_nonneg (μ.nonneg _) (μ.snd.nonneg _)
    budget := fun v => by rw [← sum_div]; exact div_self_le_one (μ.snd.p v) }
  refine ⟨R, ?_⟩
  rw [Hcond, sub_mul, H_nats, H_nats, Fintype.sum_prod_type_right, sum_comm,
    mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  have hm : μ.snd.p v * -log (μ.snd.p v) = ∑ j, μ.p (j,v) * -log (μ.snd.p v) :=
    sum_mul _ _ _
  rw [hm, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  rcases (μ.nonneg (j,v)).eq_or_lt with hp | hp
  · simp [← hp]
  have hv : 0 < μ.snd.p v := hp.trans_le
    (single_le_sum (fun i _ => μ.nonneg (i,v)) (mem_univ j))
  have hq : 0 < R.q v j := div_pos hp hv
  have hlog : -log (μ.p (j,v)) - -log (μ.snd.p v) = -log (R.q v j) := by
    dsimp only [R]; rw [log_div hp.ne' hv.ne']; ring
  rw [← mul_sub, hlog, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  split_ifs with h
  · have hl := log_le_log hq (le_of_lt (show R.q v j < exp (-r) from of_decide_eq_true h))
    rw [log_exp] at hl
    linarith
  · rw [mul_zero]
    exact neg_nonneg.mpr (log_nonpos hq.le (R.le_one v j))

omit [DecidableEq Y] in
/-- A posterior list of size at most `exp r` misses the old index with
probability at most `δ` on a fresh draw. This is an average over both the
input and the old index, not a bound for every pair separately. -/
theorem fresh_list {n : ℕ} (μ : FinDist X) (P : X → Fin n → FinDist Y)
    (f : Word Y n → J) {r δ : ℝ} (hr : 0 < r) (h : Hcond (freshLaw μ P f) ≤ r * δ) :
    ∃ R : Reader (Word Y n) J, (∑ x, μ.p x * ∑ j, ((FinDist.pi (P x)).map f).p j *
      ((FinDist.pi (P x)).map (R.miss j r)).p true) ≤ δ := by
  obtain ⟨R, hR⟩ := posterior_miss (freshLaw μ P f) r
  refine ⟨R, (mul_le_mul_iff_right₀ hr).mp ?_⟩
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_of_eq_of_le ?_ (hR.trans ((mul_le_of_le_one_right (Hcond_nonneg _) h2).trans h))
  congr 1
  have hi (j v) : (freshLaw μ P f).p (j,v) =
      ∑ x, μ.p x * ((FinDist.pi (P x)).map f).p j * (FinDist.pi (P x)).p v := rfl
  simp only [hi, map_mass _ (R.miss _ _) true, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset J))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Uniform form of the fresh-output lemma (5), in bits. Both the input
alphabet and the number of indices may grow with the blocklength. -/
theorem fresh_entropy_sublinear (Y : Type) [Fintype Y] [DecidableEq Y]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
      (μ : FinDist X) (P : X → Fin n → FinDist Y) (f : Word Y n → J),
      Hcond (indexLaw μ P f) ≤ n * δ → Hcond (freshLaw μ P f) ≤ n * ε := by
  let g (t : ℝ) := h2 t + t * logb 2 (Fintype.card Y : ℝ)
  have hg : Continuous g := continuous_h2.add (continuous_id.mul continuous_const)
  have hg0 : g 0 = 0 := by simp [g, h2_zero]
  obtain ⟨η, hη, hsmall⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨η^2 / log 2, by positivity, ?_⟩
  intro n X J _ _ _ μ P f hf
  obtain ⟨t, ht, _, hb, he⟩ := fresh_entropy_hamming μ P f
  have htη : t < η := by
    refine hb.trans_lt ((sqrt_lt' hη).mpr ?_)
    rcases n.eq_zero_or_pos with hn | hn
    · simpa [hn] using sq_pos_of_pos hη
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    have hs := mul_le_mul_of_nonneg_left hf hlog.le
    rw [mul_left_comm, mul_div_cancel₀ _ hlog.ne'] at hs
    linarith [mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) (sq_pos_of_pos hη)]
  have hs := hsmall (show dist t 0 < η by simpa [Real.dist_eq, abs_of_nonneg ht])
  rw [hg0, Real.dist_eq, sub_zero] at hs
  exact he.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs.le) (Nat.cast_nonneg n))

theorem fresh_entropy_bound (Y : Type) [Fintype Y] [DecidableEq Y]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n : ℕ} {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
      (μ : FinDist X) (P : X → Fin n → FinDist Y) (f : Word Y n → J),
      Hcond (freshLaw μ P f) ≤ n * ε + L * Hcond (indexLaw μ P f) := by
  obtain ⟨δ, hδ, hs⟩ := fresh_entropy_sublinear Y hε
  let B := 1 + |logb 2 (Fintype.card Y : ℝ)|
  have hL : 0 < B / δ := by dsimp [B]; positivity
  refine ⟨B / δ, hL, ?_⟩
  intro n X J _ _ _ μ P f
  rcases le_total (Hcond (indexLaw μ P f)) (n * δ) with h | h
  · exact le_add_of_le_of_nonneg (hs μ P f h) (mul_nonneg hL.le (Hcond_nonneg _))
  obtain ⟨t, ht, ht', _, he⟩ := fresh_entropy_hamming μ P f
  have hb : h2 t + t * logb 2 (Fintype.card Y : ℝ) ≤ B :=
    add_le_add (h2_le_one ht ht') ((mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht'))
  refine le_add_of_nonneg_of_le (by positivity) (he.trans ?_)
  calc
    _ ≤ n * B := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
    _ = B / δ * (n * δ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hL.le

end NetworkCoding.Diamond

#print axioms NetworkCoding.Diamond.sequential_coupling
#print axioms NetworkCoding.Diamond.sequential_pinsker
#print axioms NetworkCoding.Diamond.fiber_transport
#print axioms NetworkCoding.Diamond.fresh_coupling
#print axioms NetworkCoding.Diamond.fresh_entropy_hamming
#print axioms NetworkCoding.Diamond.fresh_entropy_sublinear
#print axioms NetworkCoding.Diamond.reader_tail

end
