import DeletionCapacity.Structural.Part1Theorem
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# No common raw future at a supported marker

The argument uses only finite cylinder inequalities. A lower law shared
by almost all infinite pasts would give exactly these inequalities after
integration over each finite past. Null histories require no convention.
-/

namespace DeletionCapacity.Structural.RawMinorization

open BDCFormal Information Finset Filter Topology Real Packet Periodic MeasureTheory
open scoped Fin.CommRing ENNReal

set_option autoImplicit false
noncomputable section

variable {q : DeletionRate} {μ : StationaryLaw} {z x y : Word} {ρ : Word → ℝ} {p : ℕ}

/-- Right-consistent subprobability shared over all raw past cylinders. -/
structure Common (μ : StationaryLaw) (z : Word) (ρ : Word → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ ρ r
  right : ∀ r, ρ (r++[false]) + ρ (r++[true]) = ρ r
  lower : ∀ l r, μ (l++z) * ρ r ≤ μ (l++z++r)

private theorem prob_le (μ : StationaryLaw) (x : Word) : μ x ≤ 1 := by
  simpa [μ.empty] using μ.append_le_left [] x

namespace Common

variable (h : Common μ z ρ)
include h

theorem total (u : Word) (n : ℕ) : ∑ y ∈ words n, ρ (u++y) = ρ u := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp only [sum_words_snoc, ← List.append_assoc, h.right, ih]

theorem marginal (r : Word) : μ z * ρ r ≤ μ (z++r) := h.lower [] r

theorem le_one (hz : 0 < μ z) (r : Word) : ρ r ≤ 1 :=
  (mul_le_mul_iff_right₀ hz).mp (by rw [mul_one]; exact (h.marginal r).trans (μ.append_le_left ..))

/-- Finite recurrence: otherwise every length would lose the same
positive mass when the forbidden initial segment is added. -/
theorem returns (hz : 0 < μ z) (hx : 0 < ρ x) : ∃ a : Word, 0 < ρ (x++a++z) := by
  classical
  by_contra! hn
  let avoid := fun w : Word => ¬ ∃ a b : Word, w = a ++ z ++ b
  let f := fun w => if avoid w then μ w else 0
  let v := z++x
  let s := fun n => ∑ w ∈ words n, f w
  have hs : BddBelow (Set.range s) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact sum_nonneg fun w _ => by unfold f; split; exact μ.nonneg _; exact le_rfl
  have step (n : ℕ) : s (v.length+n) + μ z * ρ x ≤ s n := by
    have g (w : Word) :
        (∑ u ∈ words v.length, f (u++w)) + μ z * ρ (x++w) ≤ f w := by
      by_cases hw : avoid w
      · rw [show f w = μ w from ite_eq_left hw, ← μ.sum_prefix v.length w]
        have hv : ¬ avoid (v++w) := fun ha => ha ⟨[],x++w,by simp [v]⟩
        have he : μ z * ρ (x++w) ≤ μ (v++w) := by
          simpa only [v, List.append_assoc] using h.marginal (x++w)
        have hm : v ∈ words v.length := mem_words.mpr rfl
        rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun u => μ (u++w)) hm,
          show f (v++w) = 0 from ite_eq_right hv, zero_add, add_comm]
        exact add_le_add he (sum_le_sum fun u _ => by
          unfold f; split; exact le_rfl; exact μ.nonneg _)
      · obtain ⟨a,b,rfl⟩ := not_not.mp hw
        have he : ρ (x ++ (a ++ z ++ b)) ≤ 0 := by
          have hu := single_le_sum (f := fun t => ρ (x++a++z++t))
            (fun t _ => h.nonneg _) (mem_words.mpr (show b.length = b.length from rfl))
          rw [h.total] at hu
          simpa only [List.append_assoc] using hu.trans (hn a)
        have ha (u : Word) : ¬ avoid (u ++ (a++z++b)) :=
          fun h' => h' ⟨u++a,b,by simp [List.append_assoc]⟩
        simp only [f, ha, hw, ↓reduceIte, sum_const_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hz.le he
    unfold s
    rw [sum_words_add, sum_comm, ← h.total x n, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun w _ => g w
  obtain ⟨n,hn'⟩ := exists_lt_of_ciInf_lt (f := s)
    (lt_add_of_pos_right (⨅ n, s n) (mul_pos hz hx))
  exact hn'.not_ge ((add_le_add (ciInf_le hs (v.length+n)) le_rfl).trans (step n))

variable [NeZero p]

theorem outside (ho : Optimal q μ) (hz : 0 < μ z) (hr : 0 < ρ []) (u : Fin p → Bool) :
    ∃ w, 0 < ρ w ∧ (∀ b, b ∈ w) ∧ ¬ 0 < orbit u w := by
  classical
  let a := μ z * ρ []
  have ha := mul_pos hz hr
  have ha' : a ≤ 1 := (h.marginal []).trans (prob_le ..)
  have hC : 0 < C q := infoRate_pos q.d q.pos.le q.lt_one
  have hl := potentialEnvelope_limit 0 ((log (p+2:ℝ)+1-2*log a)/2)
  rw [zero_div] at hl
  obtain ⟨n,hn,ht⟩ := ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds hC))).exists
  let f (i : Fin p) (j : Fin n) := u (i + (j.val : Fin p))
  let S : Finset (BitWord n) := univ.image f ∪ {fun _ => false, fun _ => true}
  have he : ∃ x : BitWord n, 0 < ρ (List.ofFn x) ∧ x ∉ S := by
    by_contra! hS
    let P : Law (BitWord n) := {
      mass := fun x => ρ (List.ofFn x) / ρ []
      nonneg := fun x => div_nonneg (h.nonneg _) hr.le
      total := by
        rw [← sum_div, sum_words_fn n ρ, show ∑ w ∈ words n, ρ w = ρ [] from h.total [] n,
          div_self hr.ne'] }
    have hp (x : BitWord n) : a * P.mass x ≤ (μ.block n).mass x := by
      change μ z * ρ [] * (ρ (List.ofFn x) / ρ []) ≤ μ (List.ofFn x)
      rw [mul_assoc, mul_div_cancel₀ _ hr.ne']
      exact (h.marginal _).trans (μ.append_le_right ..)
    have hc : S.card ≤ p+2 := by
      apply (card_union_le ..).trans
      apply Nat.add_le_add
      · exact card_image_le.trans_eq (by simp)
      · exact (card_insert_le ..).trans_eq (by simp)
    have hb := Trace.kraft_on P S (fun x hx => hS x ((h.nonneg _).lt_of_ne
      (fun e => hx (by simp [P, ← e])))) (fun _ => 0)
      (r := log (p+2:ℝ)) (by rw [exp_log (by positivity)]; simpa using
        (show (S.card:ℝ) ≤ p+2 by exact_mod_cast hc))
    simp only [mul_zero,sum_const_zero,zero_add] at hb
    have hi := rare_nats ho P ha ha' hp
    have hm : I q P * log 2 ≤ log (p+2:ℝ) := by
      rw [I, deletionInformation, div_mul_cancel₀ _ log_two.ne']
      exact (mi_le_entropy ..).trans hb
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn), potentialEnvelope, div_lt_iff₀ log_two,
      add_comm (n:ℝ) 1] at ht
    change (n:ℝ) * (C q * log 2) ≤ I q P * log 2 + 1 + log (1+n) - 2 * log a at hi
    linarith only [ht, hi, hm]
  obtain ⟨x,hx,hs⟩ := he
  refine ⟨List.ofFn x,hx,?_,?_⟩
  · intro b
    rw [List.mem_ofFn']
    by_contra hh
    have e : x = fun _ => !b := by
      funext i
      have hi : x i ≠ b := fun e => hh ⟨i,e⟩
      cases b <;> cases e : x i <;> simp [e] at hi ⊢
    apply hs
    rw [e]
    cases b <;> simp [S]
  · rw [orbit_pos]
    rintro ⟨i,hi⟩
    rw [List.length_ofFn,Periodic.read] at hi
    exact hs (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,List.ofFn_injective hi⟩))

theorem loop (ho : Optimal q μ) (hz : 0 < μ z) (hr : 0 < ρ []) (u : Fin p → Bool) :
    ∃ w, Arc z w ∧ 0 < ρ w ∧ (∀ b, b ∈ w) ∧ ¬ 0 < orbit u w := by
  obtain ⟨x,hx,hm,hout⟩ := h.outside ho hz hr u
  obtain ⟨a,ha⟩ := h.returns hz hx
  exact ⟨_,.inr ⟨x++a,rfl⟩,ha,fun b => by simp [hm],fun hp =>
    hout ((hp.trans_le ((orbit u).append_le_left ..)).trans_le ((orbit u).append_le_left ..))⟩

end Common

private def Good (μ : StationaryLaw) (z : Word) (β : ℝ) (x : Word) :=
  Arc z x ∧ ∀ l, μ (l++z) * β^x.length ≤ μ (l++z++x)

variable {β : ℝ}

private theorem ending (l : Word) (hx : Arc z x) : ∃ a : Word, l++z++x = a++z := by
  rcases hx with rfl | ⟨b,rfl⟩
  · exact ⟨l,by simp⟩
  · exact ⟨l++z++b,by simp [List.append_assoc]⟩

private theorem Good.append (hx : Good μ z β x) (hy : Good μ z β y) (hb : 0 ≤ β) :
    Good μ z β (x++y) := by
  refine ⟨hx.1.append hy.1,fun l => ?_⟩
  obtain ⟨a,ha⟩ := ending l hx.1
  rw [List.length_append, pow_add, ← mul_assoc, ← List.append_assoc (l++z)]
  apply (mul_le_mul_of_nonneg_right (hx.2 l) (pow_nonneg hb _)).trans
  rw [ha]
  exact hy.2 _

private theorem Good.copies (hx : Good μ z β x) (hb : 0 ≤ β) (j : ℕ) :
    Good μ z β (Structural.copies x j) := by
  induction j with
  | zero => exact ⟨.inl rfl,fun l => by simp [Structural.copies]⟩
  | succ j ih => exact ih.append hx hb

private theorem good (h : Common μ z ρ) (hb : 0 < β) (hb' : β ≤ 1)
    (hx : Arc z x) (hl : 0 < x.length) (he : β ≤ ρ x) : Good μ z β x :=
  ⟨hx,fun _ => (mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one hb.le hb' hl.ne').trans he) (μ.nonneg _)).trans (h.lower ..)⟩

private theorem orbit_double [NeZero p] (u : Fin p → Bool) (i : Fin p) (ν : StationaryLaw)
    (h : 0 < ν (List.ofFn u ++ List.ofFn u)) : 0 < ν (Periodic.read u i p) := by
  have e (m k : ℕ) (j : Fin p) : Periodic.read u j (m+k) =
      Periodic.read u j m ++ Periodic.read u (j+(m:Fin p)) k := by
    induction k with
    | zero => simp [Periodic.read]
    | succ k ih =>
      rw [Nat.add_succ,read_snoc,ih,read_snoc u _ k,List.append_assoc,Nat.cast_add,add_assoc]
  have e₀ : Periodic.read u 0 (p+p) = List.ofFn u ++ List.ofFn u := by
    rw [e,Fin.natCast_self,add_zero,read_zero]
  rw [← e₀,show p+p = i.val + (p+(p-i.val)) by omega,e,zero_add,Fin.cast_val_eq_self,
    e _ _ i] at h
  exact (h.trans_le (ν.append_le_right ..)).trans_le (ν.append_le_left ..)

private theorem periods (h : Common μ z ρ) (ho : Optimal q μ) (hz : 0 < μ z) (hr : 0 < ρ []) :
    ∃ (p : ℕ) (_ : NeZero p) (u v : Fin p → Bool) (β : ℝ), 0 < β ∧ β ≤ 1 ∧
      Good μ z β (List.ofFn u) ∧ Good μ z β (List.ofFn v) ∧ Nonempty (Zone u v q) := by
  obtain ⟨x,hx,hp,hm,_⟩ := h.loop ho hz hr (fun _ : Fin 1 => false)
  have hl := List.length_pos_of_mem (hm false)
  have : NeZero x.length := ⟨hl.ne'⟩
  obtain ⟨y,hy,hq,hm',hn⟩ := h.loop ho hz hr (listWord x)
  have hl' := List.length_pos_of_mem (hm' false)
  let β := min (ρ x) (ρ y)
  have hb : 0 < β := lt_min hp hq
  have hb' : β ≤ 1 := (min_le_left ..).trans (h.le_one hz x)
  let n := x.length*y.length
  have : NeZero n := ⟨(Nat.mul_pos hl hl').ne'⟩
  have of_length {m : ℕ} (w : Word) (hw : w.length = m) : ∃ u : Fin m → Bool, List.ofFn u = w := by
    subst m
    exact ⟨w.get,List.ofFn_get _⟩
  obtain ⟨u,hu⟩ := of_length (m := n) (copies x y.length) (length_copies ..)
  obtain ⟨v,hv⟩ := of_length (m := n) (copies y x.length) (by rw [length_copies,Nat.mul_comm])
  have su : Function.Surjective u := by
    intro b
    apply (List.mem_ofFn' ..).mp
    rw [hu]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl'.ne'
    simp [hj,copies,hm]
  have sv : Function.Surjective v := by
    intro b
    apply (List.mem_ofFn' ..).mp
    rw [hv]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    simp [hj,copies,hm']
  refine ⟨n,‹NeZero n›,u,v,β,hb,hb',?_,?_,zone su sv ?_ q⟩
  · rw [hu]; exact (good h hb hb' hx hl (min_le_left ..)).copies hb.le _
  · rw [hv]; exact (good h hb hb' hy hl' (min_le_right ..)).copies hb.le _
  intro heq
  have hp' : 0 < orbit u (List.ofFn v) := by
    rw [← (orbit_eq_iff v u).mpr heq,orbit_pos,List.length_ofFn]
    exact ⟨0,read_zero _⟩
  rw [orbit_pos,List.length_ofFn] at hp'
  obtain ⟨i,hi⟩ := hp'
  have hs : 0 < orbit (listWord x) (List.ofFn u ++ List.ofFn u) := by
    rw [hu,← copies_add,orbit_pos,length_copies]
    refine ⟨0,?_⟩
    rw [read_copies,show List.ofFn (listWord x) = x from List.ofFn_get x]
  have ht := orbit_double u i _ hs
  rw [hi,hv] at ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [show copies y x.length = copies y j ++ y by rw [hj,copies]] at ht
  exact hn (ht.trans_le ((orbit (listWord x)).append_le_right ..))

private def blank : Links := ⟨[],[],[],[]⟩

private theorem good_tail [NeZero p] {u v : Fin p → Bool} (A : Zone u v q)
    (hu : Good μ z β (List.ofFn u)) (hv : Good μ z β (List.ofFn v)) (hb : 0 ≤ β)
    (n m : ℕ) : A.Every 0 n (A.band n) (List.replicate m blank) (fun y _ => Good μ z β y) := by
  induction m with
  | zero => exact hu.copies hb _
  | succ m ih =>
    rw [List.replicate_succ, Zone.Every]
    intro low i _
    apply ih.mono
    intro y _ hy
    apply Good.append _ hy hb
    simp only [Zone.unitWord, Zone.block, Zone.island, blank, List.nil_append, List.append_nil]
    exact ((hu.copies hb _).append ((hv.copies hb _).append (hu.copies hb _) hb) hb).append
      (hu.copies hb _) hb

private def outsideLaw (μ : StationaryLaw) (z : Word) (ρ : Word → ℝ) (l r : Word) :=
  μ (l++z) * ρ r / (μ z * ρ [])

private theorem outside_joint (h : Common μ z ρ) (hz : 0 < μ z) (hr : 0 < ρ []) :
    Joint (outsideLaw μ z ρ) := by
  refine ⟨div_self (mul_pos hz hr).ne',fun l r =>
    div_nonneg (mul_nonneg (μ.nonneg _) (h.nonneg _)) (mul_pos hz hr).le,?_,?_⟩
  · intro l r
    simp only [outsideLaw, ← add_div, ← add_mul, List.cons_append, μ.left]
  · intro l r
    simp only [outsideLaw, ← add_div, ← mul_add, h.right]

private theorem outside_fits (h : Common μ z ρ) (hz : 0 < μ z) (hr : 0 < ρ [])
    (hb : 0 < β) (hb' : β ≤ 1) {t : ℕ} {P : Law (BitWord t)}
    (hP : ∀ w, 0 < P.mass w → ∃ y, List.ofFn w = z++y ∧ Good μ z β y) :
    Fits μ (outsideLaw μ z ρ) (μ z * ρ [] * β^t) P := by
  intro w hw l r
  obtain ⟨y,hy,hg⟩ := hP w hw
  have ht : y.length ≤ t := by
    have he := congrArg List.length hy
    simp only [List.length_append,List.length_ofFn] at he
    omega
  obtain ⟨a,ha⟩ := ending l hg.1
  rw [hy, ← List.append_assoc l, outsideLaw, mul_comm (μ z * ρ []), mul_assoc,
    mul_div_cancel₀ _ (mul_pos hz hr).ne', mul_comm (β^t), mul_right_comm]
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb' ht) (μ.nonneg _)).trans
      (hg.2 l)) (h.nonneg r)).trans
  rw [ha]
  exact h.lower a r

private theorem bounded (h : Common μ z ρ) (ho : Optimal q μ) (hz : 0 < μ z)
    (hr : 0 < ρ []) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ M : ℝ, ∀ {t : ℕ} (P Q : Law (BitWord t)),
      (∀ w, 0 < P.mass w → ∃ y, List.ofFn w = z++y ∧ Good μ z β y) →
      (∀ w, 0 < Q.mass w → ∃ y, List.ofFn w = z++y ∧ Good μ z β y) →
      gapTV q P Q * (t+1:ℝ) ≤ 1 → bill q Q - bill q P ≤ M := by
  obtain ⟨K,hK,hg⟩ := gapBill q
  let a := μ z * ρ []
  have ha : 0 < a := mul_pos hz hr
  have ha' : a ≤ 1 := (h.marginal []).trans (prob_le ..)
  let D := K + (-lg a) + (-lg β)
  have ha₀ : 0 ≤ -lg a := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos ha.le ha') log_two.le)
  have hb₀ : 0 ≤ -lg β := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos hb.le hb') log_two.le)
  have hD : 0 ≤ D := add_nonneg (add_nonneg hK.le ha₀) hb₀
  refine ⟨K + 2 * fee (lg (1/a)) + 2 * D,?_⟩
  intro t P Q hp hq ht
  have hl (x) : outsideLaw μ z ρ x [] ≤ 1/a * μ x := by
    rw [outsideLaw, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (μ.nonneg _)
      (h.le_one hz [])).trans (μ.append_le_left ..)) ha.le
  have hu (x) : outsideLaw μ z ρ [] x ≤ 1/a * μ x := by
    rw [outsideLaw, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((h.marginal x).trans (μ.append_le_right ..)) ha.le
  have hh := hg μ ho t P Q (outsideLaw μ z ρ) (a*β^t) (1/a) (outside_joint h hz hr)
    (mul_pos ha (pow_pos hb _)) ((mul_le_of_le_one_right ha.le (pow_le_one₀ hb.le hb')).trans ha')
    ((one_le_div ha).mpr ha') (outside_fits h hz hr hb hb' hp)
    (outside_fits h hz hr hb hb' hq) hl hu
  have he : lg (1/(a*β^t)) = -lg a + t*(-lg β) := by
    rw [lg, one_div, log_inv, log_mul ha.ne' (pow_pos hb t).ne', log_pow, lg, lg]
    ring
  have hv : K*(t+1:ℝ) + lg (1/(a*β^t)) ≤ D*(t+1:ℝ) := by
    rw [he]
    unfold D
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) ha₀, hb₀]
  have hn : 0 ≤ gapTV q P Q := div_nonneg (variation_nonneg _) zero_le_two
  apply (le_abs_self _).trans (hh.trans (add_le_add le_rfl ?_))
  apply (mul_le_mul_of_nonneg_left hv (mul_nonneg zero_le_two hn)).trans
  linarith only [mul_le_mul_of_nonneg_left ht hD]

/-- No nonzero common raw-future submeasure, including at the empty marker. -/
theorem no_common (ho : Optimal q μ) (hz : 0 < μ z) (h : Common μ z ρ) : ρ [] = 0 := by
  by_contra hn
  have hr := (h.nonneg []).lt_of_ne (Ne.symm hn)
  obtain ⟨p,hp,u,v,β,hb,hb',hu,hv,⟨A⟩⟩ := periods h ho hz hr
  obtain ⟨M,hM⟩ := bounded h ho hz hr hb hb'
  obtain ⟨m,_,hm⟩ := A.strong
  let ls := List.replicate m blank
  obtain ⟨c,H,hc,ht⟩ := A.contrast (ls := ls) (by simpa [ls]) 0 z [] (θ := 1) zero_lt_one
  obtain ⟨n,h₁,h₂⟩ := (ht.and ((Slope.const (M+H)).lt (Slope.line c) hc)).exists
  obtain ⟨P,Q,hpq,hs,he⟩ := h₁ (A.band n) (Subset.refl _) (by rw [one_mul,A.band_card])
  obtain ⟨hP,hQ⟩ := hpq (fun w => ∃ y, w = z++y ∧ Good μ z β y)
    ((good_tail A hu hv hb.le n m).mono (fun y _ hy =>
      ⟨A.guard n ++ y, by simp [Zone.headWord],(hu.copies hb.le _).append hy hb.le⟩))
  linarith only [h₂,he,hM P Q hP hQ hs]

/-! ## The killed lower transition kernel -/

/-- The two entries are lower bounds on next-letter probabilities after
*every* older prefix. `ω` charges at least the missing mass. -/
structure Minorant (μ : StationaryLaw) (l : Word → Bool → ℝ) (ω : Word → ℝ) : Prop where
  nonneg : ∀ w b, 0 ≤ l w b
  subprob : ∀ w, l w false + l w true ≤ 1
  lower : ∀ a w b, μ (a++w) * l w b ≤ μ (a++w++[b])
  charge : ∀ w, 1 - (l w false + l w true) ≤ ω w

variable {l : Word → Bool → ℝ} {ω : Word → ℝ}

def survival (l : Word → Bool → ℝ) : ℕ → Word → ℝ
  | 0, _ => 1
  | n+1, w => l w false * survival l n (w++[false]) + l w true * survival l n (w++[true])

private def residual (l : Word → Bool → ℝ) (w : Word) := ⨅ n, survival l n w

private def subtree (l : Word → Bool → ℝ) (w : Word) : Word → ℝ
  | [] => residual l w
  | b::x => l w b * subtree l (w++[b]) x

namespace Minorant
variable (h : Minorant μ l ω)
include h

theorem cost_nn (w : Word) : 0 ≤ ω w := (sub_nonneg.mpr (h.subprob w)).trans (h.charge w)

theorem surv_nn (n : ℕ) (w : Word) : 0 ≤ survival l n w := by
  induction n generalizing w with
  | zero => exact zero_le_one
  | succ n ih => exact add_nonneg (mul_nonneg (h.nonneg ..) (ih _)) (mul_nonneg (h.nonneg ..) (ih _))

theorem surv_anti (w : Word) : Antitone (fun n => survival l n w) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing w with
  | zero => simpa [survival] using h.subprob w
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (h.nonneg ..))
      (mul_le_mul_of_nonneg_left (ih _) (h.nonneg ..))

theorem surv_le (n : ℕ) (w : Word) : survival l n w ≤ 1 := h.surv_anti w (Nat.zero_le n)

private theorem lim (w : Word) :
    Tendsto (fun n => survival l n w) atTop (𝓝 (residual l w)) :=
  tendsto_atTop_ciInf (h.surv_anti w) ⟨0,by rintro _ ⟨n,rfl⟩; exact h.surv_nn n w⟩

private theorem harmonic (w : Word) :
    l w false * residual l (w++[false]) + l w true * residual l (w++[true]) =
      residual l w :=
  tendsto_nhds_unique (((h.lim _).const_mul _).add ((h.lim _).const_mul _))
    ((h.lim w).comp (tendsto_add_atTop_nat 1))

private theorem sub_nn (w x : Word) : 0 ≤ subtree l w x := by
  induction x generalizing w with
  | nil => exact ge_of_tendsto' (h.lim _) fun n => h.surv_nn n _
  | cons b x ih => exact mul_nonneg (h.nonneg ..) (ih _)

private theorem sub_common (w : Word) : Common μ w (subtree l w) := by
  refine ⟨h.sub_nn w,?_,?_⟩
  · intro r
    induction r generalizing w with
    | nil => exact h.harmonic w
    | cons b r ih => simp only [List.cons_append, subtree, ← mul_add, ih]
  · intro a r
    induction r generalizing w with
    | nil =>
      rw [List.append_nil]
      exact mul_le_of_le_one_right (μ.nonneg _) (le_of_tendsto' (h.lim w) fun n => h.surv_le n w)
    | cons b r ih =>
      rw [subtree, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right (h.lower a w b) (h.sub_nn _ _)).trans
      simpa only [List.append_assoc, List.singleton_append] using ih (w++[b])

theorem extinction (ho : Optimal q μ) (hz : 0 < μ z) :
    Tendsto (fun n => survival l n z) atTop (𝓝 0) := by
  have hz' : residual l z = 0 := no_common ho hz (h.sub_common z)
  rw [← hz']
  exact h.lim z

end Minorant

/-! ## A uniform bound for every starting depth -/

/-- The conditional two-ray law with the specified raw marker removed. -/
def paths (μ : StationaryLaw) (z : Word) := (Rays.model μ z).slot []

instance : IsFiniteMeasure (paths μ z) := ExteriorModel.finite_slot _ _

private theorem cyl (μ : StationaryLaw) (z y : Word) :
    (paths μ z).real (Rays.rect [] y) = μ (z++y) / μ z :=
  (Rays.model μ z).slot_apply [] [] y

private theorem lower_of_ae (hz : 0 < μ z) (x y : Word) {p : ℝ} {f : Rays → ℝ}
    (hi : Integrable f (paths μ z))
    (hk : (∫ r in Rays.rect x [], f r ∂paths μ z) = μ (x++z++y) / μ z)
    (hd : ∀ᵐ r ∂paths μ z, p ≤ f r) : μ (x++z) * p ≤ μ (x++z++y) := by
  have hb : (∫ _ in Rays.rect x [], p ∂paths μ z) ≤ ∫ r in Rays.rect x [], f r ∂paths μ z :=
    setIntegral_mono_ae (integrableOn_const (measure_ne_top _ _)) hi.integrableOn hd
  have he : (paths μ z).real (Rays.rect x []) = μ (x++z) / μ z := by
    have hx : (paths μ z).real (Rays.rect x []) = μ (x++z++[]) / μ z :=
      (Rays.model μ z).slot_apply [] x []
    simpa only [List.append_nil] using hx
  rwa [setIntegral_const,smul_eq_mul,he,div_mul_eq_mul_div,hk,div_le_div_iff_of_pos_right hz] at hb

/-- `K r y` is a version of the conditional probability of the future
cylinder `y` given the past: only its defining integrals are needed. -/
theorem no_common_ae (ho : Optimal q μ) (hz : 0 < μ z) (K : Rays → Word → ℝ)
    (hi : ∀ y, Integrable (fun r => K r y) (paths μ z))
    (hk : ∀ x y, (∫ r in Rays.rect x [], K r y ∂paths μ z) = μ (x++z++y) / μ z)
    (hn : ∀ y, 0 ≤ ρ y) (hr : ∀ y, ρ (y++[false]) + ρ (y++[true]) = ρ y)
    (hd : ∀ᵐ r ∂paths μ z, ∀ y, ρ y ≤ K r y) : ρ [] = 0 := by
  apply no_common ho hz
  refine ⟨hn,hr,?_⟩
  intro x y
  exact lower_of_ae hz x y (hi y) (hk x y) (hd.mono fun _ h => h y)

def low (z : Word) (ω : Word → ℝ) (i : ℕ) (B : ℝ) : Set Rays :=
  {r | ∀ n : ℕ, (∑ j ∈ range n, ω (z++Rays.future (i+j) r)) ≤ B}

private theorem low_mono (h : Minorant μ l ω) (z : Word) (B : ℝ) :
    Monotone (fun i => low z ω i B) := by
  apply monotone_nat_of_le_succ
  intro i r hr n
  have hw := hr (n+1)
  rw [sum_range_succ'] at hw
  simp only [Nat.add_succ, Nat.add_zero] at hw
  simp only [Nat.succ_add]
  exact le_trans (le_add_of_nonneg_right (h.cost_nn _)) hw

private theorem low_step (z y : Word) (ω : Word → ℝ) (B : ℝ) (r : Rays)
    (hr : r ∈ Rays.rect [] y ∩ low z ω y.length B) :
    ω (z++y) ≤ B ∧ ∃ b : Bool, r ∈ Rays.rect [] (y++[b]) ∩
      low z ω (y++[b]).length (B-ω (z++y)) := by
  have hy : Rays.future y.length r = y := hr.1.2
  refine ⟨by simpa [hy] using hr.2 1,r.2 y.length,⟨rfl,?_⟩,?_⟩
  · simp only [List.length_append, List.length_singleton, Rays.future_succ, hy]
  · intro n
    have hw := hr.2 (n+1)
    rw [sum_range_succ'] at hw
    simp only [Nat.add_succ,Nat.add_zero,hy] at hw
    rw [le_sub_iff_add_le]
    simpa only [List.length_append,List.length_singleton,Nat.succ_add] using hw

private theorem children_bound (h : Minorant μ l ω) (n : ℕ) (w : Word) (B : ℝ) :
    μ (w++[false]) * (B - ω w + survival l n (w++[false])) +
    μ (w++[true]) * (B - ω w + survival l n (w++[true])) ≤
    μ w * (B + survival l (n+1) w) := by
  have he (b : Bool) : 0 ≤ (μ (w++[b]) - μ w * l w b) * (1-survival l n (w++[b])) :=
    mul_nonneg (sub_nonneg.mpr (h.lower [] w b)) (sub_nonneg.mpr (h.surv_le ..))
  rw [survival]
  linarith only [he false,he true,mul_le_mul_of_nonneg_left (h.charge w) (μ.nonneg w),
    μ.right w,congrArg (· * (B-ω w)) (μ.right w)]

private theorem low_cyl (h : Minorant μ l ω) (hz : 0 < μ z) (n : ℕ) (y : Word)
    {B : ℝ} (hB : 0 ≤ B) :
    (paths μ z).real (Rays.rect [] y ∩ low z ω y.length B) ≤
      μ (z++y) * (B + survival l n (z++y)) / μ z := by
  induction n generalizing y B with
  | zero =>
    refine (measureReal_mono Set.inter_subset_left).trans ?_
    rw [cyl]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (μ.nonneg _)
      (le_add_of_nonneg_left hB)) hz.le
  | succ n ih =>
    by_cases hb : ω (z++y) ≤ B
    · let E := fun b : Bool => Rays.rect [] (y++[b]) ∩
        low z ω (y++[b]).length (B - ω (z++y))
      have hs : Rays.rect [] y ∩ low z ω y.length B ⊆ E false ∪ E true := by
        intro r hr
        obtain ⟨b,hb⟩ := (low_step z y ω B r hr).2
        cases b
        · exact Or.inl hb
        · exact Or.inr hb
      apply (measureReal_mono hs).trans
      apply (measureReal_union_le ..).trans
      apply (add_le_add (ih (y++[false]) (sub_nonneg.mpr hb))
        (ih (y++[true]) (sub_nonneg.mpr hb))).trans
      rw [← add_div, ← List.append_assoc z y, ← List.append_assoc z y]
      exact div_le_div_of_nonneg_right (children_bound h n _ B) hz.le
    · have he : Rays.rect [] y ∩ low z ω y.length B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun r hr => hb (low_step z y ω B r hr).1
      rw [he,measureReal_empty]
      exact div_nonneg (mul_nonneg (μ.nonneg _) (add_nonneg hB (h.surv_nn ..))) hz.le

private theorem low_limit (h : Minorant μ l ω) (ho : Optimal q μ) (hz : 0 < μ z)
    (y : Word) {B : ℝ} (hB : 0 ≤ B) :
    (paths μ z).real (Rays.rect [] y ∩ low z ω y.length B) ≤ μ (z++y) * B / μ z := by
  rcases (μ.nonneg (z++y)).eq_or_lt with he|hp
  · simpa only [← he,zero_mul] using low_cyl h hz 0 y hB
  have ht := (((h.extinction ho hp).const_add B).const_mul (μ (z++y))).div_const (μ z)
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun n => low_cyl h hz n y hB

private theorem future_length (r : Rays) (i : ℕ) : (Rays.future i r).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Rays.future_succ, ih]

/-- Uniformly in the starting depth, a tail costing at most `B`
has conditional probability at most `B`. -/
theorem small_tail (h : Minorant μ l ω) (ho : Optimal q μ) (hz : 0 < μ z)
    (i : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (paths μ z).real (low z ω i B) ≤ B := by
  let E := fun y => Rays.rect [] y ∩ low z ω i B
  have hs : low z ω i B ⊆ ⋃ y ∈ words i, E y := by
    intro r hr
    refine Set.mem_iUnion₂.mpr ⟨Rays.future i r, mem_words.mpr (future_length ..),⟨rfl,?_⟩,hr⟩
    rw [future_length]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le (words i) E).trans
  have e : (∑ y ∈ words i, μ (z++y)*B/μ z) = B := by
    rw [← sum_div,← sum_mul,μ.sum_suffix,mul_div_cancel_left₀ _ hz.ne']
  refine le_trans ?_ e.le
  apply sum_le_sum
  intro y hy
  simpa only [mem_words.mp hy] using low_limit h ho hz y hB

theorem divergence (h : Minorant μ l ω) (ho : Optimal q μ) (hz : 0 < μ z) :
    ∀ᵐ r ∂paths μ z, Tendsto
      (fun n : ℕ => ∑ j ∈ range n, ω (z++Rays.future (j+1) r)) atTop atTop := by
  let bad := {r : Rays | ¬ Tendsto
    (fun n : ℕ => ∑ j ∈ range n, ω (z++Rays.future (j+1) r)) atTop atTop}
  rw [ae_iff]
  change paths μ z bad = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (le_of_forall_pos_le_add fun B hB => ?_) measureReal_nonneg
  rw [zero_add]
  have hs : bad ⊆ ⋃ i, low z ω i B := by
    intro r hr
    let f := fun j : ℕ => ω (z++Rays.future (j+1) r)
    have hf : Summable f :=
      (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun j => h.cost_nn _)).mpr hr
    obtain ⟨N,hN⟩ := (hf.hasSum.tendsto_sum_nat.eventually
      (lt_mem_nhds (sub_lt_self (∑' j, f j) hB))).exists
    refine Set.mem_iUnion.mpr ⟨N+1,?_⟩
    intro n
    have ht := hf.sum_le_tsum (range (N+n)) (fun _ _ => h.cost_nn _)
    rw [sum_range_add] at ht
    have he : (∑ j ∈ range n, f (N+j)) ≤ B := by linarith only [ht,hN]
    simpa only [f,Nat.succ_add] using he
  apply (measureReal_mono hs).trans
  rw [measureReal_def, (low_mono h z B).measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal hB.le
  apply iSup_le
  intro i
  rw [← ENNReal.ofReal_toReal (measure_ne_top (paths μ z) (low z ω i B))]
  exact ENNReal.ofReal_le_ofReal (small_tail h ho hz i hB.le)

/-- Full-past formulation: lower bounds need hold only almost surely,
and the conditional kernels are tested only on supported markers. -/
theorem divergence_ae (ho : Optimal q μ) (hz : 0 < μ z)
    (hn : ∀ w b, 0 ≤ l w b) (hs : ∀ w, l w false + l w true ≤ 1)
    (hc : ∀ w, 1 - (l w false + l w true) ≤ ω w) (K : Word → Bool → Rays → ℝ)
    (hi : ∀ w, 0 < μ w → ∀ b, Integrable (K w b) (paths μ w))
    (hk : ∀ w, 0 < μ w → ∀ b a,
      (∫ r in Rays.rect a [], K w b r ∂paths μ w) = μ (a++w++[b]) / μ w)
    (hd : ∀ w, 0 < μ w → ∀ b, ∀ᵐ r ∂paths μ w, l w b ≤ K w b r) :
    ∀ᵐ r ∂paths μ z, Tendsto
      (fun n : ℕ => ∑ j ∈ range n, ω (z++Rays.future (j+1) r)) atTop atTop := by
  refine divergence ⟨hn,hs,?_,hc⟩ ho hz
  intro a w b
  rcases (μ.nonneg w).eq_or_lt with he|hp
  · have he' := ((μ.append_le_right a w).trans_eq he.symm).antisymm (μ.nonneg _)
    rw [he',zero_mul]
    exact μ.nonneg _
  exact lower_of_ae hp a [b] (hi w hp b) (hk w hp b a) (hd w hp b)

/-- On a supported suffix this is the infimum over all supported finite
extensions to its left. Null extensions do not enter the infimum. -/
def floorProb (μ : StationaryLaw) (w : Word) (b : Bool) :=
  ⨅ a : Word, if 0 < μ (a++w) then μ (a++w++[b]) / μ (a++w)
    else if 0 < μ w then (1:ℝ) else 0

def oscillation (μ : StationaryLaw) (w : Word) :=
  1 - (floorProb μ w false + floorProb μ w true)

theorem canonical (μ : StationaryLaw) : Minorant μ (floorProb μ) (oscillation μ) := by
  let f (w : Word) (b : Bool) (a : Word) := if 0 < μ (a++w) then μ (a++w++[b]) / μ (a++w)
    else if 0 < μ w then (1:ℝ) else 0
  have hn (w b a) : 0 ≤ f w b a := by
    unfold f
    split
    · exact div_nonneg (μ.nonneg _) (μ.nonneg _)
    · split <;> norm_num
  have hu (w b a) : floorProb μ w b ≤ f w b a :=
    ciInf_le (f := f w b) ⟨0,by rintro _ ⟨u,rfl⟩; exact hn ..⟩ _
  refine ⟨fun w b => le_ciInf (hn w b),fun w => ?_,fun a w b => ?_,fun _ => le_rfl⟩
  · apply (add_le_add (hu w false []) (hu w true [])).trans
    by_cases hw : 0 < μ w
    · simp [f,hw,← add_div,μ.right,div_self hw.ne']
    · simp [f,hw]
  · apply (mul_le_mul_of_nonneg_left (hu w b a) (μ.nonneg _)).trans
    rcases (μ.nonneg (a++w)).eq_or_lt with e|hp
    · rw [← e, zero_mul]; exact μ.nonneg _
    · simp [f,hp,mul_div_cancel₀ _ hp.ne']

theorem oscillation_diverges (ho : Optimal q μ) (hz : 0 < μ z) :
    ∀ᵐ r ∂paths μ z, Tendsto
      (fun n : ℕ => ∑ j ∈ range n, oscillation μ (z++Rays.future (j+1) r)) atTop atTop :=
  divergence (canonical μ) ho hz

end
end DeletionCapacity.Structural.RawMinorization
