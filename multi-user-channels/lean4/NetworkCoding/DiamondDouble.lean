module

public import NetworkCoding.Defs
public import K2.Defs

@[expose] public section

/-! Grouping just two uses at a time suffices to implement dyadic amplification.
Odd blocklengths cost at most one unused symbol. -/

namespace NetworkCoding.Diamond

open Finset Real

def double (D : PrimitiveDiamondNet) : PrimitiveDiamondNet where
  a := D.a * D.a
  b := D.b * D.b
  c := D.c * D.c
  a_pos := Nat.mul_pos D.a_pos D.a_pos
  b_pos := Nat.mul_pos D.b_pos D.b_pos
  c_pos := Nat.mul_pos D.c_pos D.c_pos
  W x y z :=
    let i := finProdFinEquiv.symm x
    let j := finProdFinEquiv.symm y
    let k := finProdFinEquiv.symm z
    D.W i.1 j.1 k.1 * D.W i.2 j.2 k.2
  W_nonneg _ _ _ := mul_nonneg (D.W_nonneg _ _ _) (D.W_nonneg _ _ _)
  W_sum_one x := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := D.b) (n := D.b)), Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (finProdFinEquiv (m := D.c) (n := D.c))]
    simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, ← mul_sum, ← sum_mul,
      D.W_sum_one, mul_one]
  c1 := 2 * D.c1
  c2 := 2 * D.c2
  c1_nonneg := mul_nonneg (by norm_num) D.c1_nonneg
  c2_nonneg := mul_nonneg (by norm_num) D.c2_nonneg

variable {D : PrimitiveDiamondNet} {n M A B : ℕ}

private def ungroup (n d : ℕ) : (Fin n → Fin (d*d)) ≃ (Fin (n+n) → Fin d) :=
  (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    ((Equiv.arrowProdEquivProdArrow _ (fun _ => Fin d) (fun _ => Fin d)).trans
      (Fin.appendEquiv n n))

private lemma prob_double (D : PrimitiveDiamondNet)
    (x : Fin n → Fin (D.a*D.a)) (y : Fin n → Fin (D.b*D.b)) (z : Fin n → Fin (D.c*D.c)) :
    (double D).blockProb x y z =
      D.blockProb (ungroup n D.a x) (ungroup n D.b y) (ungroup n D.c z) := by
  unfold PrimitiveDiamondNet.blockProb
  rw [Fin.prod_univ_add]
  simp [ungroup, double, prod_mul_distrib, -Fin.natAdd_eq_addNat]

private def flat (C : DiamondCode (double D) n M A B) : DiamondCode D (n+n) M A B where
  enc m := ungroup n D.a (C.enc m)
  relay1 y := C.relay1 ((ungroup n D.b).symm y)
  relay2 z := C.relay2 ((ungroup n D.c).symm z)
  dec := C.dec

private def pack (C : DiamondCode D (n+n) M A B) : DiamondCode (double D) n M A B where
  enc m := (ungroup n D.a).symm (C.enc m)
  relay1 y := C.relay1 (ungroup n D.b y)
  relay2 z := C.relay2 (ungroup n D.c z)
  dec := C.dec

private lemma flat_error (C : DiamondCode (double D) n M A B) : (flat C).avgError = C.avgError := by
  unfold DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine sum_congr rfl fun m _ => ?_
  rw [DiamondCode.successProb, DiamondCode.successProb, ← Equiv.sum_comp (ungroup n D.b)]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (ungroup n D.c)]
  simp only [flat, Equiv.symm_apply_apply]
  apply sum_congr rfl
  intro z _
  split
  · exact (prob_double D (C.enc m) y z).symm
  · rfl

private lemma pack_error (C : DiamondCode D (n+n) M A B) : (pack C).avgError = C.avgError := by
  rw [← flat_error]
  have h : flat (pack C) = C := by simp [flat, pack]
  rw [h]

private def pad (C : DiamondCode D n M A B) : DiamondCode D (n+1) M A B where
  enc m := Fin.cons ⟨0, D.a_pos⟩ (C.enc m)
  relay1 y := C.relay1 (fun i => y i.succ)
  relay2 z := C.relay2 (fun i => z i.succ)
  dec := C.dec

private lemma pad_error (C : DiamondCode D n M A B) : (pad C).avgError = C.avgError := by
  unfold DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine sum_congr rfl fun m _ => ?_
  let x : Fin D.a := ⟨0, D.a_pos⟩
  have hrow : ∑ y, ∑ z, (D.W x y z : ℝ) = 1 := by exact_mod_cast D.W_sum_one x
  rw [DiamondCode.successProb, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin D.b)),
    Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin D.c)),
    Fintype.sum_prod_type]
  simp only [pad, PrimitiveDiamondNet.blockProb, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, ← mul_ite_zero, ← mul_sum, ← sum_mul, hrow, one_mul, x]
  rfl

private lemma pad_to {t : ℕ} (C : DiamondCode D t M A B) (h : n = t ∨ n = t+1) :
    ∃ K : DiamondCode D n M A B, K.avgError = C.avgError := by
  rcases h with rfl | rfl
  · exact ⟨C, rfl⟩
  · exact ⟨pad C, pad_error C⟩

theorem capacity_double (D : PrimitiveDiamondNet) :
    DiamondCapacity (double D) = 2 * DiamondCapacity D := by
  apply le_antisymm
  · let r := DiamondCapacity (double D)
    have hr : DiamondAchievable (double D) r := diamondCapacity_achievable _
    suffices h : DiamondAchievable D (r / 2) by
      change r ≤ _
      linarith [h.le_capacity]
    refine ⟨div_nonneg hr.1 (by norm_num), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hr.2 ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (r / ε)
    refine ⟨2 * (N + K + 1), fun n hn hn' => ?_⟩
    let t := n / 2
    have ht : N ≤ t ∧ K ≤ t ∧ 0 < t ∧ (n = t+t ∨ n = t+t+1) := by dsimp [t]; omega
    obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hM, he⟩ := hN t ht.1 ht.2.2.1
    obtain ⟨L, hl⟩ := pad_to (flat C) ht.2.2.2
    refine ⟨M, A, B, L, hm, ha, hb, ?_, ?_, ?_, hl.le.trans ((flat_error C).le.trans he)⟩
    all_goals
      have hnt : (t : ℝ) + t ≤ n := by exact_mod_cast (by dsimp [t]; omega : t+t ≤ n)
    · simp only [double, Rat.cast_mul, Rat.cast_ofNat] at hA
      linarith [mul_le_mul_of_nonneg_right hnt (Rat.cast_nonneg.mpr D.c1_nonneg : (0 : ℝ) ≤ D.c1)]
    · simp only [double, Rat.cast_mul, Rat.cast_ofNat] at hB
      linarith [mul_le_mul_of_nonneg_right hnt (Rat.cast_nonneg.mpr D.c2_nonneg : (0 : ℝ) ≤ D.c2)]
    · have htn : (n : ℝ) ≤ t + (t : ℝ) + 1 :=
        by exact_mod_cast (by dsimp [t]; omega : n ≤ t+t+1)
      have hcost := (div_lt_iff₀ hε).mp (hK.trans_le (Nat.cast_le.mpr ht.2.1))
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn' : (0 : ℝ) < n)]
      rw [le_div_iff₀ (Nat.cast_pos.mpr ht.2.2.1 : (0 : ℝ) < t)] at hM
      linarith [mul_le_mul_of_nonneg_right htn hr.1, mul_le_mul_of_nonneg_right hnt hε.le,
        mul_pos (Nat.cast_pos.mpr ht.2.2.1 : (0 : ℝ) < t) hε]
  · have hr := diamondCapacity_achievable D
    apply DiamondAchievable.le_capacity
    refine ⟨mul_nonneg (by norm_num) hr.1, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hr.2 (ε/2) (half_pos hε)
    refine ⟨N, fun n hn hn' => ?_⟩
    obtain ⟨M, A, B, C, hm, ha, hb, hA, hB, hM, he⟩ := hN (n+n) (by omega) (by omega)
    refine ⟨M, A, B, pack C, hm, ha, hb, ?_, ?_, ?_, (pack_error C).le.trans
      (he.trans (half_lt_self hε).le)⟩
    · simp only [double, Rat.cast_mul, Rat.cast_ofNat]; push_cast at hA; linarith
    · simp only [double, Rat.cast_mul, Rat.cast_ofNat]; push_cast at hB; linarith
    · rw [le_div_iff₀ (Nat.cast_pos.mpr hn' : (0 : ℝ) < n)]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ↑(n+n))] at hM
      push_cast at hM
      linarith

def mulPair (p q : ℕ × ℕ) : ℕ × ℕ :=
  K2.reduceFrac (p.1 * q.1, p.2 * q.2)

lemma mulPair_spec {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulPair (nonnegRatPair x) (nonnegRatPair y) = nonnegRatPair (x * y) := by
  unfold mulPair
  rw [K2.reduceFrac_eq_ratToPair _ _ (Nat.mul_pos (DiamondTable.reduced_pair hx).1
    (DiamondTable.reduced_pair hy).1), Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
    nonnegRatPair_div hx, nonnegRatPair_div hy]
  rfl

open Primrec in
lemma primrec_mulPair : Primrec₂ mulPair :=
  (K2.primrec_reduceFrac.comp ((nat_mul.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_mul.comp (snd.comp fst) (snd.comp snd)))).to₂

def readAt (r : RawDiamond) (x y z : ℕ) :=
  let b := r.1.2.1
  let c := r.1.2.2.1
  r.1.2.2.2.getD (z + c*y + b*c*x) (0,1)

private lemma readAt_spec (D : PrimitiveDiamondNet) (x : Fin D.a) (y : Fin D.b) (z : Fin D.c) :
    readAt D.toRaw x.val y.val z.val = nonnegRatPair (D.W x y z) := by
  change D.toRaw.1.2.2.2.getD (finProdFinEquiv (x, finProdFinEquiv (y,z))).val _ = _
  rw [List.getD_eq_getElem?_getD, D.toRaw_prob]
  rfl

def squareEntry (r : RawDiamond) (k : ℕ) :=
  let a := r.1.1
  let b := r.1.2.1
  let c := r.1.2.2.1
  let l := (b*b)*(c*c)
  let x := k/l
  let y := k%l / (c*c)
  let z := k%l % (c*c)
  mulPair (readAt r (x/a) (y/b) (z/c)) (readAt r (x%a) (y%b) (z%c))

def doubleRaw (r : RawDiamond) : RawDiamond :=
  let a := r.1.1
  let b := r.1.2.1
  let c := r.1.2.2.1
  ((a*a, b*b, c*c, (List.range (a*a * (b*b * (c*c)))).map (squareEntry r)),
    mulPair (2,1) r.2.1, mulPair (2,1) r.2.2)

open Primrec in
lemma primrec_doubleRaw : Primrec doubleRaw := by
  have ha : Primrec (fun r : RawDiamond => r.1.1) := fst.comp fst
  have hb : Primrec (fun r : RawDiamond => r.1.2.1) := fst.comp (snd.comp fst)
  have hc : Primrec (fun r : RawDiamond => r.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have ht : Primrec (fun r : RawDiamond => r.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have hl := nat_mul.comp (nat_mul.comp hb hb) (nat_mul.comp hc hc)
  have he : Primrec₂ squareEntry := by
    have hw := hl.comp (fst : Primrec (@Prod.fst RawDiamond ℕ))
    have hx := nat_div.comp snd hw
    have hy := nat_div.comp (nat_mod.comp snd hw) ((nat_mul.comp hc hc).comp fst)
    have hz := nat_mod.comp (nat_mod.comp snd hw) ((nat_mul.comp hc hc).comp fst)
    have hr {x y z : RawDiamond × ℕ → ℕ} (px : Primrec x) (py : Primrec y) (pz : Primrec z) :
        Primrec (fun p => readAt p.1 (x p) (y p) (z p)) :=
      (list_getD (0,1)).comp (ht.comp fst)
        (nat_add.comp (nat_add.comp pz (nat_mul.comp (hc.comp fst) py))
          (nat_mul.comp ((nat_mul.comp hb hc).comp fst) px))
    exact (primrec_mulPair.comp
      (hr (nat_div.comp hx (ha.comp fst)) (nat_div.comp hy (hb.comp fst))
        (nat_div.comp hz (hc.comp fst)))
      (hr (nat_mod.comp hx (ha.comp fst)) (nat_mod.comp hy (hb.comp fst))
        (nat_mod.comp hz (hc.comp fst)))).to₂
  have htab := list_map (list_range.comp (nat_mul.comp (nat_mul.comp ha ha) hl)) he
  exact ((nat_mul.comp ha ha).pair ((nat_mul.comp hb hb).pair ((nat_mul.comp hc hc).pair
    htab))).pair ((primrec_mulPair.comp (const (2,1)) (fst.comp snd)).pair
      (primrec_mulPair.comp (const (2,1)) (snd.comp snd)))

lemma doubleRaw_spec (D : PrimitiveDiamondNet) : doubleRaw D.toRaw = (double D).toRaw := by
  have hd (q : ℚ) (h : 0 ≤ q) : mulPair (2,1) (nonnegRatPair q) = nonnegRatPair (2*q) :=
    mulPair_spec (by norm_num : (0 : ℚ) ≤ 2) h
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    (Prod.ext (hd _ D.c1_nonneg) (hd _ D.c2_nonneg))
  apply List.ext_getElem (by simp [doubleRaw, PrimitiveDiamondNet.toRaw, double])
  intro k hk hk'
  simp only [doubleRaw, PrimitiveDiamondNet.toRaw, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  let p := finProdFinEquiv.symm (⟨k, by simpa [doubleRaw, PrimitiveDiamondNet.toRaw] using hk⟩ :
    Fin (D.a*D.a * (D.b*D.b * (D.c*D.c))))
  let q := finProdFinEquiv.symm p.2
  let x := finProdFinEquiv.symm p.1
  let y := finProdFinEquiv.symm q.1
  let z := finProdFinEquiv.symm q.2
  exact (congrArg₂ mulPair (readAt_spec D x.1 y.1 z.1) (readAt_spec D x.2 y.2 z.2)).trans
    (mulPair_spec (D.W_nonneg _ _ _) (D.W_nonneg _ _ _))

theorem doubling_spec (D : PrimitiveDiamondNet) (m : ℕ) :
    doubleRaw^[m] D.toRaw = (double^[m] D).toRaw ∧
    DiamondCapacity (double^[m] D) = 2^m * DiamondCapacity D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, doubleRaw_spec,
      capacity_double, ih.2, pow_succ', mul_assoc]
    exact ⟨rfl, rfl⟩

end NetworkCoding.Diamond

#print axioms NetworkCoding.Diamond.doubling_spec
