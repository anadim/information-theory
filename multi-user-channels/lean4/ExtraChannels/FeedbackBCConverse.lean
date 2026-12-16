module

public import K2.ZPCtoFA
public import IC.FourColor
public import IC.Registry
public import Relay.BudgetAndCoupling
public import Relay.ClockAndReplication
public import Relay.MainTheorem
public import ExtraChannels.FeedbackBCDefs
public import ExtraChannels.FeedbackBC
public import ExtraChannels.ZInterference

@[expose] public section

noncomputable section
namespace ExtraChannels
namespace FeedbackBC

open Finset Relay.Budget
open scoped Classical

variable {Ω A B D : Type} [Fintype Ω] {n : ℕ}

private def past (x : Ω → Fin n → A) (k : ℕ) (ω : Ω) :=
  fun i : Fin n => fun _ : i.val < k => x ω i

omit [Fintype Ω] in
private lemma past_eq {x : Ω → Fin n → A} {k : ℕ} {ω ω' : Ω} :
    past x k ω = past x k ω' ↔ ∀ i : Fin n, i.val < k → x ω i = x ω' i :=
  ⟨fun h i hi => congrFun (congrFun h i) hi, fun h => funext fun i => funext (h i)⟩

private lemma past_step (x : Ω → Fin n → A) (i : Fin n) (c : Ω → B) :
    condH (past x (i.val + 1)) c =
      condH (fun ω => x ω i) (fun ω => (past x i.val ω, c ω)) +
      condH (past x i.val) c := by
  rw [← condH_chain]
  unfold condH
  congr 1
  apply H_congr
  intro u v
  simp only [Prod.mk.injEq, past_eq]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => ⟨h i (by omega), fun j hj => h j (by omega)⟩,
    fun ⟨hi,h⟩ j hj => by
      by_cases e : j = i
      · rw [e]; exact hi
      · exact h j (by omega)⟩

private lemma condH_of_factor (x : Ω → A) (y : Ω → D) (c : Ω → B)
    (h : ∀ u v, y u = y v → c u = c v → x u = x v) :
    condH x c ≤ condH y c := by
  unfold condH
  exact sub_le_sub (H_le_of_factors _ _ fun u v e =>
    Prod.ext (h u v (Prod.mk.inj e).1 (Prod.mk.inj e).2) (Prod.mk.inj e).2) le_rfl

private lemma condH_flip (x : Ω → A) (c : Ω → B) (e : Equiv.Perm Ω)
    (he : ∀ u v, c (e u) = c (e v) ↔ c u = c v) :
    condH (fun u => x (e u)) c = condH x c := by
  unfold condH
  congr 1
  rw [← H_equiv e (fun u => (x u, c u))]
  exact H_congr _ _ fun u v => by simp only [Prod.mk.injEq, he]

/-- A fresh fair switch is enough for the entropy lock. Flipping just the
current switch leaves both current inputs and all earlier outputs unchanged.
Given the two counterfactual outputs, the input table can be recovered. -/
theorem causal_lock [Fintype A]
    (x : Ω → Fin n → D) (y : Ω → Fin n → A) (c : Ω → B)
    (flip : Fin n → Equiv.Perm Ω)
    (hc : ∀ i u v, c (flip i u) = c (flip i v) ↔ c u = c v)
    (hp : ∀ i u j, j < i → y (flip i u) j = y u j)
    (hx : ∀ i u v, c u = c v → y u i = y v i →
      y (flip i u) i = y (flip i v) i → x u i = x v i) :
    condH x c ≤ 2 * condH y c := by
  let z := fun u i => (x u i, y u i)
  have aux (k : ℕ) (hk : k ≤ n) : condH (past z k) c ≤ 2 * condH (past y k) c := by
    induction k with
    | zero =>
      have zero {E : Type} (w : Ω → Fin n → E) : condH (past w 0) c = 0 := by
        unfold condH
        exact sub_eq_zero.mpr (H_congr _ _ fun u v => by simp [past_eq])
      simp [zero]
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      let r := fun u => (past y k u, c u)
      let a := fun u => y u i
      let b := fun u => y (flip i u) i
      have hr (u v : Ω) : r (flip i u) = r (flip i v) ↔ r u = r v := by
        have h (u : Ω) : past y k (flip i u) = past y k u :=
          past_eq.mpr fun j hj => hp i u j hj
        simp only [r, Prod.mk.injEq, h, hc]
      have hpair : condH (fun u => (b u, a u)) r ≤ 2 * condH a r := by
        rw [condH_chain]
        have h := condH_comp_le b (fun u => (a u, r u)) Prod.snd
        have he : condH b r = condH a r := condH_flip a r (flip i) hr
        exact (add_le_add h (le_refl (condH a r))).trans_eq (by
          change condH b r + _ = _; rw [he, two_mul])
      have hstep : condH (fun u => z u i) (fun u => (past z k u, c u)) ≤
          2 * condH a r := by
        let f := fun p : ((j : Fin n) → j.val < k → D × A) × B =>
          ((fun j h => (p.1 j h).2), p.2)
        have h1 : condH (fun u => (b u, a u)) (fun u => (past z k u, c u)) ≤
            condH (fun u => (b u, a u)) r :=
          condH_comp_le _ _ f
        refine (condH_of_factor _ (fun u => (b u,a u)) _ ?_).trans (h1.trans hpair)
        intro u v h e
        exact Prod.ext (hx i u v (Prod.mk.inj e).2 (Prod.mk.inj h).2
          (Prod.mk.inj h).1) (Prod.mk.inj h).2
      rw [past_step z i, past_step y i, mul_add]
      exact add_le_add hstep (ih (by omega))
  have h₁ : condH x c ≤ condH (past z n) c :=
    condH_of_factor _ _ _ fun _ _ h _ => funext fun i =>
      congrArg Prod.fst (past_eq.mp h i i.isLt)
  have h₂ : condH (past y n) c ≤ condH y c :=
    condH_of_factor _ _ _ fun _ _ h _ => past_eq.mpr fun i _ => congrFun h i
  exact h₁.trans ((aux n le_rfl).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

private lemma switch_recover (k : Bool) (t x : A → Bool) (j : A) :
    (mask k t x j ^^ mask (!k) t x j) = x j := by
  unfold mask
  cases k <;> cases t j <;> cases x j <;> rfl

/-- The side variable may include the first message and the whole unmasked
tape. Neither the payload nor the table has to be nonadaptive. -/
theorem switch_lock [Fintype A]
    (t x : Ω → Fin n → A → Bool) (k : Ω → Fin n → Bool) (side : Ω → B)
    (flip : Fin n → Equiv.Perm Ω)
    (hs : ∀ i u, side (flip i u) = side u)
    (hk : ∀ i u j, k (flip i u) j = if j = i then !k u j else k u j)
    (ht : ∀ i u j, j ≤ i → t (flip i u) j = t u j)
    (hx : ∀ i u j, j ≤ i → x (flip i u) j = x u j) :
    condH x (fun u => (side u, k u)) ≤
      2 * condH (fun u i => mask (k u i) (t u i) (x u i)) (fun u => (side u, k u)) := by
  apply causal_lock _ _ _ flip
  · intro i u v
    simp only [Prod.mk.injEq, hs, funext_iff (f := k _), hk]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    by_cases h : j = i <;> simp [h]
  · intro i u j hj
    simp only [hk, ite_eq_right hj.ne, ht _ _ _ hj.le, hx _ _ _ hj.le]
  · intro i u v _ h h'
    simp only [hk, ↓reduceIte, ht i _ i le_rfl, hx i _ i le_rfl] at h'
    funext j
    rw [← switch_recover (k u i) (t u i) (x u i) j, h, h', switch_recover]

#print axioms causal_lock
#print axioms switch_lock

end FeedbackBC

open Relay (finPowEquiv)
open Relay.RelayCode (packWordEquiv)

namespace FeedbackDMBC

/-- Only the rational table is grouped; there is still a single encoder. -/
abbrev parallel (W : FeedbackDMBC) (t : ℕ) : FeedbackDMBC where
  a := W.a ^ t
  b := W.b ^ t
  c := W.c ^ t
  a_pos := pow_pos W.a_pos t
  b_pos := pow_pos W.b_pos t
  c_pos := pow_pos W.c_pos t
  W x y z := ∏ k : Fin t, W.W (finPowEquiv W.a W.a_pos t x k)
    (finPowEquiv W.b W.b_pos t y k) (finPowEquiv W.c W.c_pos t z k)
  W_nonneg _ _ _ := Finset.prod_nonneg fun _ _ => W.W_nonneg ..
  W_sum_one x := (W.toRelay.parallel t).W_sum_one x ⟨0, (W.toRelay.parallel t).b_pos⟩

theorem toRelay_parallel (W : FeedbackDMBC) (t : ℕ) :
    (W.parallel t).toRelay = W.toRelay.parallel t :=
  congrArg Subtype.val (tableEquiv.apply_symm_apply
    ⟨W.toRelay.parallel t, show 1 ^ t = 1 from one_pow t⟩)

theorem computable_parallel : Computable₂ parallel := by
  change Computable (fun p : FeedbackDMBC × ℕ => p.1.parallel p.2)
  rw [computable_iff]
  simp only [toRelay_parallel]
  exact Relay.RationalRelayChannel.computable_parallel.comp
    (primrec_toRelay.to_comp.comp Computable.fst) Computable.snd

theorem parallel_apply (W : FeedbackDMBC) (t : ℕ) (x y z) :
    (W.parallel t).W x y z =
      ∏ k : Fin t, W.W (finPowEquiv W.a W.a_pos t x k)
        (finPowEquiv W.b W.b_pos t y k) (finPowEquiv W.c W.c_pos t z k) := rfl

theorem FlatDyadic.parallel {W : FeedbackDMBC} (h : W.FlatDyadic) (t : ℕ) :
    (W.parallel t).FlatDyadic := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d * t, fun x y z => ?_⟩
  rw [parallel_apply]
  refine Classical.or_iff_not_imp_left.mpr fun hn => ?_
  calc
    _ = ∏ _ : Fin t, 1 / (2 : ℚ) ^ d := Finset.prod_congr rfl fun k hk =>
      (hd _ _ _).resolve_left fun h0 => hn (Finset.prod_eq_zero hk h0)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow, pow_mul]

end FeedbackDMBC

namespace FeedbackBCCode

open Finset

variable {W : FeedbackDMBC} {n t M1 M2 : ℕ}

/-- Each stream uses both of its own feedback histories, and neither history
contains any output from the vector being chosen. -/
def parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) :
    FeedbackBCCode (W.parallel t) n (M1 ^ t) (M2 ^ t) where
  enc i m₁ m₂ y z := (finPowEquiv W.a W.a_pos t).symm fun k =>
    C.enc i (finPowEquiv M1 C.M1_pos t m₁ k) (finPowEquiv M2 C.M2_pos t m₂ k)
      (fun j => finPowEquiv W.b W.b_pos t (y j) k)
      (fun j => finPowEquiv W.c W.c_pos t (z j) k)
  dec1 y := (finPowEquiv M1 C.M1_pos t).symm fun k =>
    C.dec1 fun i => finPowEquiv W.b W.b_pos t (y i) k
  dec2 z := (finPowEquiv M2 C.M2_pos t).symm fun k =>
    C.dec2 fun i => finPowEquiv W.c W.c_pos t (z i) k

theorem blockProb_parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) (m₁ m₂ y z) :
    (C.parallel t).blockProb m₁ m₂ y z =
      ∏ k : Fin t, C.blockProb (finPowEquiv M1 C.M1_pos t m₁ k)
        (finPowEquiv M2 C.M2_pos t m₂ k)
        (fun i => finPowEquiv W.b W.b_pos t (y i) k)
        (fun i => finPowEquiv W.c W.c_pos t (z i) k) := by
  unfold blockProb
  simp only [FeedbackDMBC.parallel, Rat.cast_prod, input, parallel, past, Equiv.apply_symm_apply]
  exact prod_comm

private def streams (a : ℕ) (ha : 0 < a) (n t : ℕ) :
    (Fin t → Fin n → Fin a) ≃ (Fin n → Fin (a ^ t)) :=
  (Equiv.piComm fun _ _ => Fin a).trans
    ((Equiv.refl _).arrowCongr (finPowEquiv a ha t).symm)

private lemma sum_streams {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : Fin t → (Fin n → Fin a) → (Fin n → Fin b) → ℝ) :
    (∑ y : Fin n → Fin (a ^ t), ∑ z : Fin n → Fin (b ^ t),
      ∏ k, f k (fun i => finPowEquiv a ha t (y i) k) (fun i => finPowEquiv b hb t (z i) k)) =
      ∏ k, ∑ y, ∑ z, f k y z := by
  have hs {c : ℕ} (hc : 0 < c) (w : Fin t → Fin n → Fin c) (i : Fin n) :
      finPowEquiv c hc t (streams c hc n t w i) = fun k => w k i :=
    Equiv.apply_symm_apply _ _
  rw [← Equiv.sum_comp (streams a ha n t), Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (streams b hb n t), Fintype.prod_sum]
  simp only [hs]

theorem success_parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) :
    1 - (C.parallel t).avgJointError = (1 - C.avgJointError) ^ t := by
  have hm : ((↑(M1 ^ t) : ℝ) * ↑(M2 ^ t)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (pow_pos C.M1_pos t).ne')
      (Nat.cast_ne_zero.mpr (pow_pos C.M2_pos t).ne')
  apply mul_right_cancel₀ hm
  rw [(C.parallel t).success_mass, Nat.cast_pow, Nat.cast_pow, ← mul_pow, ← mul_pow,
    C.success_mass]
  simp only [blockProb_parallel]
  simpa only [parallel, Equiv.apply_symm_apply, prod_const, card_univ, Fintype.card_fin] using
    sum_streams (t := t) W.b_pos W.c_pos (fun _ y z => C.blockProb (C.dec1 y) (C.dec2 z) y z)

theorem joint_success_parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) (i j) :
    1 - (C.parallel t).jointError i j =
      ∏ k : Fin t, (1 - C.jointError (finPowEquiv M1 C.M1_pos t i k)
        (finPowEquiv M2 C.M2_pos t j k)) := by
  rw [(C.parallel t).joint_success_mass]
  simp_rw [C.joint_success_mass]
  rw [← sum_streams W.b_pos W.c_pos (t := t) (n := n)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [blockProb_parallel, prod_ite_zero]
  simp only [parallel, Equiv.symm_apply_eq, funext_iff, mem_univ, forall_true_left, forall_and]

/-- All streams may carry the same worst message pair. Their channel draws
are still independent, so the worst success probability also factors. -/
theorem max_success_parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) :
    1 - (C.parallel t).maxJointError = (1 - C.maxJointError) ^ t := by
  apply le_antisymm
  · obtain ⟨⟨i,j⟩, _, he⟩ := exists_mem_eq_sup' C.pairs_nonempty (fun p => C.jointError p.1 p.2)
    change C.maxJointError = C.jointError i j at he
    have h := sub_le_sub_left ((C.parallel t).jointError_le_maxJointError
      ((finPowEquiv M1 C.M1_pos t).symm fun _ => i)
      ((finPowEquiv M2 C.M2_pos t).symm fun _ => j)) 1
    simpa only [joint_success_parallel, Equiv.apply_symm_apply, prod_const, card_univ,
      Fintype.card_fin, he] using h
  · rw [le_sub_comm, maxJointError_le_iff]
    intro i j
    rw [le_sub_comm, joint_success_parallel]
    calc
      _ = ∏ _ : Fin t, (1 - C.maxJointError) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => sub_nonneg.mpr C.maxJointError_le_one)
        fun _ _ => sub_le_sub_left (C.jointError_le_maxJointError ..) _

private lemma error_bound {e e' : ℝ} (he : e ≤ 1) (hp : 1 - e' = (1 - e) ^ t) :
    e' ≤ (t : ℝ) * e := by
  have h := one_add_mul_le_pow (a := -e) (by linarith) t
  rw [← sub_eq_add_neg, ← hp] at h
  linarith

theorem avgJointError_parallel_le (C : FeedbackBCCode W n M1 M2) (t : ℕ) :
    (C.parallel t).avgJointError ≤ (t : ℝ) * C.avgJointError :=
  error_bound C.avgJointError_le_one (C.success_parallel t)

theorem maxJointError_parallel_le (C : FeedbackBCCode W n M1 M2) (t : ℕ) :
    (C.parallel t).maxJointError ≤ (t : ℝ) * C.maxJointError :=
  error_bound C.maxJointError_le_one (C.max_success_parallel t)

theorem zeroError_parallel (C : FeedbackBCCode W n M1 M2) (t : ℕ) (h : C.ZeroError) :
    (C.parallel t).ZeroError := by
  intro m₁ m₂ y z hp
  rw [blockProb_parallel] at hp
  have ok (k : Fin t) := h (finPowEquiv M1 C.M1_pos t m₁ k)
    (finPowEquiv M2 C.M2_pos t m₂ k)
    (fun i => finPowEquiv W.b W.b_pos t (y i) k)
    (fun i => finPowEquiv W.c W.c_pos t (z i) k)
    (lt_of_le_of_ne (C.nonneg_blockProb ..) fun he =>
      hp.ne' (prod_eq_zero (mem_univ k) he.symm))
  refine ⟨(finPowEquiv M1 C.M1_pos t).injective ?_, (finPowEquiv M2 C.M2_pos t).injective ?_⟩
  · simp only [parallel, Equiv.apply_symm_apply]
    exact funext fun k => (ok k).1
  · simp only [parallel, Equiv.apply_symm_apply]
    exact funext fun k => (ok k).2

theorem earlier_group (s : Fin (n * t)) (j : Fin n)
    (hj : j < (finProdFinEquiv.symm s).1) (l : Fin t) : finProdFinEquiv (j,l) < s := by
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective s
  rw [Equiv.symm_apply_apply] at hj
  have h : t * (j.val + 1) ≤ t * i.val := Nat.mul_le_mul_left t hj
  rw [Nat.mul_succ] at h
  simp only [Fin.lt_def, finProdFinEquiv_apply_val]
  omega

def groupHistory {a : ℕ} (ha : 0 < a) (s : Fin (n * t))
    (y : Fin s.val → Fin a) : Fin (finProdFinEquiv.symm s).1.val → Fin (a ^ t) :=
  fun j => (finPowEquiv a ha t).symm fun l =>
    let i := j.castLT (lt_trans j.isLt (finProdFinEquiv.symm s).1.isLt)
    y ⟨(finProdFinEquiv (i,l)).val, earlier_group s i j.isLt l⟩

/-- At scalar time `i*t+k`, only groups strictly before `i` enter either
history. The other `k` outputs already available in group `i` are ignored. -/
def serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) :
    FeedbackBCCode W (n * t) M1 M2 where
  enc s m₁ m₂ y z := finPowEquiv W.a W.a_pos t
    (C.enc (finProdFinEquiv.symm s).1 m₁ m₂
      (groupHistory W.b_pos s y) (groupHistory W.c_pos s z)) (finProdFinEquiv.symm s).2
  dec1 y := C.dec1 (packWordEquiv W.b W.b_pos n t y)
  dec2 z := C.dec2 (packWordEquiv W.c W.c_pos n t z)

theorem input_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) (m₁ m₂ y z)
    (s : Fin (n * t)) :
    C.serialize.input m₁ m₂ y z s = finPowEquiv W.a W.a_pos t (C.input m₁ m₂
      (packWordEquiv W.b W.b_pos n t y) (packWordEquiv W.c W.c_pos n t z)
      (finProdFinEquiv.symm s).1) (finProdFinEquiv.symm s).2 := rfl

/-- Even changing the outputs of earlier coordinates of the current group
cannot change any of the group's inputs. -/
theorem serialize_ignores_current_group (C : FeedbackBCCode (W.parallel t) n M1 M2)
    (m₁ m₂) (i : Fin n) (k : Fin t) {y y' z z'}
    (hy : ∀ j < i, ∀ l : Fin t, y (finProdFinEquiv (j,l)) = y' (finProdFinEquiv (j,l)))
    (hz : ∀ j < i, ∀ l : Fin t, z (finProdFinEquiv (j,l)) = z' (finProdFinEquiv (j,l))) :
    C.serialize.input m₁ m₂ y z (finProdFinEquiv (i,k)) =
      C.serialize.input m₁ m₂ y' z' (finProdFinEquiv (i,k)) := by
  rw [input_serialize, input_serialize, Equiv.symm_apply_apply]
  exact congrArg (fun x => finPowEquiv W.a W.a_pos t x k) (C.input_congr
    (fun j hj => congrArg (finPowEquiv W.b W.b_pos t).symm (funext (hy j hj)))
    (fun j hj => congrArg (finPowEquiv W.c W.c_pos t).symm (funext (hz j hj))))

theorem blockProb_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) (m₁ m₂ y z) :
    C.serialize.blockProb m₁ m₂ y z =
      C.blockProb m₁ m₂ (packWordEquiv W.b W.b_pos n t y) (packWordEquiv W.c W.c_pos n t z) := by
  unfold blockProb
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := t)), Fintype.prod_prod_type]
  simp only [input_serialize, Equiv.symm_apply_apply, FeedbackDMBC.parallel, Rat.cast_prod,
    packWordEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]

theorem jointError_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) (i j) :
    C.serialize.jointError i j = C.jointError i j := by
  unfold jointError
  rw [← Equiv.sum_comp (packWordEquiv W.b W.b_pos n t).symm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (packWordEquiv W.c W.c_pos n t).symm]
  refine sum_congr rfl fun z _ => ?_
  rw [blockProb_serialize]
  simp only [serialize, Equiv.apply_symm_apply]

theorem avgJointError_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) :
    C.serialize.avgJointError = C.avgJointError := by
  unfold avgJointError
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => C.jointError_serialize i j

theorem maxJointError_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) :
    C.serialize.maxJointError = C.maxJointError := by
  apply eq_of_forall_ge_iff
  intro r
  simp only [maxJointError_le_iff, jointError_serialize]

theorem zeroError_serialize (C : FeedbackBCCode (W.parallel t) n M1 M2) (h : C.ZeroError) :
    C.serialize.ZeroError := by
  intro m₁ m₂ y z hp
  rw [blockProb_serialize] at hp
  exact h _ _ _ _ hp

end FeedbackBCCode

private lemma parallel_bounds {n t M1 M2 : ℕ} {R ε e e' : ℝ} (ht : (0 : ℝ) < t)
    (hr : R - ε / t ≤ Real.logb 2 ((M1 : ℝ) * M2) / n) (he : e ≤ ε / t)
    (hp : e' ≤ t * e) :
    t * R - ε ≤ Real.logb 2 ((↑(M1 ^ t) : ℝ) * ↑(M2 ^ t)) / n ∧ e' ≤ ε := by
  rw [Nat.cast_pow, Nat.cast_pow, ← mul_pow, Real.logb_pow, mul_div_assoc]
  refine ⟨?_, hp.trans ((mul_le_mul_of_nonneg_left he ht.le).trans_eq (mul_div_cancel₀ ε ht.ne'))⟩
  simpa only [mul_sub, mul_div_cancel₀ ε ht.ne'] using mul_le_mul_of_nonneg_left hr ht.le

private lemma serialize_rate {n t M1 M2 : ℕ} {R ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hr : R - ε ≤ Real.logb 2 ((M1 : ℝ) * M2) / n) :
    R / t - ε ≤ Real.logb 2 ((M1 : ℝ) * M2) / ↑(n * t) := by
  rw [Nat.cast_mul, ← div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right hr (Nat.cast_nonneg t))
  rw [sub_div]
  exact sub_le_sub_left (div_le_self hε.le (by exact_mod_cast ht)) _

theorem FeedbackBCSumAchievable.parallel {W : FeedbackDMBC} {R : ℝ} {t : ℕ}
    (h : FeedbackBCSumAchievable W R) (ht : 0 < t) :
    FeedbackBCSumAchievable (W.parallel t) (t * R) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine ⟨mul_nonneg ht'.le h.1, fun ε hε N => ?_⟩
  obtain ⟨n, M1, M2, C, hn, hn', hr, he⟩ := h.2 (ε / t) (div_pos hε ht') N
  exact ⟨n, _, _, C.parallel t, hn, hn', parallel_bounds ht' hr he (C.avgJointError_parallel_le t)⟩

theorem FeedbackBCMaxErrorSumAchievable.parallel {W : FeedbackDMBC} {R : ℝ} {t : ℕ}
    (h : FeedbackBCMaxErrorSumAchievable W R) (ht : 0 < t) :
    FeedbackBCMaxErrorSumAchievable (W.parallel t) (t * R) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine ⟨mul_nonneg ht'.le h.1, fun ε hε N => ?_⟩
  obtain ⟨n, M1, M2, C, hn, hn', hr, he⟩ := h.2 (ε / t) (div_pos hε ht') N
  exact ⟨n, _, _, C.parallel t, hn, hn', parallel_bounds ht' hr he (C.maxJointError_parallel_le t)⟩

theorem FeedbackBCSumAchievable.serialize {W : FeedbackDMBC} {R : ℝ} {t : ℕ}
    (h : FeedbackBCSumAchievable (W.parallel t) R) (ht : 0 < t) :
    FeedbackBCSumAchievable W (R / t) := by
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg t), fun ε hε N => ?_⟩
  obtain ⟨n, M1, M2, C, hn, hn', hr, he⟩ := h.2 ε hε N
  exact ⟨_, _, _, C.serialize, hn.trans (Nat.le_mul_of_pos_right n ht), Nat.mul_pos hn' ht,
    serialize_rate ht hε hr, C.avgJointError_serialize.trans_le he⟩

theorem FeedbackBCMaxErrorSumAchievable.serialize {W : FeedbackDMBC} {R : ℝ} {t : ℕ}
    (h : FeedbackBCMaxErrorSumAchievable (W.parallel t) R) (ht : 0 < t) :
    FeedbackBCMaxErrorSumAchievable W (R / t) := by
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg t), fun ε hε N => ?_⟩
  obtain ⟨n, M1, M2, C, hn, hn', hr, he⟩ := h.2 ε hε N
  exact ⟨_, _, _, C.serialize, hn.trans (Nat.le_mul_of_pos_right n ht), Nat.mul_pos hn' ht,
    serialize_rate ht hε hr, C.maxJointError_serialize.trans_le he⟩

private theorem parallel_sup {A B : Set ℝ} {t : ℕ} (ht : 0 < t)
    (ha : BddAbove A) (hb : BddAbove B) (h0 : 0 ∈ A)
    (hp : ∀ r ∈ A, t * r ∈ B) (hs : ∀ r ∈ B, r / t ∈ A) :
    sSup B = (t : ℝ) * sSup A := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  apply le_antisymm
  · refine csSup_le ⟨_, hp 0 h0⟩ fun r hr => ?_
    rw [← div_le_iff₀' ht']
    exact le_csSup ha (hs r hr)
  · rw [← le_div_iff₀' ht']
    refine csSup_le ⟨0, h0⟩ fun r hr => ?_
    rw [le_div_iff₀' ht']
    exact le_csSup hb (hp r hr)

theorem feedbackBCSumCapacity_parallel (W : FeedbackDMBC) {t : ℕ} (ht : 0 < t) :
    FeedbackBCSumCapacity (W.parallel t) = (t : ℝ) * FeedbackBCSumCapacity W :=
  parallel_sup ht (feedbackBCSumAchievable_bddAbove W) (feedbackBCSumAchievable_bddAbove _)
    (zero_feedbackBCSumAchievable W) (fun _ h => FeedbackBCSumAchievable.parallel h ht)
    (fun _ h => FeedbackBCSumAchievable.serialize h ht)

theorem feedbackBCMaxErrorSumCapacity_parallel (W : FeedbackDMBC) {t : ℕ} (ht : 0 < t) :
    FeedbackBCMaxErrorSumCapacity (W.parallel t) = (t : ℝ) * FeedbackBCMaxErrorSumCapacity W :=
  parallel_sup ht (feedbackBCMaxErrorSumAchievable_bddAbove W)
    (feedbackBCMaxErrorSumAchievable_bddAbove _) (zero_feedbackBCMaxErrorSumAchievable W)
    (fun _ h => FeedbackBCMaxErrorSumAchievable.parallel h ht)
    (fun _ h => FeedbackBCMaxErrorSumAchievable.serialize h ht)

theorem feedbackBCZeroErrorSumCapacity_parallel (W : FeedbackDMBC) {t : ℕ} (ht : 0 < t) :
    FeedbackBCZeroErrorSumCapacity (W.parallel t) = (t : ℝ) * FeedbackBCZeroErrorSumCapacity W := by
  refine parallel_sup ht (feedbackBCZeroErrorSumRates_bddAbove W)
    (feedbackBCZeroErrorSumRates_bddAbove _) (zero_mem_feedbackBCZeroErrorSumRates W) ?_ ?_
  · rintro r ⟨n, M1, M2, C, hn, hz, rfl⟩
    exact ⟨n, _, _, C.parallel t, hn, C.zeroError_parallel t hz, by
      rw [Nat.cast_pow, Nat.cast_pow, ← mul_pow, Real.logb_pow, mul_div_assoc]⟩
  · rintro r ⟨n, M1, M2, C, hn, hz, rfl⟩
    exact ⟨_, _, _, C.serialize, Nat.mul_pos hn ht, C.zeroError_serialize hz, by
      rw [Nat.cast_mul, div_div]⟩

/-- Two independent streams over the two-wire channel, serialized to two
scalar uses, carry four distinct messages for each receiver without error. -/
theorem feedbackBC_parallel_toy :
    ∃ C : FeedbackBCCode FeedbackBC.toy 2 4 4, C.ZeroError ∧ C.avgJointError = 0 := by
  let C := (FeedbackBC.toyCode 1).parallel 2
  have hz := C.zeroError_serialize
    ((FeedbackBC.toyCode 1).zeroError_parallel 2 (FeedbackBC.toy_zeroError 1))
  exact ⟨C.serialize, hz, C.serialize.zeroError_iff_avgJointError_zero.mp hz⟩

theorem feedbackBC_parallel_toy_capacities :
    (FeedbackBC.toy.parallel 2).FlatDyadic ∧
      FeedbackBCZeroErrorSumCapacity (FeedbackBC.toy.parallel 2) = 4 ∧
      FeedbackBCMaxErrorSumCapacity (FeedbackBC.toy.parallel 2) = 4 ∧
      FeedbackBCSumCapacity (FeedbackBC.toy.parallel 2) = 4 := by
  have hd : FeedbackBC.toy.FlatDyadic := by
    refine ⟨0, fun x y z => ?_⟩
    simp only [FeedbackBC.toy, pow_zero, div_one]
    split_ifs <;> simp
  refine ⟨hd.parallel 2, ?_⟩
  have ht : 0 < 2 := by decide
  rw [feedbackBCZeroErrorSumCapacity_parallel _ ht, feedbackBCMaxErrorSumCapacity_parallel _ ht,
    feedbackBCSumCapacity_parallel _ ht, FeedbackBC.toy_capacities.1, FeedbackBC.toy_maxError_capacity,
    FeedbackBC.toy_capacities.2]
  norm_num

#print axioms FeedbackDMBC.computable_parallel
#print axioms FeedbackDMBC.FlatDyadic.parallel
#print axioms FeedbackBCCode.blockProb_parallel
#print axioms FeedbackBCCode.success_parallel
#print axioms FeedbackBCCode.joint_success_parallel
#print axioms FeedbackBCCode.max_success_parallel
#print axioms FeedbackBCCode.serialize_ignores_current_group
#print axioms FeedbackBCCode.blockProb_serialize
#print axioms FeedbackBCCode.jointError_serialize
#print axioms FeedbackBCCode.avgJointError_serialize
#print axioms FeedbackBCCode.maxJointError_serialize
#print axioms feedbackBCSumCapacity_parallel
#print axioms feedbackBCMaxErrorSumCapacity_parallel
#print axioms feedbackBCZeroErrorSumCapacity_parallel
#print axioms feedbackBC_parallel_toy
#print axioms feedbackBC_parallel_toy_capacities

namespace FeedbackBC

open Finset Relay.Budget
open scoped Classical BigOperators

section Uniform

variable {Ω A B C D : Type} [Fintype Ω]

def bits (A : Type) [Fintype A] : ℝ := Real.log (Fintype.card A) / Real.log 2

theorem bits_prod (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    bits (A × B) = bits A + bits B := by
  unfold bits
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

theorem bits_congr [Fintype A] [Fintype B] (e : A ≃ B) : bits A = bits B := by
  rw [bits, Fintype.card_congr e]; rfl

theorem H_injective [Nonempty Ω] (x : Ω → A) (hx : Function.Injective x) :
    H x = bits Ω := by
  rw [← show H (@id Ω) = bits Ω from H_id]
  exact H_congr _ _ fun _ _ => hx.eq_iff

theorem H_fst_bits [Nonempty Ω] [Fintype A] [Nonempty A] :
    H (@Prod.fst Ω A) = bits Ω :=
  (H_fst (T := A) (@id Ω)).trans H_id

theorem condH_refine [Fintype A] [Nonempty Ω] (x : Ω → A) (z : Ω → B) (y : Ω → C)
    (hf : ∀ u v, z u = z v → y u = y v) : condH x z ≤ condH x y := by
  have h := condH_comp_le x z (y ∘ Function.invFun z)
  have he : (fun u => (y ∘ Function.invFun z) (z u)) = y :=
    funext fun u => hf _ _ (Function.invFun_eq ⟨u,rfl⟩)
  rwa [he] at h

theorem condH_disclose (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    condH x z ≤ condH x (fun u => (y u,z u)) + condH y z := by
  rw [← condH_chain]
  exact condH_of_factor _ _ _ fun _ _ h _ => (Prod.mk.inj h).1

theorem H_disclose (x : Ω → A) (y : Ω → B) : H x ≤ condH x y + H y := by
  rw [condH, sub_add_cancel]
  exact H_le_of_factors _ _ fun _ _ h => (Prod.mk.inj h).1

theorem condH_swap (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    condH x (fun u => (y u,z u)) + condH y z =
    condH y (fun u => (x u,z u)) + condH x z := by
  rw [← condH_chain, ← condH_chain]
  unfold condH
  exact congrArg (· - H z) (H_congr _ _ fun _ _ => by simp [and_comm])

abbrev Slice (c : Ω → B) (u : Ω) := ↥(fiber c (c u))

instance slice_ne (c : Ω → B) (u : Ω) : Nonempty (Slice c u) :=
  ⟨⟨u,mem_fiber.mpr rfl⟩⟩

omit [Fintype Ω] in
theorem expect_subtype (s : Finset Ω) (f : Ω → ℝ) :
    (𝔼 i : ↥s, f i.val) = 𝔼 i ∈ s, f i := by
  rw [Fintype.expect_eq_sum_div_card, expect_eq_sum_div_card s,
    Fintype.card_coe, ← attach_eq_univ, sum_attach]

theorem condH_slices [Fintype A] (x : Ω → A) (c : Ω → B) :
    condH x c = 𝔼 u, H (fun v : Slice c u => x v.val) := by
  rw [condH_law]
  refine expect_congr rfl fun u _ => ?_
  rw [H_law]
  congr 1
  refine sum_congr rfl fun a _ => congrArg Real.negMulLog ?_
  rw [law, ← expect_subtype, Fintype.expect_eq_sum_div_card, sum_div]
  exact sum_congr rfl fun j _ => by
    split <;> simp only [one_div, zero_div]

theorem condH_support [Fintype A] (x : Ω → A) (c : Ω → B) (k : Ω → ℝ)
    (h : ∀ u, H (fun v : Slice c u => x v.val) ≤ k u) : condH x c ≤ 𝔼 u, k u := by
  rw [condH_slices]
  exact expect_le_expect fun u _ => h u

def surprisal (x : Ω → A) (c : Ω → B) (u : Ω) :=
  -Real.log (law x c (c u) (x u)) / Real.log 2

/-- The original coding probabilities remain a valid upper bound even
when the two histories were selected with a biased law. -/
theorem condH_rescore {Θ : Type} [Fintype Θ] [Nonempty Θ] [Fintype A]
    (x : Ω → A) (c : Ω → B) (p : Θ → Ω) (z : Θ → D)
    (h : ∀ u v, z u = z v → c (p u) = c (p v)) :
    condH (fun u => x (p u)) z ≤ 𝔼 u, surprisal x c (p u) :=
  (condH_refine _ _ (fun u => c (p u)) h).trans <|
    condH_le_score _ _ (law x c) (fun _ _ => law_nonneg ..)
      (fun u => law_sum x c (p u)) (fun u => law_pos x c (p u))

theorem Fano {M : ℕ} [NeZero M] (x : Ω → Fin M) (y : Ω → B) (d : B → Fin M)
    [Nonempty Ω] {p : ℝ} (hp : (𝔼 u, if d (y u) = x u then (0 : ℝ) else 1) ≤ p) :
    condH x y ≤ 1 + p * Real.logb 2 M := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let q := fun b a => (if d b = a then (1 : ℝ) / 2 else 0) + 1 / (2 * M)
  have hq (b a) : 0 < q b a := by unfold q; split <;> positivity
  have hsum (b) : ∑ a, q b a = 1 := by
    simp only [q, sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  refine (condH_le_score _ _ q (fun _ _ => (hq ..).le) (fun _ => hsum _) (fun _ => hq ..)).trans ?_
  have hl : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by exact_mod_cast NeZero.pos M)
  refine le_trans ?_ (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hp hl))
  rw [expect_mul, ← Fintype.expect_const (ι := Ω) (1 : ℝ), ← expect_add_distrib]
  refine expect_le_expect fun u _ => ?_
  by_cases he : d (y u) = x u
  · simp only [he, ↓reduceIte, zero_mul, add_zero]
    rw [div_le_iff₀ logTwo_pos, one_mul, neg_le, ← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by simp [q, he, one_div])
  · simp only [q, he, ↓reduceIte, zero_add, one_div, Real.log_inv, neg_neg,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm.ne', Real.logb, add_div,
      div_self logTwo_pos.ne', Fintype.expect_const, one_mul, le_refl]

end Uniform

section Selection

variable {B M E L : Type} [Fintype B] [Fintype M]

private lemma expect_eval (S : B → Type) [∀ b, Fintype (S b)] [∀ b, Nonempty (S b)]
    (b : B) (f : S b → ℝ) :
    (𝔼 t : (j : B) → S j, f (t b)) = 𝔼 i, f i := by
  calc
    _ = 𝔼 p : S b × ((j : {j // j ≠ b}) → S j), f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt b S) _ _ fun _ => rfl
    _ = _ := by rw [← univ_product_univ, expect_product]; simp

private lemma H_eval (S : B → Type) [∀ b, Fintype (S b)] [∀ b, Nonempty (S b)]
    (b : B) (f : S b → E) (hf : Function.Injective f) :
    H (fun t : (j : B) → S j => f (t b)) = bits (S b) := by
  rw [← H_injective f hf, ← H_fst (T := (j : {j // j ≠ b}) → S j) f,
    ← H_equiv (Equiv.piSplitAt b S)]
  rfl

def localCharge (key : M → E) (score : M → ℝ) (i : M) :=
  bits M - bits (Slice key i) + 𝔼 j : Slice key i, score j.val

theorem mean_localCharge (key : M → E) (score : M → ℝ) :
    (𝔼 i, localCharge key score i) = H key + 𝔼 i, score i := by
  unfold localCharge
  rw [expect_add_distrib]
  congr 1
  · unfold bits H
    simp only [Fintype.card_coe, sub_div]
  · simp only [expect_subtype, expect_condition]

variable [Nonempty B] [Nonempty M]

omit [Nonempty M] in
/-- Select one pair of controls per base point. A random function with values
in the product of the two fibers realizes independent conditional draws,
without requiring the two messages to be independent of the base. -/
private theorem selected_pair (key : B → M → E × L) (score : B → M → ℝ)
    (gain : L → L → ℝ) (overhead : ℝ)
    (h : ∀ {Θ : Type} [Fintype Θ] [Nonempty Θ] (b : Θ → B) (i j : Θ → M),
      (∀ u, (key (b u) (i u)).1 = (key (b u) (j u)).1) →
      H (fun u => (b u, i u, j u)) + (𝔼 u, gain (key (b u) (i u)).2 (key (b u) (j u)).2) ≤
        bits B + 2 * bits M + overhead + 𝔼 u, (score (b u) (i u) + score (b u) (j u)))
    (i j : B → M) (he : ∀ b, (key b (i b)).1 = (key b (j b)).1) :
    (𝔼 b, (gain (key b (i b)).2 (key b (j b)).2 -
      localCharge (key b) (score b) (i b) - localCharge (key b) (score b) (j b))) ≤ overhead := by
  let S := fun b => Slice (key b) (i b) × Slice (key b) (j b)
  let T := (b : B) → S b
  let a := fun (b : B) (t : T) => ((t b).1.val, (t b).2.val)
  have ha (b : B) (t : T) : key b (a b t).1 = key b (i b) := mem_fiber.mp (t b).1.prop
  have hb (b : B) (t : T) : key b (a b t).2 = key b (j b) := mem_fiber.mp (t b).2.prop
  have hall := h (Θ := B × T) Prod.fst (fun p => (a p.1 p.2).1) (fun p => (a p.1 p.2).2)
    (fun p => by rw [ha, hb, he])
  have hH : H (fun p : B × T => (p.1, a p.1 p.2)) =
      (𝔼 b, (bits (Slice (key b) (i b)) + bits (Slice (key b) (j b)))) + bits B := by
    rw [H_comm, ← sub_add_cancel (H _) (H (@Prod.fst B T))]
    change condH (fun p : B × T => a p.1 p.2) Prod.fst + H (@Prod.fst B T) = _
    rw [condH_message a, H_fst_bits]
    congr 1
    refine expect_congr rfl fun b _ => ?_
    rw [← bits_prod]
    exact H_eval S b (fun p => (p.1.val, p.2.val))
      (fun p q h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
  have hscore (b : B) :
      (𝔼 t : T, (score b (a b t).1 + score b (a b t).2)) =
      (𝔼 u : Slice (key b) (i b), score b u.val) +
      (𝔼 u : Slice (key b) (j b), score b u.val) := by
    rw [expect_eval S b (fun p => score b p.1.val + score b p.2.val)]
    unfold S
    rw [← univ_product_univ, expect_product]
    simp only [expect_add_distrib, Fintype.expect_const]
  change H (fun p : B × T => (p.1, a p.1 p.2)) + _ ≤ _ at hall
  rw [hH] at hall
  simp only [ha, hb, ← univ_product_univ, expect_product, Fintype.expect_const, hscore] at hall
  simp only [localCharge, expect_sub_distrib, expect_add_distrib, Fintype.expect_const]
  simp only [expect_add_distrib] at hall
  linarith only [hall]

/-- Uniform control over *all* couplings sharing the same table. Maximize the
excess separately at every base point, before revealing either hidden message. -/
theorem simultaneous_charge (key : B → M → E × L) (score : B → M → ℝ)
    (gain : L → L → ℝ) (hdiag : ∀ l, gain l l = 0) (overhead : ℝ)
    (h : ∀ {Θ : Type} [Fintype Θ] [Nonempty Θ] (b : Θ → B) (i j : Θ → M),
      (∀ u, (key (b u) (i u)).1 = (key (b u) (j u)).1) →
      H (fun u => (b u, i u, j u)) + (𝔼 u, gain (key (b u) (i u)).2 (key (b u) (j u)).2) ≤
        bits B + 2 * bits M + overhead + 𝔼 u, (score (b u) (i u) + score (b u) (j u))) :
    ∃ d : B × M → ℝ, (∀ p, 0 ≤ d p) ∧
      (𝔼 p, d p) ≤ condH (fun p => key p.1 p.2) Prod.fst +
        (𝔼 p : B × M, score p.1 p.2) + overhead / 2 ∧
      ∀ b i j, (key b i).1 = (key b j).1 →
        gain (key b i).2 (key b j).2 ≤ d (b,i) + d (b,j) := by
  let cost b := localCharge (key b) (score b)
  let excess (b : B) (p : M × M) := gain (key b p.1).2 (key b p.2).2 - cost b p.1 - cost b p.2
  have chooseMax (b : B) : ∃ p : M × M, (key b p.1).1 = (key b p.2).1 ∧
      ∀ i j, (key b i).1 = (key b j).1 → excess b (i,j) ≤ excess b p := by
    let s := univ.filter fun p : M × M => (key b p.1).1 = (key b p.2).1
    obtain ⟨i⟩ := ‹Nonempty M›
    obtain ⟨p,hp,hmax⟩ := exists_max_image s (excess b) ⟨(i,i),by simp [s]⟩
    exact ⟨p,(mem_filter.mp hp).2,fun i j e => hmax _ (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  choose p he hmax using chooseMax
  let d := fun q : B × M => cost q.1 q.2 + excess q.1 (p q.1) / 2
  have hd (b i j) (hij : (key b i).1 = (key b j).1) :
      gain (key b i).2 (key b j).2 ≤ d (b,i) + d (b,j) := by
    have hm := hmax b i j hij
    dsimp only [d, excess] at hm ⊢
    linarith only [hm]
  refine ⟨d, fun ⟨b,i⟩ => ?_, ?_, hd⟩
  · have hm := hd b i i rfl
    rw [hdiag] at hm
    linarith
  · have hh : (𝔼 b, excess b (p b)) ≤ overhead :=
      selected_pair key score gain overhead h (fun b => (p b).1) (fun b => (p b).2) he
    rw [condH_message key]
    simp only [d, cost, ← univ_product_univ, expect_product, expect_add_distrib,
      Fintype.expect_const, mean_localCharge, ← expect_div]
    linarith only [hh]

end Selection

#print axioms Fano
#print axioms simultaneous_charge

section TwoHistories

variable {Ω I C X M L D V : Type} [Fintype Ω] [Fintype I]

omit [Fintype I] in
theorem condH_mem [Fintype X] (x : Ω → X) (c : Ω → C)
    (tape : Ω → I → Bool) (s : Ω → Finset I)
    (h : ∀ u v w, c v = c u → c w = c u → (∀ r ∈ s u, tape v r = tape w r) → x v = x w) :
    condH x c ≤ 𝔼 u, ((s u).card : ℝ) := by
  refine condH_support _ _ _ fun u => ?_
  let f := fun v : Slice c u => fun r : ↥(s u) => tape v.val r.val
  refine (H_le_of_factors _ f ?_).trans (H_le_bits _ (by simp))
  exact fun v w e => h u v.val w.val (mem_fiber.mp v.prop) (mem_fiber.mp w.prop)
    fun r hr => congrFun e ⟨r,hr⟩

variable [DecidableEq I]

def readGain (pos neg : L → Finset I) (a b : L) : ℝ :=
  ((pos a ∪ pos b).card : ℝ) - (neg a ∪ neg b).card

variable [Fintype C] [Nonempty C] [Fintype X] [Nonempty X]
  [Fintype M] [Nonempty M] [Fintype L] [Nonempty L] [Fintype D] [Fintype V]

/-- Here `C` records the first message and the switches, `X` is the complete
fresh tape, and `M` is the second message together with its fresh queries.
The controls are arbitrary functions of the whole experiment. Only recovery
of the unread complement, not independence of the controls, is needed. -/
theorem two_history_charge
    (tape : X → I → Bool) (hsize : bits X = Fintype.card I)
    (e : (C × X) × M → X) (l : (C × X) × M → L)
    (d : (C × X) × M → D) (v : (C × X) × M → V)
    (pos neg : L → Finset I) (hdiag : ∀ a, (pos a).card = (neg a).card)
    (hd : ∀ p q, l p = l q → (∀ r ∈ neg (l p), tape (e p) r = tape (e q) r) → d p = d q)
    (recover : ∀ c x y i j,
      l ((c,x),i) = l ((c,y),i) → l ((c,x),j) = l ((c,y),j) →
      v ((c,x),i) = v ((c,y),i) → v ((c,x),j) = v ((c,y),j) →
      (∀ r ∉ pos (l ((c,x),i)) ∪ pos (l ((c,x),j)), tape x r = tape y r) → x = y) :
    ∃ charge : (C × X) × M → ℝ, (∀ p, 0 ≤ charge p) ∧
      (𝔼 p, charge p) ≤ condH (fun p => (e p,l p)) Prod.fst +
        condH v (fun p => (d p,p.1.1,p.2)) + bits L ∧
      ∀ b i j, e (b,i) = e (b,j) →
        readGain pos neg (l (b,i)) (l (b,j)) ≤ charge (b,i) + charge (b,j) := by
  let key := fun b i => (e (b,i),l (b,i))
  let side := fun p : (C × X) × M => (d p,p.1.1,p.2)
  let score := fun b i => surprisal v side (b,i)
  have hg (a : L) : readGain pos neg a a = 0 := by simp [readGain, hdiag]
  rw [condH_eq v, ← show 2 * bits L / 2 = bits L by ring]
  apply simultaneous_charge key score (readGain pos neg) hg (2 * bits L)
  intro Θ inst hne b i j he
  let f := fun u => (b u, i u)
  let g := fun u => (b u, j u)
  let z := fun u => ((b u).1, i u, j u, l (f u), l (g u))
  let D₂ := fun u => (d (f u), d (g u))
  let V₂ := fun u => (v (f u), v (g u))
  let r := fun u => (D₂ u, z u)
  let out := fun u => (V₂ u, r u)
  let A := fun u => (b u, i u, j u)
  let P := fun u => pos (l (f u)) ∪ pos (l (g u))
  let N := fun u => neg (l (f u)) ∪ neg (l (g u))
  have hneg : condH D₂ z ≤ 𝔼 u, ((N u).card : ℝ) := by
    refine condH_mem _ _ (fun u => tape (e (f u))) _ ?_
    intro u a a' ha ha' hx
    have h := ha.trans ha'.symm
    simp only [z, Prod.mk.injEq] at ha h
    refine Prod.ext (hd _ _ h.2.2.2.1 fun k hk => hx k (mem_union_left _ ?_))
      (hd _ _ h.2.2.2.2 fun k hk => ?_)
    · rwa [← ha.2.2.2.1]
    · have hef (w) : e (f w) = e (g w) := he w
      rw [← hef, ← hef]
      exact hx k (mem_union_right _ (by rwa [← ha.2.2.2.2]))
  have hp : condH A out ≤ Fintype.card I - (𝔼 u, ((P u).card : ℝ)) := by
    refine (condH_mem A out (fun u => tape (b u).2) (fun u => (P u)ᶜ) ?_).trans_eq ?_
    · intro u a a' ha ha' hx
      have hh := ha.trans ha'.symm
      have hP : P a = P u := congrArg (fun t => pos t.2.2.2.2.2.1 ∪ pos t.2.2.2.2.2.2) ha
      simp only [out, r, z, V₂, f, g, Prod.mk.injEq] at hh
      obtain ⟨⟨hv,hv'⟩,_,hc,hi,hj,hl,hl'⟩ := hh
      have hrec : (b a).2 = (b a').2 := by
        rw [show b a' = ((b a).1, (b a').2) from Prod.ext hc.symm rfl] at hl hl' hv hv'
        rw [← hi] at hl hv
        rw [← hj] at hl' hv'
        exact recover (b a).1 (b a).2 (b a').2 (i a) (j a) hl hl' hv hv'
          (fun k hk => hx k (mem_compl.mpr (hP ▸ (show k ∉ P a from hk))))
      exact Prod.ext (Prod.ext hc hrec) (Prod.ext hi hj)
    · simp only [card_compl, Nat.cast_sub (card_le_univ _), expect_sub_distrib,
        Fintype.expect_const]
  have hv : condH V₂ r ≤ 𝔼 u, (score (b u) (i u) + score (b u) (j u)) := by
    rw [expect_add_distrib, show V₂ = fun u => (v (f u), v (g u)) from rfl, condH_chain]
    refine add_le_add (condH_rescore v side f _ ?_) (condH_rescore v side g _ ?_)
    · intro a a' h
      simp only [r, D₂, z, Prod.mk.injEq] at h
      exact Prod.ext h.2.1.1 (Prod.ext h.2.2.1 h.2.2.2.1)
    · intro a a' h
      simp only [r, D₂, z, Prod.mk.injEq] at h
      exact Prod.ext h.1.2 (Prod.ext h.2.1 h.2.2.2.1)
  have hz : H z ≤ bits C + 2 * bits M + 2 * bits L := by
    refine (H_le_log_card z).trans_eq ?_
    change bits (C × M × M × L × L) = _
    simp only [bits_prod]
    ring
  have htotal : H A ≤ condH A out + condH V₂ r + condH D₂ z + H z := by
    have ha := H_disclose A out
    change H A ≤ condH A out + H (fun u => (V₂ u,r u)) at ha
    unfold condH at ha ⊢
    dsimp only [out,r] at ha ⊢
    linarith only [ha]
  change H A + (𝔼 u, (((P u).card : ℝ) - (N u).card)) ≤
    bits (C × X) + 2 * bits M + 2 * bits L + 𝔼 u, (score (b u) (i u) + score (b u) (j u))
  rw [bits_prod, hsize, expect_sub_distrib]
  linarith only [htotal, hp, hneg, hv, hz]

end TwoHistories

#print axioms two_history_charge

namespace Adaptive

section Accounting

variable {A K C X B Q M V L Ω I : Type}
  [Fintype A] [Nonempty A] [Fintype K] [Nonempty K] [Fintype C] [Nonempty C]
  [Fintype X] [Nonempty X] [Fintype B] [Nonempty B] [Fintype Q] [Nonempty Q]
  [Fintype M] [Nonempty M] [Fintype V] [Nonempty V] [Fintype L] [Nonempty L]
  [Fintype Ω] [Nonempty Ω] [Fintype I]

abbrev Trial (C X M : Type) := (C × X) × M

omit [Nonempty X] [Nonempty C] in
private lemma full_bits (x : Ω → X) (c : Ω → C) (hs : bits Ω = bits X + bits C)
    (hi : Function.Injective fun i => (x i, c i)) : bits X ≤ condH x c := by
  rw [condH, H_injective _ hi, hs]
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl (H_le_log_card c))

private lemma tape_bits :
    bits X ≤ condH (fun p : Trial C X M => p.1.2) (fun p => (p.1.1,p.2)) := by
  apply full_bits
  · simp only [Trial, bits_prod]; ring
  · rintro ⟨⟨c,x⟩,m⟩ ⟨⟨c',x'⟩,m'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.2.1,h.1⟩,h.2.2⟩

omit [Fintype C] [Nonempty C] [Fintype V] [Nonempty V] in
/-- Decode the fresh tape one time at a time, given the masked positive
readout and only the bits not read at that time. The positions themselves
need not be fixed before the block. -/
theorem fresh_bound {n : ℕ} (x : Ω → Fin n → I → Bool) (v : Ω → V) (c : Ω → C)
    (s : Ω → Fin n → Finset I) {h : ℝ} (hs : ∀ a i, ((s a i).card : ℝ) = h)
    (hx : n * (Fintype.card I : ℝ) ≤ condH x c)
    (he : ∀ i a b, c a = c b → (∀ j < i, x a j = x b j) → v a = v b →
      ∀ k ∈ s a i, x a i k = x b i k) :
    n * h ≤ condH v c := by
  let r := fun a => (v a,c a)
  have aux (k : ℕ) (hk : k ≤ n) :
      condH (past x k) r ≤ k * ((Fintype.card I : ℝ) - h) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, condH]
      exact sub_nonpos.mpr (H_le_of_factors _ _ fun a b e => Prod.ext
        (past_eq.mpr fun i hi => (Nat.not_lt_zero _ hi).elim) e)
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have step : condH (fun a => x a i) (fun a => (past x k a,r a)) ≤
          (Fintype.card I : ℝ) - h := by
        refine (condH_mem _ _ (fun a => x a i) (fun a => (s a i)ᶜ) ?_).trans_eq ?_
        · intro a b d hb hd heq
          have reads (u) (hu : (past x k u,r u) = (past x k a,r a)) :=
            he i a u (Prod.mk.inj (Prod.mk.inj hu.symm).2).2 (past_eq.mp (Prod.mk.inj hu.symm).1)
              (Prod.mk.inj (Prod.mk.inj hu.symm).2).1
          funext t
          by_cases ht : t ∈ s a i
          · exact (reads b hb t ht).symm.trans (reads d hd t ht)
          exact heq t (mem_compl.mpr ht)
        · simp only [card_compl, Nat.cast_sub (card_le_univ _), hs, Fintype.expect_const]
      rw [past_step x i, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact add_le_add step (ih (by omega))
  have hfull := (condH_of_factor x (past x n) r fun _ _ e _ =>
    funext fun i => past_eq.mp e i i.isLt).trans (aux n le_rfl)
  have hv : condH x c ≤ condH x r + condH v c := condH_disclose x v c
  linarith only [hx, hfull, hv]

def firstScore (y : Trial (A × K) X M → X) : ℝ :=
  bits A - condH (fun p => p.1.1.1) (fun p => (y p,p.1.1.2,p.1.2))

def secondScore (d v : Trial C X (B × Q) → V) : ℝ :=
  bits B - condH (fun p => p.2.1) (fun p => ((v p,d p),p.1.1,p.2.2))

private lemma first_bound (y : Trial (A × K) X M → X) :
    firstScore y + condH y Prod.fst ≤ bits X := by
  have he : H (fun p => (p.1.1.1,y p,p.1.1.2,p.1.2)) =
      H (fun p => (y p,p.1)) := H_congr _ _ fun u v => by
    simp only [Prod.ext_iff, and_assoc, and_comm]
  have hu : H (fun p => (y p,p.1.1.2,p.1.2)) ≤ bits (X × K × X) := H_le_log_card _
  rw [firstScore, condH, he, condH, H_fst_bits]
  simp only [bits_prod] at hu ⊢
  linarith only [hu]

omit [Fintype V] [Nonempty V] in
private lemma second_bound (d v : Trial C X (B × Q) → V) :
    secondScore d v + condH (fun p => (v p,d p)) (fun p => (p.1.1,p.2)) ≤
      condH (fun p => (v p,d p)) (fun p => (p.1.1,p.2.2)) := by
  let cm := fun p : Trial C X (B × Q) => (p.1.1,p.2)
  let cq := fun p : Trial C X (B × Q) => (p.1.1,p.2.2)
  have hm : bits (C × B × Q) ≤ H cm := by
    let x := fun p : Trial C X (B × Q) => p.1.2
    have hi : Function.Injective (fun p => (x p, cm p)) := by
      rintro ⟨⟨c,z⟩,m⟩ ⟨⟨c',z'⟩,m'⟩ h
      simp only [x, cm, Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.2.1,h.1⟩,h.2.2⟩
    have h := H_pair_le x cm
    rw [H_injective _ hi] at h
    have hx : H x ≤ bits X := H_le_log_card _
    simp only [Trial, bits_prod] at h ⊢
    linarith only [h, hx]
  have he : H (fun p => (p.2.1,(v p,d p),cq p)) =
      H (fun p => ((v p,d p),cm p)) := H_congr _ _ fun u w => by
    simp only [cm, cq, Prod.ext_iff, and_assoc, and_left_comm, and_comm]
  have hq : H cq ≤ bits (C × Q) := H_le_log_card _
  change bits B - condH _ (fun p => ((v p,d p),cq p)) + condH _ cm ≤ condH _ cq
  rw [condH, he, condH, condH]
  simp only [bits_prod] at hm hq
  linarith only [hm, hq]

omit [Nonempty V] in
/-- The message and the fresh tape are independent given the common
side information. Dependence introduced by conditioning on the readout
is retained, not discarded. -/
private lemma message_leak (d : Trial C X (B × Q) → V) :
    condH d (fun p => (p.1.1,p.2.2)) ≤
      condH d (fun p => (p.1.1,p.2)) + condH d Prod.fst := by
  let c := fun p : Trial C X (B × Q) => p.1.1
  let cm := fun p : Trial C X (B × Q) => (c p,p.2)
  let x := fun p : Trial C X (B × Q) => p.1.2
  have h₁ : condH d (fun p => (p.1.1,p.2.2)) ≤ condH d c :=
    condH_comp_le d (fun p => (c p,p.2.2)) Prod.fst
  have h₂ : condH d (fun p => (x p,c p)) ≤ condH d Prod.fst :=
    condH_comp_le d (fun p => (x p,c p)) Prod.swap
  have h₃ : condH x c ≤ bits X := (condH_le_H _ _).trans (H_le_log_card _)
  have h₄ : condH x (fun p => (d p,cm p)) ≤ condH x (fun p => (d p,c p)) :=
    condH_comp_le x (fun p => (d p,cm p)) (fun z => (z.1,z.2.1))
  have h₅ : bits X ≤ condH x (fun p => (d p,cm p)) + condH d cm :=
    (tape_bits (C := C) (X := X) (M := B × Q)).trans (condH_disclose x d cm)
  have h := add_le_add h₂ (h₃.trans (h₅.trans (add_le_add h₄ le_rfl)))
  rw [condH_swap d x c, add_left_comm, add_comm (condH d Prod.fst)] at h
  exact h₁.trans (le_of_add_le_add_left h)

omit [Nonempty L] [Nonempty V] in
theorem near_capacity (y e : Trial (A × K) X (B × Q) → X)
    (d v : Trial (A × K) X (B × Q) → V) (l : Trial (A × K) X (B × Q) → L)
    (hlock : condH e Prod.fst ≤ 2 * condH y Prod.fst)
    (hfresh : bits V ≤ condH v (fun p => (p.1.1,p.2)))
    (hd : ∀ p q, e p = e q → l p = l q → d p = d q)
    {loss : ℝ} (hi : bits X + bits V - loss ≤ firstScore y + secondScore d v) :
    condH e Prod.fst ≤ 2 * loss ∧
    condH (fun p => (e p,l p)) Prod.fst +
      condH v (fun p => (d p,p.1.1,p.2)) + bits L ≤ 5 * loss + 3 * bits L := by
  let cm := fun p : Trial (A × K) X (B × Q) => (p.1.1,p.2)
  let cq := fun p : Trial (A × K) X (B × Q) => (p.1.1,p.2.2)
  have bound (f : Trial (A × K) X (B × Q) → V) {T : Type} (g : Trial (A × K) X (B × Q) → T) :
      condH f g ≤ bits V := (condH_le_H _ _).trans (H_le_log_card _)
  have hs : secondScore d v + condH v (fun p => (d p,cm p)) + condH d cm ≤
      bits V + condH d cq := by
    rw [add_assoc, ← condH_chain]
    refine (second_bound d v).trans ?_
    rw [condH_chain]
    exact add_le_add (bound _ _) le_rfl
  have hs' : secondScore d v ≤ bits V := by
    have h₁ := condH_swap v d cm
    change bits V ≤ condH v cm at hfresh
    linarith only [hs,h₁,hfresh,condH_nonneg d (fun p => (v p,cm p)),bound d cq]
  have h₁ := first_bound y
  have h₂ : condH e Prod.fst ≤ 2 * loss := by linarith only [hi,hlock,h₁,hs']
  have h₃ : condH (fun p => (e p,l p)) Prod.fst ≤ 2 * loss + bits L := by
    rw [condH_chain]
    exact add_le_add ((condH_comp_le _ _ Prod.snd).trans h₂)
      ((condH_le_H _ _).trans (H_le_log_card _))
  have h₄ : condH d Prod.fst ≤ condH (fun p => (e p,l p)) Prod.fst :=
    condH_of_factor _ _ _ fun a b h _ => hd a b (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have h₅ : condH d cq ≤ condH d cm + condH d Prod.fst := message_leak d
  refine ⟨h₂, ?_⟩
  change _ + condH v (fun p => (d p,cm p)) + _ ≤ _
  linarith only [hi,h₁,condH_nonneg y Prod.fst,hs,h₃,h₄,h₅]

/-- Choose a common-table fiber with small average charge and large
*joint* challenge/selector entropy. Both marginals inherit this deficit. -/
theorem good_fiber (e : Trial C X (B × Q) → X) (cost : Trial C X (B × Q) → ℝ)
    (hc : ∀ p, 0 ≤ cost p) {n k : ℝ} (hk : 0 < k)
    (he : condH e Prod.fst ≤ n / 2) (hcost : (𝔼 p, cost p) ≤ k * n / 2) :
    ∃ p, let S := Slice (fun p => (e p,p.1)) p
         bits Q - n ≤ H (fun u : S => u.val.2.2) ∧ (𝔼 u : S, cost u.val) ≤ k * n := by
  let W := fun p => (e p,p.1)
  let q := fun p : Trial C X (B × Q) => p.2.2
  have hq : bits Q ≤ condH q Prod.fst := by
    refine le_trans (full_bits q (fun p => (p.2.1,p.1)) ?_ ?_) (condH_comp_le _ _ Prod.snd)
    · simp only [Trial, bits_prod]; ring
    · rintro ⟨a,b,z⟩ ⟨a',b',z'⟩ h
      simp only [q,Prod.mk.injEq] at h ⊢
      exact ⟨h.2.2,h.2.1,h.1⟩
  let Δ := fun p => bits Q - H (fun u : Slice W p => q u.val)
  let f := fun p => 𝔼 u : Slice W p, cost u.val
  have hd : (𝔼 p, Δ p) ≤ n / 2 := by
    have hd' : condH q Prod.fst ≤ condH q W + condH e Prod.fst := condH_disclose _ _ _
    unfold Δ
    rw [expect_sub_distrib, Fintype.expect_const, ← condH_slices]
    linarith only [hd',he,hq]
  have hf : (𝔼 p, f p) = 𝔼 p, cost p := by simp only [f, expect_subtype, expect_condition]
  obtain ⟨p,_,hmin⟩ := exists_min_image univ (fun i => f i + k * Δ i) univ_nonempty
  have h := le_expect univ_nonempty hmin
  rw [expect_add_distrib, hf, ← mul_expect] at h
  have hp : f p + k * Δ p ≤ k * n := by
    linarith only [h,hcost,mul_le_mul_of_nonneg_left hd hk.le]
  have h0 : 0 ≤ f p := expect_nonneg fun _ _ => hc _
  have h1 : 0 ≤ Δ p := sub_nonneg.mpr (H_le_log_card _)
  have h2 : Δ p ≤ n := le_of_mul_le_mul_left ((le_add_of_nonneg_left h0).trans hp) hk
  exact ⟨p, sub_le_comm.mp h2, (le_add_of_nonneg_right (mul_nonneg hk.le h1)).trans hp⟩

end Accounting

#print axioms fresh_bound
#print axioms near_capacity
#print axioms good_fiber

section Probes

variable {N m w J : ℕ}

private lemma address_mem (l : Fin N → ℕ) (s : Word N) (i : Fin N × Pos m w J) :
    i ∈ positions m w J l s ↔ position (l i.1) (s i.1) (slot i.2) = i.2 := by
  constructor
  · intro hi
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hi
    simp [location]
  · intro h
    exact mem_image.mpr ⟨(i.1,slot i.2),mem_univ _,Prod.ext rfl h⟩

private theorem comparisons (hJ : 0 < J) (p q p' q' : Fin N → ℕ)
    (s r s' r' : Word N) (hp : ∀ i, p i ≤ w) (hq : ∀ i, q i ≤ w) {cost : ℝ}
    (h : (unionSize m w J p p' s s' : ℝ) - unionSize m w J q q' r r' ≤ cost) :
    (m : ℝ) * hammingDist s s' ≤
      (m : ℝ) * hammingDist r r' + (w : ℝ) * N + cost / J ∧
    (p = p' → q = q' →
      (∑ i, (d m w (p i) (s i) (s' i) : ℝ)) ≤
        (∑ i, (d m w (q i) (r i) (r' i) : ℝ)) + cost / J) := by
  constructor
  · have hp' := Nat.cast_le (α := ℝ) |>.mpr (union_coarse m w J p p' s s').1
    have hq' := Nat.cast_le (α := ℝ) |>.mpr (union_coarse m w J q q' r r').2
    push_cast at hp' hq'
    rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.mpr hJ)]
    linarith only [hp',hq',h]
  · rintro rfl rfl
    rw [union_fine m J _ hp, union_fine m J _ hq] at h
    push_cast at h
    rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.mpr hJ)]
    linarith only [h]

private lemma bits_word (N : ℕ) : bits (Word N) = 2 * (N : ℝ) := by
  rw [bits, log_card_pow (card_word N)]
  push_cast
  rfl

private lemma bits_fun (A : Type) [Fintype A] (n : ℕ) :
    bits (Fin n → A) = n * bits A := by
  rw [bits, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_div_assoc, bits]

end Probes

open SubgroupTestValue (SubgroupTestData)

variable {T : SubgroupTestData} {n M₁ M₂ : ℕ}

set_option synthInstance.maxSize 4096

abbrev Challenges (T : SubgroupTestData) (n : ℕ) := Fin n → Z T
abbrev Queries (T : SubgroupTestData) (n : ℕ) := Challenges T n × Word (n * u T)
abbrev Labels (T : SubgroupTestData) (n : ℕ) := Fin n → Fin (G T) → Fin (L T)
abbrev Control (T : SubgroupTestData) (n : ℕ) :=
  (Labels T n × Labels T n) × Word (n * u T) × Word (n * u T)

local instance (T : SubgroupTestData) : NeZero (L T) := ⟨(L_pos T).ne'⟩

/-- Charge the two label words before replicating their ports. -/
def compress (z : Challenges T n) (r : Fin n → Reg T) (fresh : Challenges T n)
    (neg : Bool) : Labels T n := fun i a =>
  let p := port T (a,⟨0,P_pos T⟩)
  ⟨portLabel T (z i) (r i) (fresh i) neg p - 1, by
    have := portLabel_bounds T (z i) (r i) (fresh i) neg p
    omega⟩

def expand (l : Labels T n) (j : Fin (n * u T)) : ℕ :=
  let p := finProdFinEquiv.symm j
  (l p.1 ((port T).symm p.2).1).val + 1

theorem expand_compress (z : Challenges T n) (r : Fin n → Reg T) (fresh : Challenges T n)
    (neg : Bool) :
    expand (compress z r fresh neg) = blockLabel T z r fresh neg := by
  funext j
  obtain ⟨⟨i,p⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [expand, compress, blockLabel, Equiv.symm_apply_apply]
  rw [Nat.sub_add_cancel (portLabel_bounds ..).1]
  simp only [portLabel, Equiv.symm_apply_apply]

private lemma expand_bounds (l : Labels T n) (j : Fin (n * u T)) :
    0 < expand l j ∧ 2 * expand l j < w T := by
  unfold expand w
  dsimp only
  have := L_pos T
  omega

def controls (z : Challenges T n) (r : Fin n → Reg T) (fresh : Challenges T n)
    (S R : Word (n * u T)) : Control T n :=
  ((compress z r fresh false,compress z r fresh true),S,R)

def positive (l : Control T n) := positions (m T) (w T) (J T) (expand l.1.1) l.2.1
def negative (l : Control T n) := positions (m T) (w T) (J T) (expand l.1.2) l.2.2

private lemma labels_bits (T : SubgroupTestData) (n : ℕ) :
    bits (Labels T n) ≤ (n : ℝ) * G T * L T := by
  have hl : bits (Fin (L T)) ≤ L T := by
    rw [← show H (@id (Fin (L T))) = bits (Fin (L T)) from H_id]
    exact H_le_bits _ (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le)
  rw [bits_fun, bits_fun, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (G T)))

private lemma controls_bits (T : SubgroupTestData) (n : ℕ) :
    bits (Control T n) ≤ (4 + 2 * (L T : ℝ)) * ((n * u T : ℕ) : ℝ) := by
  have h : (n : ℝ) * G T ≤ ((n * u T : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right _ (P_pos T)))
  rw [bits_prod, bits_prod, bits_prod, bits_word]
  linarith only [labels_bits T n, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (L T))]

private lemma queries_marginals {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (fresh : Ω → Challenges T n) (S : Ω → Word (n * u T))
    (hq : bits (Queries T n) - n ≤ H (fun i => (fresh i, S i))) :
    n * (b T : ℝ) - n ≤ H fresh ∧ 2 * (((n * u T : ℕ) : ℝ)) - n ≤ H S := by
  have hf : bits (Challenges T n) = n * (b T : ℝ) := by
    rw [bits_fun, bits, log_card_pow (n := b T) (by exact Fintype.card_fin _)]
  have h₁ : H fresh ≤ bits (Challenges T n) := H_le_log_card _
  have h₂ : H S ≤ bits (Word (n * u T)) := H_le_log_card _
  rw [bits_prod, hf, bits_word] at hq
  rw [hf] at h₁
  rw [bits_word] at h₂
  constructor <;> linarith only [hq, H_pair_le fresh S, h₁, h₂]

private theorem couple {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (S : Ω → Word (n * u T)) (Λ : Ω → Labels T n × Labels T n)
    (hs : 2 * (((n * u T : ℕ) : ℝ)) - n ≤ H S) :
    ∃ K, ProductKernel Λ K ∧ ZIC.avg K (fun i v => hammingDist (S i) v) ≤
      1 / (zetaDen T : ℝ) * ((n * u T : ℕ) : ℝ) := by
  have hl : H Λ ≤ 2 * ((n : ℝ) * G T * L T) := by
    have h : H Λ ≤ bits (Labels T n × Labels T n) := H_le_log_card _
    rw [bits_prod] at h
    linarith only [h,labels_bits T n]
  refine conditional_coupling S Λ hs hl (by positivity) (le_trans ?_ (zeta_bound T n))
  have hg : (n : ℝ) ≤ n * (G T : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right n (G_pos T)
  linarith only [hg, Nat.cast_nonneg (α := ℝ) n]

/-- On a single common-table fiber all pairs obey the read comparison.
The coarse comparison chooses the bijection; only then does the fine
comparison use a derangement that can depend on the two label words. -/
theorem impossible {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hw : 0 < T.totalWeight) (hn : 0 < n) (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (z : Ω → Challenges T n) (r : Ω → Fin n → Reg T) (fresh : Ω → Challenges T n)
    (S R : Ω → Word (n * u T)) (cost : Ω → ℝ)
    (hq : bits (Queries T n) - n ≤ H (fun i => (fresh i,S i)))
    (hb : (𝔼 i, cost i) ≤ (48 + 16 * (L T : ℝ)) * ((n * u T : ℕ) : ℝ))
    (hc : ∀ i j, readGain positive negative (controls (z i) (r i) (fresh i) (S i) (R i))
      (controls (z j) (r j) (fresh j) (S j) (R j)) ≤ cost i + cost j) : False := by
  let Λ := fun i => (compress (z i) (r i) (fresh i) false,compress (z i) (r i) (fresh i) true)
  let p := fun a : Labels T n × Labels T n => expand a.1
  let q := fun a : Labels T n × Labels T n => expand a.2
  have lew (l : Labels T n) (j) : expand l j ≤ w T := by
    have := (expand_bounds l j).2
    omega
  obtain ⟨hf,hs⟩ := queries_marginals fresh S hq
  obtain ⟨K,hK,hcoup⟩ := couple S Λ hs
  have hpair (i j : Ω) := comparisons (m := m T) (w := w T) (J_pos T)
    (p (Λ i)) (q (Λ i)) (p (Λ j)) (q (Λ j)) (S i) (R i) (S j) (R j)
    (lew (Λ i).1) (lew (Λ i).2) (cost := cost i + cost j) (hc i j)
  have hN := Nat.mul_pos hn (u_pos T)
  obtain ⟨π,hu⟩ := ZIC.alignment hN (m_pos T) S R cost p q
    (fun _ => expand_bounds _) (fun _ => expand_bounds _) hK hcoup (budget_bound T hb)
    (rho_bound T) (sqrt_rho_bound T) (rho_le_tau T) (fun i j => (hpair i j).1)
    (fun i j he => (hpair i j).2 (congrArg p he) (congrArg q he))
  have hl := registry_lower hw hn hno (fun _ => ()) fresh z r
    (by rw [condH_const]; exact hf) (fun _ => π)
  simp only [p,q,Λ,expand_compress] at hu
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (alignment_strict T) (Nat.cast_pos.mpr hN)))
    (hl.trans hu)

#print axioms impossible

abbrev Tables (T : SubgroupTestData) (n : ℕ) := Fin n → X T
abbrev Packets (T : SubgroupTestData) (n : ℕ) := Fin n → U T
abbrev Common (n M₁ : ℕ) := Fin M₁ × (Fin n → Bool)
abbrev Private (T : SubgroupTestData) (n M₂ : ℕ) := Fin M₂ × Queries T n
abbrev Sample (T : SubgroupTestData) (n M₁ M₂ : ℕ) :=
  Trial (Common n M₁) (Tables T n) (Private T n M₂)

def flatTape (x : Tables T n) : Tape (n * u T) (m T) (w T) (J T) := fun j =>
  let p := finProdFinEquiv.symm j.1
  x p.1 (p.2,j.2)

private lemma table_bits (T : SubgroupTestData) (n : ℕ) :
    bits (Tables T n) = n * ((u T * F T : ℕ) : ℝ) := by
  rw [bits_fun, bits_congr (xEquiv T), bits,
    log_card_pow (A := Fin (xSize T)) (n := u T * F T) (Fintype.card_fin (xSize T))]

private lemma packet_bits (T : SubgroupTestData) (n : ℕ) :
    bits (Packets T n) = n * ((u T * h T : ℕ) : ℝ) := by
  rw [bits_fun, bits_congr (uEquiv T), bits,
    log_card_pow (A := Fin (uSize T)) (n := u T * h T) (Fintype.card_fin (uSize T))]

def noise (p : Sample T n M₁ M₂) (i : Fin n) : Noise T :=
  ((p.1.2 i,p.1.1.2 i),p.2.2.1 i,fun j => p.2.2.2 (finProdFinEquiv (i,j)))

def draws (T : SubgroupTestData) (n M₁ M₂ : ℕ) :
    Sample T n M₁ M₂ ≃ Fin M₁ × Fin M₂ × (Fin n → Noise T) where
  toFun p := (p.1.1.1,p.2.1,noise p)
  invFun p := (((p.1,fun i => (p.2.2 i).1.2),fun i => (p.2.2 i).1.1),
    p.2.1,(fun i => (p.2.2 i).2.1),fun j =>
      let a := finProdFinEquiv.symm j
      (p.2.2 a.1).2.2 a.2)
  left_inv p := by
    simp only [noise, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    simp only [noise, Equiv.symm_apply_apply, Prod.mk.eta]

variable (C : FeedbackBCCode (channelOfFA T) n M₁ M₂)

def letter (p : Sample T n M₁ M₂) (i : Fin n) : In T :=
  (inEquiv T).symm ((spec T).encAt C p.1.1.1 p.2.1 (noise p) i)

def claim (p : Sample T n M₁ M₂) (i : Fin n) := (letter C p i).1
def registry (p : Sample T n M₁ M₂) (i : Fin n) := (letter C p i).2.1
def selector (p : Sample T n M₁ M₂) : Word (n * u T) := fun j =>
  let a := finProdFinEquiv.symm j
  (letter C p a.1).2.2.1 a.2
def table (p : Sample T n M₁ M₂) (i : Fin n) := (letter C p i).2.2.2.1
def key (p : Sample T n M₁ M₂) :=
  controls (claim C p) (registry C p) p.2.2.1 p.2.2.2 (selector C p)
def labelAt (p : Sample T n M₁ M₂) (i : Fin n) :=
  portLabel T (claim C p i) (registry C p i) (p.2.2.1 i)

def masked (p : Sample T n M₁ M₂) (i : Fin n) : X T :=
  mask (p.1.1.2 i) (letter C p i).2.2.2.2.1 (table C p i)
def D (p : Sample T n M₁ M₂) (i : Fin n) : U T :=
  read (labelAt C p i true) (letter C p i).2.2.1 (table C p i)
def V (p : Sample T n M₁ M₂) (i : Fin n) : U T :=
  xorPad (letter C p i).2.2.2.2.2 (read (labelAt C p i false) (noise p i).2.2 (p.1.2 i))

theorem first_eq (p : Sample T n M₁ M₂) (i : Fin n) :
    (spec T).first C p.1.1.1 p.2.1 (noise p) i =
      out1Equiv T ((p.1.2 i,p.1.1.2 i),masked C p i) := by
  rw [VisibleSpec.first, VisibleSpec.run_eq]
  rfl

theorem second_eq (p : Sample T n M₁ M₂) (i : Fin n) :
    (spec T).second C p.1.1.1 p.2.1 (noise p) i =
      out2Equiv T ((noise p i).2,D C p i,V C p i) := by
  rw [VisibleSpec.second, VisibleSpec.run_eq]
  rfl

theorem lock :
    condH (table C) Prod.fst ≤ 2 * condH (masked C) Prod.fst := by
  let : NeZero M₂ := ⟨C.M2_pos.ne'⟩
  exact MatrixLock.channel_lock C (fun r : Private T n M₂ => r.1)
    (fun r i => (r.2.1 i, fun j => r.2.2 (finProdFinEquiv (i,j))))

def localReads (p : Sample T n M₁ M₂) (i : Fin n) :=
  positions (m T) (w T) (J T) (labelAt C p i false) (noise p i).2.2

private lemma local_mem (p : Sample T n M₁ M₂) (i : Fin n)
    (k : Fin (u T) × Pos (m T) (w T) (J T)) :
    (finProdFinEquiv (i,k.1),k.2) ∈ positive (key C p) ↔ k ∈ localReads C p i := by
  simp only [positive, key, controls, expand_compress, address_mem, blockLabel, localReads,
    labelAt, noise, Equiv.symm_apply_apply]

private lemma D_flat (p : Sample T n M₁ M₂) (i : Fin n) (j : Fin (u T)) :
    D C p i j =
      read (expand (key C p).1.2) (key C p).2.2 (flatTape (table C p)) (finProdFinEquiv (i,j)) := by
  simp only [D, key, controls, expand_compress, Relay.Budget.read, blockLabel, selector, flatTape,
    Equiv.symm_apply_apply, labelAt]

theorem D_of_reads (p q : Sample T n M₁ M₂) (hl : key C p = key C q)
    (hr : ∀ k ∈ negative (key C p), flatTape (table C p) k = flatTape (table C q) k) :
    D C p = D C q := by
  have he := (read_eq_iff (expand (key C p).1.2) (key C p).2.2
    (flatTape (table C p)) (flatTape (table C q))).mpr hr
  funext i j
  rw [D_flat, D_flat, he, hl]

/-- Equality of the past fresh tables suffices to replay *both* receivers'
histories. In particular the current payload has already been fixed. -/
theorem positive_reads (i : Fin n) (p q : Sample T n M₁ M₂)
    (hc : (p.1.1,p.2) = (q.1.1,q.2)) (hx : ∀ j < i, p.1.2 j = q.1.2 j)
    (hv : V C p = V C q) :
    ∀ k ∈ localReads C p i, p.1.2 i k = q.1.2 i k := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hc
  have he : letter C p i = letter C q i := by
    have hn : ∀ j < i, noise p j = noise q j := by
      intro j hj
      simp only [noise, h₁, h₂, hx j hj]
    unfold letter
    rw [(spec T).encAt_congr C _ _ i hn, h₁, h₂]
  apply (read_eq_iff (labelAt C p i false) (noise p i).2.2 (p.1.2 i) (q.1.2 i)).mp
  have h := congrFun hv i
  simp only [V, labelAt, claim, registry, noise, he, h₂] at h ⊢
  exact (xorPad _).injective h

variable [NeZero M₁] [NeZero M₂]

theorem fresh : bits (Packets T n) ≤ condH (V C) (fun p => (p.1.1,p.2)) := by
  rw [packet_bits]
  refine fresh_bound (fun p : Sample T n M₁ M₂ => p.1.2) (V C) _ (localReads C)
    (fun _ _ => by rw [localReads, card_positions]; rfl) ?_ (positive_reads C)
  rw [Fintype.card_prod, Fintype.card_fin, card_pos_type, ← show F T =
    J T * (4 * m T + 2 * w T) from rfl, ← table_bits]
  exact tape_bits

private lemma replay_both {p : ℕ} {I : Type} [DecidableEq I]
    (x y : Fin n → Fin p × I → Bool) (s t : Fin n → Finset (Fin p × I))
    (S T : Finset (Fin (n * p) × I))
    (hs : ∀ i (k : Fin p × I), (finProdFinEquiv (i,k.1),k.2) ∈ S ↔ k ∈ s i)
    (ht : ∀ i (k : Fin p × I), (finProdFinEquiv (i,k.1),k.2) ∈ T ↔ k ∈ t i)
    (ha : ∀ i, (∀ j < i, x j = y j) → ∀ k ∈ s i, x i k = y i k)
    (hb : ∀ i, (∀ j < i, x j = y j) → ∀ k ∈ t i, x i k = y i k)
    (hr : ∀ k ∉ S ∪ T,
      let a := finProdFinEquiv.symm k.1
      x a.1 (a.2,k.2) = y a.1 (a.2,k.2)) : x = y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    funext k
    by_cases h₁ : k ∈ s i
    · exact ha i ih k h₁
    by_cases h₂ : k ∈ t i
    · exact hb i ih k h₂
    have he := hr (finProdFinEquiv (i,k.1),k.2) (fun hm => (mem_union.mp hm).elim
      (fun h => h₁ ((hs i k).mp h)) (fun h => h₂ ((ht i k).mp h)))
    simpa only [Equiv.symm_apply_apply] using he

omit [NeZero M₁] [NeZero M₂] in
theorem recover (c : Common n M₁) (x y : Tables T n) (a b : Private T n M₂)
    (ha : V C ((c,x),a) = V C ((c,y),a)) (hb : V C ((c,x),b) = V C ((c,y),b))
    (hr : ∀ k ∉ positive (key C ((c,x),a)) ∪ positive (key C ((c,x),b)),
      flatTape x k = flatTape y k) : x = y :=
  replay_both (p := u T) (I := Pos (m T) (w T) (J T)) x y
    (localReads C ((c,x),a)) (localReads C ((c,x),b))
    (positive (key C ((c,x),a))) (positive (key C ((c,x),b)))
    (local_mem C ((c,x),a)) (local_mem C ((c,x),b))
    (fun i ih => positive_reads C i ((c,x),a) ((c,y),a) rfl ih ha)
    (fun i ih => positive_reads C i ((c,x),b) ((c,y),b) rfl ih hb) hr

#print axioms lock
#print axioms fresh
#print axioms recover

private lemma allowance {d n u L : ℕ} {c : ℝ} (hd : 4 ≤ d) (hu : 0 < u)
    (hc : c ≤ (4 + 2 * (L : ℝ)) * ((n * u : ℕ) : ℝ)) :
    2 * (n * (1 / (d : ℝ))) ≤ n / 2 ∧
    5 * (n * (1 / (d : ℝ))) + 3 * c ≤ (48 + 16 * (L : ℝ)) * u * n / 2 := by
  have he : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : n * (1 / (d : ℝ)) ≤ n / 4 := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) he
  have hn : (n : ℝ) ≤ ((n * u : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hu)
  have hL : 0 ≤ (L : ℝ) * ((n * u : ℕ) : ℝ) := by positivity
  constructor
  · linarith only [hl]
  · rw [mul_assoc, mul_comm (u : ℝ), ← Nat.cast_mul]
    linarith only [hl,hn,hL,hc,Nat.cast_nonneg (α := ℝ) n]

theorem charge :
    ∃ cost : Sample T n M₁ M₂ → ℝ, (∀ p, 0 ≤ cost p) ∧
      (𝔼 p, cost p) ≤ condH (fun p => (table C p,key C p)) Prod.fst +
        condH (V C) (fun p => (D C p,p.1.1,p.2)) + bits (Control T n) ∧
      ∀ p q, (table C p,p.1) = (table C q,q.1) →
        readGain positive negative (key C p) (key C q) ≤ cost p + cost q := by
  have hs : bits (Tables T n) =
      Fintype.card (Fin (n * u T) × Pos (m T) (w T) (J T)) := by
    rw [table_bits, Fintype.card_prod, Fintype.card_fin, card_pos_type]
    simp only [F,Nat.cast_mul,mul_assoc]
  obtain ⟨cost,hc,hb,hg⟩ := two_history_charge flatTape hs (table C) (key C) (D C) (V C)
    positive negative (fun _ => by rw [positive,negative,card_positions,card_positions])
    (D_of_reads C) (fun c x y i j _ _ => recover C c x y i j)
  refine ⟨cost,hc,hb,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he : a = b := (Prod.mk.inj h).2
  subst b
  exact hg a i j (Prod.mk.inj h).1

set_option maxHeartbeats 800000 in
/-- The second decoder may even be told the first message and every
switch. The joint information budget still has a uniform NO gap. -/
theorem no_information (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) :
    firstScore (masked C) + secondScore (D C) (V C) <
      n * ((benchB T : ℝ) - 1 / epsDen T) := by
  apply lt_of_not_ge
  intro h
  have hi : bits (Tables T n) + bits (Packets T n) - n * (1 / (epsDen T : ℝ)) ≤
      firstScore (masked C) + secondScore (D C) (V C) := by
    rw [table_bits,packet_bits,← mul_add,← Nat.cast_add,← mul_sub]
    exact h
  obtain ⟨he,hv⟩ := near_capacity (masked C) (table C) (D C) (V C) (key C)
    (lock C) (fresh C) (fun p q e l => D_of_reads C p q l (by rw [e]; intros; rfl)) hi
  obtain ⟨cost,hc,hb,hg⟩ := charge C
  have hd : 4 ≤ epsDen T :=
    Nat.pow_le_pow_left (show 2 ≤ 128 * s T by have := s_pos T; omega) 2
  obtain ⟨h₁,h₂⟩ := allowance hd (u_pos T) (controls_bits T n)
  have hk : 0 < (48 + 16 * (L T : ℝ)) * u T :=
    mul_pos (add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (Nat.cast_pos.mpr (u_pos T))
  obtain ⟨p,hq,hcost⟩ := good_fiber (table C) cost hc hk (he.trans h₁)
    (hb.trans (hv.trans h₂))
  let W := fun p => (table C p,p.1)
  exact impossible (Ω := Slice W p) hw hn hno (fun u => claim C u.val)
    (fun u => registry C u.val) (fun u => u.val.2.2.1) (fun u => u.val.2.2.2)
    (fun u => selector C u.val) (fun u => cost u.val) hq
    (by rw [Nat.cast_mul, mul_comm (n : ℝ), ← mul_assoc]; exact hcost)
    (fun i j => hg i.val j.val ((mem_fiber.mp i.prop).trans (mem_fiber.mp j.prop).symm))

def firstWord (p : Sample T n M₁ M₂) := (spec T).first C p.1.1.1 p.2.1 (noise p)
def secondWord (p : Sample T n M₁ M₂) := (spec T).second C p.1.1.1 p.2.1 (noise p)

/-- Sum of the two mutual informations under independent uniform messages.
Each conditional entropy uses only the word seen by that receiver. -/
def receiverInformation : ℝ :=
  Real.logb 2 ((M₁ : ℝ) * M₂) -
    (condH (fun p => p.1.1.1) (firstWord C) + condH (fun p => p.2.1) (secondWord C))

omit [NeZero M₁] [NeZero M₂] in
private lemma joint_error :
    C.avgJointError = 𝔼 p : Sample T n M₁ M₂,
      if C.dec1 (firstWord C p) = p.1.1.1 ∧ C.dec2 (secondWord C p) = p.2.1
        then (0 : ℝ) else 1 := by
  rw [(spec T).avgJointError_eq C]
  symm
  exact Fintype.expect_equiv (draws T n M₁ M₂) _ _ fun _ => rfl

private lemma bits_fin (M : ℕ) : bits (Fin M) = Real.logb 2 M := by
  rw [bits,Fintype.card_fin,Real.logb]

theorem receiverInformation_le_scores :
    receiverInformation C ≤ firstScore (masked C) + secondScore (D C) (V C) := by
  rw [receiverInformation, Real.logb_mul (Nat.cast_ne_zero.mpr C.M1_pos.ne')
    (Nat.cast_ne_zero.mpr C.M2_pos.ne'), add_sub_add_comm, firstScore, secondScore, bits_fin, bits_fin]
  apply add_le_add
  · refine sub_le_sub_left (condH_refine _ _ _ ?_) _
    intro p q e
    simp only [Prod.mk.injEq] at e
    funext i
    simp only [firstWord, first_eq, e.1, e.2.1, e.2.2]
  · refine sub_le_sub_left (condH_refine _ _ _ ?_) _
    intro p q e
    simp only [Prod.mk.injEq] at e
    funext i
    simp only [secondWord, second_eq, noise, e.1.1, e.1.2, e.2.2]

theorem receiver_converse (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) :
    receiverInformation C < n * ((benchB T : ℝ) - 1 / epsDen T) :=
  (receiverInformation_le_scores C).trans_lt (no_information C hw hn hno)

theorem receiver_fano :
    (1 - C.avgJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤ receiverInformation C + 2 := by
  have h₁ := Fano (fun p : Sample T n M₁ M₂ => p.1.1.1) (firstWord C) C.dec1
    (p := C.avgJointError) (by
      rw [joint_error]
      refine expect_le_expect fun p _ => ?_
      by_cases h : C.dec1 (firstWord C p) = p.1.1.1
      · rw [ite_eq_left h]; split <;> norm_num
      simp [h])
  have h₂ := Fano (fun p : Sample T n M₁ M₂ => p.2.1) (secondWord C) C.dec2
    (p := C.avgJointError) (by
      rw [joint_error]
      refine expect_le_expect fun p _ => ?_
      by_cases h : C.dec2 (secondWord C p) = p.2.1
      · rw [ite_eq_left h]; split <;> norm_num
      simp [h])
  rw [receiverInformation, Real.logb_mul (Nat.cast_ne_zero.mpr C.M1_pos.ne')
    (Nat.cast_ne_zero.mpr C.M2_pos.ne')]
  linarith only [h₁,h₂]

theorem scores_fano :
    (1 - C.avgJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤
      firstScore (masked C) + secondScore (D C) (V C) + 2 :=
  (receiver_fano C).trans (add_le_add (receiverInformation_le_scores C) le_rfl)

omit [NeZero M₁] [NeZero M₂] in
theorem receiverInformation_of_zeroError (hz : C.ZeroError) :
    receiverInformation C = Real.logb 2 ((M₁ : ℝ) * M₂) := by
  have det {A B : Type} (x : Sample T n M₁ M₂ → A) (y : Sample T n M₁ M₂ → B)
      (d : B → A) (hd : ∀ p, d (y p) = x p) : condH x y = 0 := by
    rw [condH, sub_eq_zero]
    exact H_congr _ _ fun p q => ⟨fun e => (Prod.mk.inj e).2,
      fun e => Prod.ext (by rw [← hd p, ← hd q, e]) e⟩
  have h := ((spec T).zeroError_iff C).mp hz
  rw [receiverInformation,
    det _ (firstWord C) C.dec1 (fun p => (h p.1.1.1 p.2.1 (noise p)).1),
    det _ (secondWord C) C.dec2 (fun p => (h p.1.1.1 p.2.1 (noise p)).2), add_zero, sub_zero]

#print axioms charge
#print axioms no_information
#print axioms receiver_converse
#print axioms receiver_fano
#print axioms scores_fano

end Adaptive

section Converse

variable {T : SubgroupTestValue.SubgroupTestData} {n M₁ M₂ : ℕ}
    (C : FeedbackBCCode (channelOfFA T) n M₁ M₂)
    (hw : 0 < T.totalWeight) (hn : 0 < n) (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)

include hw hn hno

theorem adaptive_converse :
    (1 - C.avgJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤
      n * ((benchB T : ℝ) - 1 / epsDen T) + 2 := by
  let : NeZero M₁ := ⟨C.M1_pos.ne'⟩
  let : NeZero M₂ := ⟨C.M2_pos.ne'⟩
  exact (Adaptive.receiver_fano C).trans (add_le_add (Adaptive.receiver_converse C hw hn hno).le le_rfl)

theorem adaptive_max_error_converse :
    (1 - C.maxJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤
      n * ((benchB T : ℝ) - 1 / epsDen T) + 2 :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left C.avgJointError_le_maxJointError 1)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.mul_pos C.M1_pos C.M2_pos))).trans
    (adaptive_converse C hw hn hno)

/-- With exact decoding the two conditional entropies vanish, so no
finite-block Fano slack is needed. -/
theorem adaptive_zero_error_converse (hz : C.ZeroError) :
    Real.logb 2 ((M₁ : ℝ) * M₂) < n * ((benchB T : ℝ) - 1 / epsDen T) := by
  let : NeZero M₁ := ⟨C.M1_pos.ne'⟩
  let : NeZero M₂ := ⟨C.M2_pos.ne'⟩
  exact (Adaptive.receiverInformation_of_zeroError C hz).symm.trans_lt
    (Adaptive.receiver_converse C hw hn hno)

end Converse

theorem no_capacity : NoBound := fun T hw hno =>
  capacity_le_of_finite (channelOfFA T) _ fun C hn => adaptive_converse C hw hn hno

def BlockConverse (W : FeedbackDMBC) (R : ℝ) : Prop :=
  ∀ {n M₁ M₂ : ℕ} (C : FeedbackBCCode W n M₁ M₂), 0 < n →
    (1 - C.avgJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤ n * R + 2 ∧
    (1 - C.maxJointError) * Real.logb 2 ((M₁ : ℝ) * M₂) ≤ n * R + 2 ∧
    (C.ZeroError → Real.logb 2 ((M₁ : ℝ) * M₂) < n * R)

/-- The vector encoder can mix the histories of all streams. Serializing
its whole block incurs the two decoder penalties only once, not per stream. -/
theorem adaptive_parallel_converse {T : SubgroupTestValue.SubgroupTestData} {t : ℕ}
    (hw : 0 < T.totalWeight) (ht : 0 < t) (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) :
    BlockConverse ((channelOfFA T).parallel t) (t * ((benchB T : ℝ) - 1 / epsDen T)) := by
  intro n M₁ M₂ C hn
  rw [← mul_assoc, ← Nat.cast_mul n t, ← C.avgJointError_serialize, ← C.maxJointError_serialize]
  have hnt := Nat.mul_pos hn ht
  exact ⟨adaptive_converse C.serialize hw hnt hno,
    adaptive_max_error_converse C.serialize hw hnt hno,
    fun hz => adaptive_zero_error_converse C.serialize hw hnt hno (C.zeroError_serialize hz)⟩

def ZeroErrorLimit (W : FeedbackDMBC) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ (n M₁ M₂ : ℕ) (C : FeedbackBCCode W n M₁ M₂),
    N ≤ n ∧ 0 < n ∧ C.ZeroError ∧ R - ε < Real.logb 2 ((M₁ : ℝ) * M₂) / n

theorem zeroErrorLimit_iff (W : FeedbackDMBC) (R : ℝ) :
    ZeroErrorLimit W R ↔ R ≤ FeedbackBCZeroErrorSumCapacity W := by
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨n, M₁, M₂, C, _, hn, hz, hr⟩ := h ε he 0
    exact sub_le_iff_le_add.mp (hr.le.trans (le_csSup (feedbackBCZeroErrorSumRates_bddAbove W)
      ⟨n, M₁, M₂, C, hn, hz, rfl⟩))
  · intro h ε he N
    obtain ⟨_, ⟨n, M₁, M₂, C, hn, hz, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
      (show (FeedbackBCZeroErrorSumRates W).Nonempty from ⟨0, zero_mem_feedbackBCZeroErrorSumRates W⟩)
      ((sub_lt_self R he).trans_le h)
    have hk := Nat.succ_pos N
    refine ⟨_, _, _, C.repeatBlock (N + 1),
      (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hn), Nat.mul_pos hk hn,
      C.zeroError_repeatBlock hz _, ?_⟩
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_pow, Real.logb_pow,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- One compiler takes both the desired integer gap and the machine.
The YES witnesses are arbitrarily long exact codes; the NO bound holds
for every positive blocklength, before taking any capacity limit. -/
theorem finite_halting_gap :
    ∃ f : ℕ → Nat.Partrec.Code → FeedbackDMBC × ℕ, Computable₂ f ∧
      ∀ k, 0 < k → ∀ c,
        let W := (f k c).1
        let B : ℝ := (f k c).2
        W.FlatDyadic ∧ FeedbackBCSumCapacity W ≤ B ∧
          ((c.eval 0).Dom → ZeroErrorLimit W B) ∧
          (¬ (c.eval 0).Dom → BlockConverse W (B - k)) := by
  obtain ⟨test, hc, htest⟩ := K2.FA.halting_reduction
  let t (k : ℕ) (c : Nat.Partrec.Code) := k * epsDen (test c)
  have ht : Computable (fun p : ℕ × Nat.Partrec.Code => t p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp Computable.fst ((computable_epsDen.comp hc).comp Computable.snd)
  refine ⟨fun k c => ((channelOfFA (test c)).parallel (t k c), t k c * benchB (test c)), ?_, ?_⟩
  · exact (FeedbackDMBC.computable_parallel.comp
      ((computable_channelOfFA.comp hc).comp Computable.snd) ht).pair
      (Primrec.nat_mul.to_comp.comp ht ((computable_benchB.comp hc).comp Computable.snd))
  intro k hk c
  obtain ⟨_, hw, hy, hn⟩ := htest c
  have hp : 0 < t k c := Nat.mul_pos hk (epsDen_pos _)
  refine ⟨(channel_flatDyadic _).parallel _, ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [feedbackBCSumCapacity_parallel _ hp, Nat.cast_mul (t k c) (benchB (test c))]
    exact mul_le_mul_of_nonneg_left (capacity_cut _) (Nat.cast_nonneg _)
  · rw [zeroErrorLimit_iff, feedbackBCZeroErrorSumCapacity_parallel _ hp,
      Nat.cast_mul (t k c) (benchB (test c))]
    exact mul_le_mul_of_nonneg_left (yes_zero_error_capacity (hy hh)) (Nat.cast_nonneg _)
  · have he : (t k c : ℝ) * (1 / epsDen (test c) : ℝ) = k := by
      unfold t
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (epsDen_pos _).ne'),
        mul_one]
    rw [Nat.cast_mul (t k c) (benchB (test c)), ← he, ← mul_sub]
    intro n M₁ M₂ C hlen
    exact adaptive_parallel_converse hw hp (hn hh) C hlen

theorem halting_gap (k : ℕ) (hk : 0 < k) : GapReduction FeedbackDMBC.FlatDyadic k := by
  obtain ⟨f, hf, h⟩ := finite_halting_gap
  refine ⟨f k, hf.comp (Computable.const k) Computable.id, fun c => ?_⟩
  obtain ⟨hd, hu, hy, hn⟩ := h k hk c
  refine ⟨hd, fun hh => ?_, fun hh => capacity_le_of_finite _ _ fun C hp => (hn hh C hp).1⟩
  have hl := (zeroErrorLimit_iff _ _).mp (hy hh)
  have hz := feedbackBCZeroErrorSumCapacity_le_sumCapacity (f k c).1
  exact ⟨le_antisymm (hz.trans hu) hl, le_antisymm hu (hl.trans hz)⟩

#print axioms adaptive_converse
#print axioms adaptive_max_error_converse
#print axioms adaptive_zero_error_converse
#print axioms no_capacity
#print axioms adaptive_parallel_converse
#print axioms zeroErrorLimit_iff
#print axioms finite_halting_gap
#print axioms halting_gap

end FeedbackBC

/-- A program may diverge on all other inputs. On the promised tables every
nonzero transition probability is the same negative power of two. -/
theorem feedbackBC_flat_dyadic_programs :
    FeedbackBC.NoFlatDyadicProgram FeedbackBCSumCapacity ∧
      FeedbackBC.NoFlatDyadicProgram FeedbackBCMaxErrorSumCapacity ∧
      FeedbackBC.NoFlatDyadicProgram FeedbackBCZeroErrorSumCapacity := by
  have hard (cap : FeedbackDMBC → ℝ)
      (lower : ∀ W, FeedbackBCZeroErrorSumCapacity W ≤ cap W)
      (upper : ∀ W, cap W ≤ FeedbackBCSumCapacity W) : FeedbackBC.NoFlatDyadicProgram cap := by
    rintro ε he ⟨c, hc⟩
    exact FeedbackBC.not_partrec_of_gap FeedbackBC.halting_gap cap lower upper ε he
      ⟨_, Nat.Partrec.Code.eval_part.comp (Computable.const c)
        (Computable.encode.comp FeedbackDMBC.primrec_toRaw.to_comp), hc⟩
  exact ⟨hard _ feedbackBCZeroErrorSumCapacity_le_sumCapacity (fun _ => le_rfl),
    hard _ feedbackBCZeroErrorSumCapacity_le_maxError feedbackBCMaxErrorSumCapacity_le_sumCapacity,
    hard _ (fun _ => le_rfl) feedbackBCZeroErrorSumCapacity_le_sumCapacity⟩

theorem FeedbackBC.uncomputable :
    FeedbackBCSumCapacityUncomputable ∧ FeedbackBCZeroErrorSumCapacityUncomputable :=
  ⟨(FeedbackBC.noProgram_iff _).mp feedbackBC_flat_dyadic_programs.1.noProgram,
    (FeedbackBC.noProgram_iff _).mp feedbackBC_flat_dyadic_programs.2.2.noProgram⟩

theorem feedbackBC_sum_capacity_uncomputable : FeedbackBCSumCapacityUncomputable :=
  FeedbackBC.uncomputable.1

theorem feedbackBC_max_error_no_program : FeedbackBC.NoProgram FeedbackBCMaxErrorSumCapacity :=
  feedbackBC_flat_dyadic_programs.2.1.noProgram

theorem feedbackBC_max_error_sum_capacity_uncomputable :
    FeedbackBCMaxErrorSumCapacityUncomputable :=
  (FeedbackBC.noProgram_iff _).mp feedbackBC_max_error_no_program

theorem feedbackBC_zero_error_sum_capacity_uncomputable :
    FeedbackBCZeroErrorSumCapacityUncomputable := FeedbackBC.uncomputable.2

/-- Even a partial program required to halt only on valid rational joint
tables cannot uniformly approximate either operational sum capacity. -/
theorem feedbackBC_rational_programs :
    FeedbackBC.NoProgram FeedbackBCSumCapacity ∧
      FeedbackBC.NoProgram FeedbackBCZeroErrorSumCapacity :=
  ⟨feedbackBC_flat_dyadic_programs.1.noProgram, feedbackBC_flat_dyadic_programs.2.2.noProgram⟩

#print axioms feedbackBC_flat_dyadic_programs
#print axioms feedbackBC_sum_capacity_uncomputable
#print axioms feedbackBC_max_error_no_program
#print axioms feedbackBC_max_error_sum_capacity_uncomputable
#print axioms feedbackBC_zero_error_sum_capacity_uncomputable
#print axioms feedbackBC_rational_programs

end ExtraChannels
