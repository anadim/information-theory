import BdcUpper.IntWindow

/- A deterministic variable raw window with a potential on the terminal
survivor atom. Closure is a checkable word identity, not stationarity. -/
namespace BdcUpper
open BDCFormal

structure TailWindow (I W : Type*) where
  obs : Observer I
  q : I → BinaryCode
  r : W → Bool → I → BinaryCode
  v : W → I → ℝ
  raw : W → List Bool
  init : W
  initLen : ℕ
  init_word : raw init = List.replicate initLen false
  next : W → Bool → W
  exitWord : W → Bool → List Bool
  closure : ∀ w b, b :: raw w = raw (next w b) ++ exitWord w b

private theorem adj_cat {I : Type*} (p : Anchor) (o : Observer I)
    (x u : List Bool) (f : I → ℝ) :
    adj p o (x ++ u) f = adj p o u (adj p o x f) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih => exact ih (operator p o a f)

private theorem see_cat {I : Type*} (p : Anchor) (o : Observer I)
    (x u : List Bool) (f : I → ℝ) :
    see p o (x ++ u) f = see p o u (adj p o x f) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih => exact (see_cons p o a (x ++ u) f).trans (ih (operator p o a f))

private theorem pad_zeros {I : Type*} (p : Anchor) (o : Observer I) (n : ℕ) (f : I → ℝ) :
    adj p o (List.replicate n false) f o.pad = f o.pad := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, adj, ih]
    simp only [operator, o.pad_zero, Anchor.s]
    ring

private theorem see_max {I : Type*} (p : Anchor) (o : Observer I)
    (u : List Bool) (f : I → ℝ) (v : ℝ) (h : ∀ i, f i ≤ v) : see p o u f ≤ v := by
  unfold see mean
  exact (expect_mono (traceLaw p u) (fun y => h (o.read y.val))).trans_eq (expect_const _ _)

private theorem see_min {I : Type*} (p : Anchor) (o : Observer I)
    (u : List Bool) (f : I → ℝ) (v : ℝ) (h : ∀ i, v ≤ f i) : v ≤ see p o u f := by
  unfold see mean
  exact (expect_const (traceLaw p u) v).symm.trans_le
    (expect_mono (traceLaw p u) (fun y => h (o.read y.val)))

def TailWindow.rows {I W : Type*} (A : TailWindow I W) (p : Anchor) (θ : ℝ) : Prop :=
  ∀ w b i, adj p A.obs (A.raw w) (localCost p A.obs A.q (A.r w b) b) i +
    adj p A.obs (A.exitWord w b) (A.v (A.next w b)) i - A.v w i ≤ θ

theorem TailWindow.word_bound {I W : Type*} (A : TailWindow I W) (p : Anchor)
    {θ B : ℝ} (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B) (x : List Bool) :
    scoreAt p A.obs A.q x ≤ x.length * θ + 2*B := by
  have inv (y : List Bool) : ∃ (w : W) (u : List Bool),
      (∀ f, see p A.obs y f = see p A.obs u (adj p A.obs (A.raw w) f)) ∧
      scoreAt p A.obs A.q y + see p A.obs u (A.v w) ≤ y.length * θ + B := by
    induction y with
    | nil =>
      refine ⟨A.init, [], fun f => ?_, ?_⟩
      · rw [see_nil, see_nil, A.init_word, pad_zeros]
      · have hs : scoreAt p A.obs A.q [] ≤ 0 := by
          simpa [scoreAt, mean_nil, outputCost] using (traceLaw p []).entropy_nonneg
        rw [see_nil]; simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add]
        linarith [(abs_le.mp (radius A.init A.obs.pad)).2]
    | cons b y ih =>
      obtain ⟨w,u,obs,prev⟩ := ih
      let t := A.next w b
      let e := A.exitWord w b
      let g := localCost p A.obs A.q (A.r w b) b
      refine ⟨t,e++u,fun f => ?_,?_⟩
      · rw [see_cons, obs, see_cat]
        change see p A.obs u (adj p A.obs (b::A.raw w) f) = _
        rw [A.closure w b, adj_cat]
      · have hrow := see_max p A.obs u
            (fun i => adj p A.obs (A.raw w) g i + adj p A.obs e (A.v t) i - A.v w i)
            θ (rows w b)
        change expect (traceLaw p u) (fun y => _ + _ - _) ≤ θ at hrow
        rw [expect_sub, expect_add] at hrow
        change see p A.obs u (adj p A.obs (A.raw w) g) +
          see p A.obs u (adj p A.obs e (A.v t)) - see p A.obs u (A.v w) ≤ θ at hrow
        have hscore := score_cons p A.obs A.q b y (A.r w b)
        change scoreAt p A.obs A.q (b::y) ≤ scoreAt p A.obs A.q y + see p A.obs y g at hscore
        rw [obs] at hscore
        rw [see_cat]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
  obtain ⟨w,u,_,h⟩ := inv x
  linarith [see_min p A.obs u (A.v w) (-B) (fun i => (abs_le.mp (radius w i)).1)]

theorem TailWindow.ambient {I W : Type*} (A : TailWindow I W) (p : Anchor)
    {θ B : ℝ} (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B) : AmbientEnvelope p θ B := by
  intro n
  refine ⟨wordLaw (outputCost A.obs A.q) n, wordLaw_pos _ _, fun x => ?_⟩
  rw [wordLaw_div]
  simp only [thinOutput, expect, Law.map_expectation,
    Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
  exact add_le_add (A.word_bound p rows radius x.val)
    (Real.log_le_log (part_pos _ _) (output_partition A.obs A.q n))

structure TailIntData (N S : ℕ) (W : Type*) where
  base : WindowData N S
  raw : W → List Bool
  init : W
  initLen : ℕ
  init_word : raw init = List.replicate initLen false
  next : W → Bool → W
  exitWord : W → Bool → List Bool
  closure : ∀ w b, b :: raw w = raw (next w b) ++ exitWord w b
  h : W → Vector ℤ N

namespace TailIntData
variable {N S : ℕ} {W : Type*} (D : TailIntData N S W)

noncomputable def model : TailWindow (Fin N) W where
  obs := D.base.obs
  q := D.base.model.q
  r w b := D.base.model.r (D.raw w) b
  v w i := ((D.h w).get i : ℝ) / S
  raw := D.raw
  init := D.init
  initLen := D.initLen
  init_word := D.init_word
  next := D.next
  exitWord := D.exitWord
  closure := D.closure

def costs (w : W) (b : Bool) :=
  D.base.run (D.raw w) (Vector.ofFn (D.base.coeff (D.raw w) b))

def potentials (w : W) (b : Bool) :=
  D.base.run (D.exitWord w b) (D.h (D.next w b))

/-- Two integer weighted adjoints; rational comparison just clears their
different positive powers of the same integer denominator. -/
def row (w : W) (b : Bool) : Prop :=
  ∀ i : Fin N, ((D.costs w b).get i : ℚ) / (D.base.grid.den : ℚ)^((D.raw w).length+1) +
    ((D.potentials w b).get i : ℚ) / (D.base.grid.den : ℚ)^(D.exitWord w b).length -
    ((D.h w).get i : ℚ) ≤ (D.base.target : ℚ)

instance (w : W) (b : Bool) : Decidable (D.row w b) := by unfold row; infer_instance

private theorem get_mk {α : Type*} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

theorem rows_sound (ok : ∀ w b, D.row w b) :
    D.model.rows D.base.grid.anchor ((D.base.target : ℝ)/S) := by
  intro w b i
  let g := localCost D.base.grid.anchor D.base.obs D.base.model.q
    (D.base.model.r (D.raw w) b) b
  have ds : (0:ℝ) < D.base.grid.den := Nat.cast_pos.mpr D.base.grid.den_pos
  have ss : (0:ℝ) < S := Nat.cast_pos.mpr D.base.scale_pos
  have cf (j : Fin N) : (D.base.grid.den : ℝ)*S*g j ≤
      ((Vector.ofFn (D.base.coeff (D.raw w) b)).get j : ℝ) := by
    rw [get_mk]; exact D.base.coeff_sound _ _ _
  have val (u : W) (j : Fin N) : (S:ℝ)*D.model.v u j = ((D.h u).get j : ℝ) := by
    change (S:ℝ)*(_/S) = _
    field_simp
  have hca := D.base.run_sound (D.raw w) g _ _ cf i
  have hpa := D.base.run_sound (D.exitWord w b) (D.model.v (D.next w b))
    (D.h (D.next w b)) S (fun j => (val _ j).le) i
  have hc : (S:ℝ)*adj D.base.grid.anchor D.base.obs (D.raw w) g i ≤
      ((D.costs w b).get i : ℝ)/(D.base.grid.den : ℝ)^((D.raw w).length+1) := by
    apply (le_div_iff₀ (pow_pos ds _)).mpr
    calc
      _ = (D.base.grid.den : ℝ)^(D.raw w).length * ((D.base.grid.den : ℝ)*S) *
          adj D.base.grid.anchor D.base.obs (D.raw w) g i := by rw [pow_succ]; ring
      _ ≤ _ := hca
  have hp : (S:ℝ)*adj D.base.grid.anchor D.base.obs (D.exitWord w b)
      (D.model.v (D.next w b)) i ≤
      ((D.potentials w b).get i : ℝ)/(D.base.grid.den : ℝ)^(D.exitWord w b).length := by
    apply (le_div_iff₀ (pow_pos ds _)).mpr
    calc
      _ = (D.base.grid.den : ℝ)^(D.exitWord w b).length * S *
          adj D.base.grid.anchor D.base.obs (D.exitWord w b) (D.model.v (D.next w b)) i := by ring
      _ ≤ _ := hpa
  have hrow : ((D.costs w b).get i : ℝ)/(D.base.grid.den : ℝ)^((D.raw w).length+1) +
      ((D.potentials w b).get i : ℝ)/(D.base.grid.den : ℝ)^(D.exitWord w b).length -
      ((D.h w).get i : ℝ) ≤ (D.base.target : ℝ) := by exact_mod_cast ok w b i
  change adj D.base.grid.anchor D.base.obs (D.raw w) g i +
    adj D.base.grid.anchor D.base.obs (D.exitWord w b) (D.model.v (D.next w b)) i -
    D.model.v w i ≤ (D.base.target : ℝ)/S
  apply (le_div_iff₀ ss).mpr
  nlinarith only [hc,hp,hrow,val w i]

theorem capacity (ok : ∀ w b, D.row w b) (rad : ℤ)
    (hr : ∀ w i, |(D.h w).get i| ≤ rad) (beta : ℚ) (hb : 0 ≤ beta)
    (ht : (D.base.target : ℚ) ≤ S*D.base.grid.s.prob*beta*logTwoLower)
    {d : ℝ} (hd : (D.base.grid.d.prob : ℝ) ≤ d) (hd1 : d < 1) :
    operationalCapacity d (D.base.grid.anchor.pos.le.trans hd) hd1.le ≤ (1-d)*(beta:ℝ) := by
  have ss : (0:ℝ) < S := Nat.cast_pos.mpr D.base.scale_pos
  have hv (w : W) (i : Fin N) : |D.model.v w i| ≤ (rad : ℝ)/S := by
    change |((D.h w).get i : ℝ)/(S:ℝ)| ≤ _
    rw [abs_div, abs_of_pos ss]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr w i) ss.le
  apply normalized_bound (D.model.ambient _ (D.rows_sound ok) hv) _ hd hd1
  rw [D.base.grid.sd]
  apply (div_le_iff₀ ss).mpr
  have h : (D.base.target : ℝ) ≤ S*(D.base.grid.s.prob : ℝ)*(beta : ℝ)*(logTwoLower : ℝ) := by
    exact_mod_cast ht
  have hs : (0:ℝ) ≤ (D.base.grid.s.prob : ℝ) := by exact_mod_cast D.base.grid.s.pos.le
  have hβ : (0:ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb
  have hlog := mul_le_mul_of_nonneg_left log_two_enclosure.1 (mul_nonneg (mul_nonneg ss.le hs) hβ)
  linarith only [h, hlog]

end TailIntData
end BdcUpper
