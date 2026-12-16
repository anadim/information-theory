module

public import Relay.BudgetAndCoupling

/-!
# Entropy budget for the three-terminal source

The cost of a selected transcript is charged at its surprise under the original
one-copy law. Thus the two queries may even be chosen adversarially from the
data tape. Maximizing the net cost before averaging freezes a single tape and
gives a pointwise comparison, with an averaged allowance on its endpoints.
-/

@[expose] public section
noncomputable section
namespace ExtraChannels.SC3

open Finset Relay.Budget
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048

section Entropy
variable {U V A B C : Type} [Fintype U]

abbrev pair (X : U → A) (Y : U → B) := fun i => (X i, Y i)

def width (A : Type) [Fintype A] : ℝ := Real.log (Fintype.card A) / Real.log 2

theorem width_prod (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    width (A × B) = width A + width B := by
  simp only [width, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (by positivity : (Fintype.card A : ℝ) ≠ 0) (by positivity : (Fintype.card B : ℝ) ≠ 0),
    add_div]

theorem width_bits (V : Type) [Fintype V] [DecidableEq V] : width (V → Bool) = Fintype.card V :=
  log_card_pow (by simp)

theorem width_word (N : ℕ) : width (Word N) = 2 * (N : ℝ) := by
  simpa only [width, Nat.cast_mul, Nat.cast_ofNat] using log_card_pow (card_word N)

theorem joint_le [Fintype A] {X : U → A} {Y : U → B} {a b : ℝ}
    (hx : H X ≤ a) (hy : H Y ≤ b) : H (pair X Y) ≤ a + b :=
  (H_pair_le X Y).trans (add_le_add hx hy)

theorem Hwidth [Nonempty U] [Fintype A] (X : U → A) : H X ≤ width A :=
  H_le_log_card X

def price (X : U → A) (Y : U → B) (i : U) :=
  -Real.log (law X Y (Y i) (X i)) / Real.log 2

theorem price_nonneg [Fintype A] (X : U → A) (Y : U → B) (i : U) :
    0 ≤ price X Y i := by
  have h := single_le_sum (f := law X Y (Y i)) (fun x _ => law_nonneg X Y (Y i) x)
    (mem_univ (X i))
  rw [law_sum] at h
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (law_nonneg ..) h)) logTwo_pos.le

theorem price_mean (X : U → A) (Y : U → B) :
    (𝔼 i, price X Y i) = H (pair X Y) - H Y := (condH_eq X Y).symm

/-- Charge a conditional description at the original law, not the law induced
by `select`. All the selected outcomes are in the original support. -/
theorem add_price [Fintype A] [Fintype V] (X : U → A) (Y : U → B)
    (select : V → U) (G : V → C)
    (h : ∀ i j, G i = G j → Y (select i) = Y (select j)) :
    H (pair (X ∘ select) G) ≤ (𝔼 i, price X Y (select i)) + H G := by
  by_cases hv : Nonempty V
  · let _ : Nonempty B := hv.map (Y ∘ select)
    obtain ⟨f, hf⟩ := (Function.factorsThrough_iff (Y ∘ select)).mp
      (show Function.FactorsThrough (Y ∘ select) G from fun _ _ => h _ _)
    have he (i) : f (G i) = Y (select i) := congrFun hf.symm i
    have hh := condH_le_score (X ∘ select) G (fun c => law X Y (f c))
      (fun _ _ => law_nonneg ..) (fun i => by rw [he]; exact law_sum ..)
      (fun i => by rw [he]; exact law_pos ..)
    simp only [he, Function.comp_apply] at hh
    exact sub_le_iff_le_add.mp hh
  · let _ : IsEmpty V := not_nonempty_iff.mp hv
    simp [H]

/-- Conditional support bound. The auxiliary alphabet may change with the
fiber and does not have to be independent of the transmitted information. -/
theorem add_support [Fintype A] (X : U → A) (Y : U → B) (k : U → ℕ)
    (h : ∀ i, ∃ (D : Type) (_ : Fintype D) (f : U → D), Fintype.card D ≤ 2 ^ k i ∧
      ∀ j l, Y j = Y i → Y l = Y i → f j = f l → X j = X l) :
    H (pair X Y) ≤ (𝔼 i, (k i : ℝ)) + H Y := by
  let S (y : B) := (fiber Y y).image X
  have mem (i : U) : X i ∈ S (Y i) := mem_image_of_mem _ (by simp)
  have pos (i : U) : 0 < ((S (Y i)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem i⟩)
  have bound (i : U) : (S (Y i)).card ≤ 2 ^ k i := by
    obtain ⟨D, inst, f, hd, hf⟩ := h i
    have rep (x : S (Y i)) : ∃ j, Y j = Y i ∧ X j = x.val := by
      simpa only [S, mem_image, mem_fiber] using x.property
    choose r hr hxr using rep
    have hi : Function.Injective (f ∘ r) := by
      intro x y he
      apply Subtype.ext
      rw [← hxr x, ← hxr y]
      exact hf _ _ (hr x) (hr y) he
    simpa only [Fintype.card_coe] using (Fintype.card_le_of_injective _ hi).trans hd
  let q (y : B) (x : A) := if x ∈ S y then ((S y).card : ℝ)⁻¹ else 0
  have hq (i : U) (x : A) : 0 ≤ q (Y i) x := by unfold q; split <;> positivity
  have hs (i : U) : ∑ x, q (Y i) x = 1 := by
    simp [q, (pos i).ne']
  have hp (i : U) : 0 < q (Y i) (X i) := by
    simp only [q, ite_eq_left (mem i)]
    exact inv_pos.mpr (pos i)
  apply sub_le_iff_le_add.mp
  refine (condH_le_score X Y q hq hs hp).trans (expect_le_expect fun i _ => ?_)
  simp only [q, ite_eq_left (mem i), Real.log_inv, neg_neg]
  rw [div_le_iff₀ logTwo_pos, ← Real.log_pow]
  exact Real.log_le_log (pos i) (by exact_mod_cast bound i)

theorem add_bits [Fintype A] (X : U → A) (Y : U → B)
    (S : U → Finset V) (F : U → V → Bool)
    (h : ∀ i j l, Y j = Y i → Y l = Y i → (∀ v ∈ S i, F j v = F l v) → X j = X l) :
    H (pair X Y) ≤ (𝔼 i, ((S i).card : ℝ)) + H Y := by
  refine add_support X Y (fun i => (S i).card) fun i =>
    ⟨S i → Bool, inferInstance, fun j v => F j v, by simp, ?_⟩
  intro j l hj hl he
  exact h i j l hj hl fun v hv => congrFun he ⟨v, hv⟩

theorem H_inj [Nonempty U] (X : U → A) (h : Function.Injective X) :
    width U ≤ H X := by
  rw [show width U = H (@id U) from H_id.symm]
  exact H_le_of_factors _ _ fun _ _ he => h he

theorem minimize [Nonempty U] (f : U → ℝ) : ∃ i, f i ≤ 𝔼 j, f j := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i, le_expect univ_nonempty hi⟩

theorem freeze [Nonempty U] [Fintype V] [Nonempty V]
    (d : U → V → V → ℝ) (p r : U × V → ℝ) (a b c : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (h₁ : (𝔼 x, p x) ≤ a) (h₂ : (𝔼 x, r x) ≤ b)
    (h : ∀ f g : U → V, (𝔼 i, d i (f i) (g i)) ≤
      (𝔼 i, p (i, f i)) + (𝔼 i, r (i, g i)) + c) :
    ∃ (i : U) (cost : V → ℝ), (𝔼 v, cost v) ≤ a + b + c / 2 ∧
      ∀ v w, d i v w ≤ cost v + cost w := by
  let net (i : U) (q : V × V) := d i q.1 q.2 - p (i, q.1) - r (i, q.2)
  choose best _ hbest using fun i => exists_max_image univ (net i) univ_nonempty
  let m i := net i (best i)
  have hm : (𝔼 i, m i) ≤ c := by
    simp only [m, net, expect_sub_distrib]
    linarith only [h (fun i => (best i).1) (fun i => (best i).2)]
  let cost (i : U) (v : V) := p (i, v) + r (i, v) + m i / 2
  obtain ⟨i, hi⟩ := minimize fun i => 𝔼 v, cost i v
  refine ⟨i, cost i, hi.trans ?_, fun v w => ?_⟩
  · rw [← univ_product_univ, expect_product] at h₁ h₂
    simp only [cost, expect_add_distrib, Fintype.expect_const, ← expect_div]
    linarith only [h₁, h₂, hm]
  · have he : d i v w - p (i, v) - r (i, w) ≤ m i := hbest i (v,w) (mem_univ _)
    unfold cost
    linarith only [he, hp (i,w), hr (i,v)]

end Entropy

section Probes
variable {N m w J : ℕ}

abbrev Addr (N m w J : ℕ) := Fin N × Pos m w J
abbrev Len (N m w J : ℕ) := N * (J * (m + w))
abbrev Size (N m w J : ℕ) := Fintype.card (Addr N m w J)
abbrev Data (N m w J : ℕ) := Tape N m w J × Tape N m w J × Tape N m w J
abbrev Query (N : ℕ) (Z : Type) := Word N × Z
abbrev Sample (N m w J : ℕ) (Z : Type) := Data N m w J × Query N Z

def mask {V : Type} (x y : V → Bool) : V → Bool := fun v => xor (x v) (y v)

theorem mask_right {V : Type} {a b c : V → Bool} (h : mask a c = mask b c) : a = b := by
  funext i
  exact Bool.xor_left_inj.mp (congrFun h i)

theorem mask_left {V : Type} {a b c : V → Bool} (h : mask c a = mask c b) : a = b := by
  funext i
  exact Bool.xor_right_inj.mp (congrFun h i)

def cycle (a : Fin 4) : Equiv.Perm (Word N) :=
  Equiv.piCongrRight fun _ => Equiv.addRight a

/-- The four labels are allowed to be different. Selectors zero and one
always read opposite members of every shared pair. -/
theorem four_reads (x y : Tape N m w J) (s : Word N) (l : Fin 4 → Fin N → ℕ)
    (h : ∀ a, read (l a) (cycle a s) x = read (l a) (cycle a s) y) : x = y := by
  have get (i : Fin N) (a : Fin 4) (k : Slot m w J) :
      x (i, position (l (a - s i) i) a k) = y (i, position (l (a - s i) i) a k) := by
    have he := congrFun (congrFun (h (a - s i)) i) k
    have ha : cycle (a - s i) s i = a := add_sub_cancel _ _
    simpa only [Relay.Budget.read, Relay.Budget.probe, ha] using he
  funext p
  rcases p with ⟨i, ⟨a,k⟩ | ⟨k,b⟩⟩
  · exact get i a (.inl k)
  · cases b
    · simpa [position, shared, side02, side03] using get i 0 (.inr k)
    · simpa [position, shared, side02, side03] using get i 1 (.inr k)

theorem width_tape (N m w J : ℕ) : width (Tape N m w J) = Size N m w J :=
  width_bits (Addr N m w J)

theorem data_width (N m w J : ℕ) : width (Data N m w J) = 3 * (Size N m w J : ℝ) := by
  rw [width_prod, width_prod, width_tape]
  ring

end Probes

/-- A finite block after reindexing all the replicated ports. There is no
locality restriction on `labels`, `sel`, or the analytical repair string. -/
structure Experiment (N m w J : ℕ) (Z I K L B E : Type) where
  first : Tape N m w J → Tape N m w J → I
  second : Tape N m w J → Tape N m w J → K
  helper : Tape N m w J → Query N Z → L
  labels : Sample N m w J Z → B
  sel : Sample N m w J Z → Word N
  pos : B → Fin N → ℕ
  neg : B → Fin N → ℕ
  repair : Sample N m w J Z → E

namespace Experiment
variable {N m w J : ℕ} {Z I K L B E : Type}
variable (F : Experiment N m w J Z I K L B E)

def main (t : Data N m w J) :=
  (F.first t.1 t.2.1, F.second t.1 t.2.2)

def side (u : Sample N m w J Z) := (F.main u.1, u.2)
def msg (u : Sample N m w J Z) := F.helper u.1.2.2 u.2
def ctrl (u : Sample N m w J Z) := (F.labels u, F.sel u)
def A (u : Sample N m w J Z) := read (F.pos (F.labels u)) u.2.1 u.1.1
def D (u : Sample N m w J Z) := read (F.neg (F.labels u)) (F.sel u) u.1.2.2
def PAD (u : Sample N m w J Z) := (mask u.1.2.1 u.1.2.2, F.A u, F.D u)
def ext (u : Sample N m w J Z) := (F.msg u, F.repair u)
def context (u : Sample N m w J Z) := (F.D u, F.side u)
def Correct : Prop :=
  ∀ u v, F.side u = F.side v → F.ext u = F.ext v → F.ctrl u = F.ctrl v ∧ F.PAD u = F.PAD v

def posSet (u : Sample N m w J Z) :=
  positions m w J (F.pos (F.labels u)) u.2.1
def negSet (u : Sample N m w J Z) :=
  positions m w J (F.neg (F.labels u)) (F.sel u)
def diff (t : Data N m w J) (q q' : Query N Z) : ℝ :=
  ((F.posSet (t,q) ∪ F.posSet (t,q')).card : ℝ) -
    ((F.negSet (t,q) ∪ F.negSet (t,q')).card : ℝ)

def rotate (a : Fin 4) : Equiv.Perm (Sample N m w J Z) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (cycle a) (Equiv.refl _))

def repairs (u : Sample N m w J Z) : (E × E) × (E × E) :=
  ((F.repair (rotate 0 u), F.repair (rotate 1 u)), (F.repair (rotate 2 u), F.repair (rotate 3 u)))

theorem cyclic_decode (hc : F.Correct) (u v : Sample N m w J Z)
    (hs : F.side u = F.side v) (hw : u.1.2.2 = v.1.2.2) (he : F.repairs u = F.repairs v) :
    u = v := by
  obtain ⟨hm, hq⟩ := Prod.mk.inj hs
  have er (a : Fin 4) : F.repair (rotate a u) = F.repair (rotate a v) := by
    simp only [repairs, Prod.mk.injEq] at he
    fin_cases a
    · exact he.1.1
    · exact he.1.2
    · exact he.2.1
    · exact he.2.2
  have h (a : Fin 4) := hc (rotate a u) (rotate a v)
    (Prod.ext hm (congrArg (Equiv.prodCongr (cycle a) (Equiv.refl Z)) hq))
    (Prod.ext (congrArg₂ F.helper hw (congrArg (Equiv.prodCongr (cycle a) (Equiv.refl Z)) hq)) (er a))
  have hp : mask u.1.2.1 u.1.2.2 = mask v.1.2.1 v.1.2.2 := congrArg Prod.fst (h 0).2
  rw [hw] at hp
  refine Prod.ext (Prod.ext ?_ (Prod.ext (mask_right hp) hw)) hq
  refine four_reads _ _ u.2.1 (fun a => F.pos (F.labels (rotate a u))) fun a => ?_
  have hl : F.labels (rotate a u) = F.labels (rotate a v) := congrArg Prod.fst (h a).1
  rw [hl, hq]
  have ha := congrArg (fun p => p.2.1) (h a).2
  change read (F.pos (F.labels (rotate a u))) (cycle a u.2.1) u.1.1 =
    read (F.pos (F.labels (rotate a v))) (cycle a v.2.1) v.1.1 at ha
  rwa [hl, hq] at ha

variable [Fintype Z] [Nonempty Z] [Fintype E]

theorem sample_width :
    width (Sample N m w J Z) = 3 * (Size N m w J : ℝ) + width (Query N Z) := by
  rw [width_prod, data_width]

omit [Nonempty Z] in
theorem H_repairs : H F.repairs ≤ 4 * H F.repair := by
  have h (a : Fin 4) : H (fun u => F.repair (rotate a u)) ≤ H F.repair :=
    (H_equiv (rotate a) F.repair).le
  exact (joint_le (joint_le (h 0) (h 1)) (joint_le (h 2) (h 3))).trans_eq (by ring)

def xm (t : Data N m w J) := (t.1, F.first t.1 t.2.1)

variable [Fintype I]

/-- Recovering the XOR costs a full mask: the second encoder is simulated
from `X,W` alone. This argument would not apply to pooled encoders. -/
theorem xor_budget (hc : F.Correct) :
    condH (fun t : Data N m w J => t.2.1) F.xm ≤ H F.repair := by
  let X (u : Sample N m w J Z) := F.xm u.1
  let W (u : Sample N m w J Z) := u.1.2.2
  let Q (u : Sample N m w J Z) := u.2
  have h := H_inj (pair F.repair (pair X (pair W Q))) (by
    intro u v he
    obtain ⟨he, hx, hw, hq⟩ := (show F.repair u = F.repair v ∧ X u = X v ∧ W u = W v ∧
      Q u = Q v by simpa only [pair, Prod.mk.injEq] using he)
    obtain ⟨hx, hm⟩ := Prod.mk.inj hx
    change u.1.2.2 = v.1.2.2 at hw
    have hp : mask u.1.2.1 u.1.2.2 = mask v.1.2.1 v.1.2.2 :=
      congrArg Prod.fst (hc u v (Prod.ext (Prod.ext hm (congrArg₂ F.second hx hw)) hq)
        (Prod.ext (congrArg₂ F.helper hw hq) he)).2
    rw [hw] at hp
    exact Prod.ext (Prod.ext hx (Prod.ext (mask_right hp) hw)) hq)
  have hh := h.trans (joint_le le_rfl (joint_le (H_fst F.xm).le (joint_le (Hwidth W) (Hwidth Q))))
  rw [sample_width, width_tape] at hh
  let xy (t : Data N m w J) := (t.1, t.2.1)
  have hl := (H_le_of_factors (pair (fun t : Data N m w J => t.2.1) F.xm) xy (by
    intro i j he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext h₂ (Prod.ext h₁ (congrArg₂ F.first h₁ h₂)))).trans (Hwidth xy)
  rw [width_prod, width_tape] at hl
  change H (pair _ F.xm) - H F.xm ≤ _
  linarith only [hl, hh]

omit [Fintype Z] [Nonempty Z] [Fintype I] [Fintype E] in
theorem neg_determined (u v : Sample N m w J Z)
    (hc : F.ctrl u = F.ctrl v) (hd : F.D u = F.D v) :
    ∀ k ∈ F.negSet v, u.1.2.2 k = v.1.2.2 k := by
  obtain ⟨hl, hr⟩ := Prod.mk.inj hc
  unfold D at hd
  rw [hl, hr] at hd
  exact (read_eq_iff _ _ _ _).mp hd

omit [Fintype E] [Fintype I] in
theorem H_missing :
    H (pair (fun u : Sample N m w J Z => u.1.2.2) (pair F.ctrl F.context)) ≤
      (Size N m w J : ℝ) - Len N m w J + H (pair F.ctrl F.context) := by
  have h := add_bits (fun u : Sample N m w J Z => u.1.2.2) (pair F.ctrl F.context)
    (fun i => (F.negSet i)ᶜ) (fun u => u.1.2.2) (by
      intro i j k hj hk he
      funext v
      by_cases hv : v ∈ F.negSet i
      · exact (F.neg_determined j i (congrArg Prod.fst hj) (congrArg (fun p => p.2.1) hj) v hv).trans
          (F.neg_determined k i (congrArg Prod.fst hk) (congrArg (fun p => p.2.1) hk) v hv).symm
      exact he _ (mem_compl.mpr hv))
  have hs (i) : ((F.negSet i)ᶜ.card : ℝ) = (Size N m w J : ℝ) - Len N m w J := by
    rw [card_compl, Nat.cast_sub (card_le_univ _), negSet, card_positions]
  simpa only [hs, Fintype.expect_const] using h

variable [Fintype K] [Fintype L] [Fintype B]

/-- No sign condition on the excess of the two main alphabets over two
full tables. Their cost enters only through the sum with the helper. -/
theorem residual (hc : F.Correct)
    (hs : width I + width K + width L ≤
      2 * (Size N m w J : ℝ) + Len N m w J + 4 * N)
    (hv : H F.ctrl ≤ 3 * (N : ℝ)) (he : H F.repair ≤ 2 * (N : ℝ)) :
    condH F.ext F.context ≤ 17 * (N : ℝ) := by
  have lo := H_inj (pair F.repairs (pair (fun u => u.1.2.2) (pair F.ctrl F.context))) (by
    intro u v h
    exact F.cyclic_decode hc u v (congrArg (fun p => p.2.2.2.2) h)
      (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h))
  have low := lo.trans (joint_le F.H_repairs (F.H_missing.trans (add_le_add le_rfl
    (joint_le hv le_rfl))))
  rw [sample_width] at low
  have hu := H_le_of_factors (pair F.ext F.context) (pair F.ext F.side) (by
    intro u v h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext hx (Prod.ext (congrArg (fun p => p.2.2) (hc u v hy hx).2) hy))
  have hi := hu.trans (joint_le (joint_le (Hwidth F.msg) he)
    (joint_le (joint_le (Hwidth fun u : Sample N m w J Z => (F.main u.1).1)
      (Hwidth fun u : Sample N m w J Z => (F.main u.1).2))
      (Hwidth fun u : Sample N m w J Z => u.2)))
  change H (pair F.ext F.context) - H F.context ≤ _
  linarith only [hs, hi, low, he]

abbrev trial (f : Data N m w J → Query N Z) (i : Data N m w J) := (i, f i)

variable (f g : Data N m w J → Query N Z)

def start (i : Data N m w J) :=
  (F.ext (trial f i), F.side (trial f i), g i, F.ctrl (trial g i))

def mid (i : Data N m w J) := (F.D (trial g i), F.start f g i)
def full (i : Data N m w J) := (F.ext (trial g i), F.mid f g i)

section
omit [Fintype Z] [Nonempty Z] [Fintype E] [Fintype I] [Fintype K] [Fintype L] [Fintype B]

theorem mid_context (i j : Data N m w J) (h : F.mid f g i = F.mid f g j) :
    F.context (trial g i) = F.context (trial g j) :=
  Prod.ext (Prod.mk.inj h).1
    (Prod.ext (congrArg (fun p => p.2.2.1.1) h) (congrArg (fun p => p.2.2.2.1) h))

theorem start_D (hc : F.Correct) (i j : Data N m w J) (h : F.start f g i = F.start f g j) :
    ∀ v ∈ F.negSet (trial f j), i.2.2 v = j.2.2 v := by
  have he := hc (trial f i) (trial f j) (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)
  exact F.neg_determined _ _ he.1 (congrArg (fun p => p.2.2) he.2)

theorem add_second_D (hc : F.Correct) :
    H (F.mid f g) ≤
      (𝔼 i, ((F.negSet (trial f i) ∪ F.negSet (trial g i)).card : ℝ)) -
      Len N m w J + H (F.start f g) := by
  let S (i : Data N m w J) := F.negSet (trial g i) \ F.negSet (trial f i)
  have hh := add_bits (F.D ∘ trial g) (F.start f g) S (fun i => i.2.2) (by
    intro i j k hj hk he
    have hjc : F.ctrl (trial g j) = F.ctrl (trial g i) := congrArg (fun p => p.2.2.2) hj
    have hkc : F.ctrl (trial g k) = F.ctrl (trial g i) := congrArg (fun p => p.2.2.2) hk
    obtain ⟨hj₁, hj₂⟩ := Prod.mk.inj hjc
    obtain ⟨hk₁, hk₂⟩ := Prod.mk.inj hkc
    simp only [Function.comp_apply, D, hj₁, hj₂, hk₁, hk₂, read_eq_iff]
    intro v hv
    by_cases hm : v ∈ F.negSet (trial f i)
    · exact (F.start_D f g hc _ _ hj v hm).trans (F.start_D f g hc _ _ hk v hm).symm
    exact he v (mem_sdiff.mpr ⟨hv, hm⟩))
  have he (i) : ((S i).card : ℝ) =
      ((F.negSet (trial f i) ∪ F.negSet (trial g i)).card : ℝ) - Len N m w J := by
    have hs := subset_union_left (s₁ := F.negSet (trial f i)) (s₂ := F.negSet (trial g i))
    rw [show S i = _ from (union_sdiff_left (F.negSet (trial f i)) (F.negSet (trial g i))).symm,
      card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
    dsimp only [negSet, Len]
    rw [card_positions]
  simp only [he, expect_sub_distrib, Fintype.expect_const] at hh
  exact hh

theorem full_decodes (hc : F.Correct) (i j : Data N m w J) (h : F.full f g i = F.full f g j) :
    F.main i = F.main j ∧ mask i.2.1 i.2.2 = mask j.2.1 j.2.2 ∧
      ∀ v ∈ F.posSet (trial f j) ∪ F.posSet (trial g j), i.1 v = j.1 v := by
  have hf : F.side (trial f i) = F.side (trial f j) := congrArg (fun p => p.2.2.2.1) h
  have hg : F.side (trial g i) = F.side (trial g j) :=
    congrArg Prod.snd (F.mid_context f g _ _ (congrArg Prod.snd h))
  have aux (p : Data N m w J → Query N Z)
      (hs : F.side (trial p i) = F.side (trial p j))
      (hx : F.ext (trial p i) = F.ext (trial p j)) :
      ∀ v ∈ F.posSet (trial p j), i.1 v = j.1 v := by
    have hd := hc _ _ hs hx
    have ha : F.A (trial p i) = F.A (trial p j) := congrArg (fun x => x.2.1) hd.2
    have hl : F.labels (trial p i) = F.labels (trial p j) := congrArg Prod.fst hd.1
    have hr : (trial p i).2 = (trial p j).2 := (Prod.mk.inj hs).2
    unfold A at ha
    rw [hl, hr] at ha
    exact (read_eq_iff _ _ _ _).mp ha
  have hex : F.ext (trial f i) = F.ext (trial f j) := congrArg (fun p => p.2.2.1) h
  refine ⟨congrArg Prod.fst hf, congrArg Prod.fst (hc _ _ hf hex).2, fun v hv => ?_⟩
  exact (mem_union.mp hv).elim (aux f hf hex v) (aux g hg (congrArg Prod.fst h) v)

theorem add_X (hc : F.Correct) :
    H (pair Prod.fst (F.full f g)) ≤ (Size N m w J : ℝ) -
      (𝔼 i, ((F.posSet (trial f i) ∪ F.posSet (trial g i)).card : ℝ)) + H (F.full f g) := by
  let S (i : Data N m w J) := F.posSet (trial f i) ∪ F.posSet (trial g i)
  have hh := add_bits Prod.fst (F.full f g) (fun i => (S i)ᶜ) Prod.fst (by
    intro i j k hj hk he
    funext v
    by_cases hv : v ∈ S i
    · exact ((F.full_decodes f g hc j i hj).2.2 v hv).trans
        ((F.full_decodes f g hc k i hk).2.2 v hv).symm
    exact he v (mem_compl.mpr hv))
  simp only [card_compl, Nat.cast_sub (card_le_univ _), expect_sub_distrib, Fintype.expect_const] at hh
  exact hh

end

omit [Fintype K] [Fintype L] [Fintype B] in
theorem finish (hc : F.Correct) :
    3 * (Size N m w J : ℝ) ≤ H F.repair + H (pair Prod.fst (F.full f g)) := by
  let Y (t : Data N m w J) := t.2.1
  let G := pair Prod.fst (F.full f g)
  have hi := H_inj (pair Y G) (by
    intro i j h
    obtain ⟨hy,hx,hfull⟩ := (show i.2.1 = j.2.1 ∧ i.1 = j.1 ∧ F.full f g i = F.full f g j by
      simpa only [G, Y, pair, Prod.mk.injEq] using h)
    have hp := (F.full_decodes f g hc i j hfull).2.1
    rw [hy] at hp
    exact Prod.ext hx (Prod.ext hy (mask_left hp)))
  rw [data_width] at hi
  have ha := add_price Y F.xm id G (by
    intro i j h
    exact Prod.ext (Prod.mk.inj h).1
      (congrArg Prod.fst (F.full_decodes f g hc i j (congrArg Prod.snd h)).1))
  rw [show (𝔼 i, price Y F.xm (id i)) = condH Y F.xm from (condH_eq Y F.xm).symm] at ha
  exact hi.trans (ha.trans (add_le_add (F.xor_budget hc) le_rfl))

set_option maxHeartbeats 1200000 in
theorem signed_excess_cancellation (hc : F.Correct)
    (hs : width I + width K + width L ≤ 2 * (Size N m w J : ℝ) + Len N m w J + 4 * N)
    (hq : width (Query N Z) ≤ 3 * (N : ℝ)) (hv : width (B × Word N) ≤ 3 * (N : ℝ))
    (he : H F.repair ≤ 2 * (N : ℝ)) :
    (𝔼 i, F.diff i (f i) (g i)) ≤
      (𝔼 i, price F.repair (fun _ => ()) (trial f i)) +
      (𝔼 i, price F.ext F.context (trial g i)) + 15 * (N : ℝ) := by
  let G := pair (F.msg ∘ trial f) (pair (F.side ∘ trial f) (pair g (F.ctrl ∘ trial g)))
  have hG : H G ≤ width L + (width I + width K + 3 * N + (3 * N + 3 * N)) :=
    joint_le (Hwidth _) (joint_le
      (joint_le (joint_le (Hwidth fun i : Data N m w J => (F.main i).1)
        (Hwidth fun i : Data N m w J => (F.main i).2)) ((Hwidth f).trans hq))
      (joint_le ((Hwidth g).trans hq) ((Hwidth _).trans hv)))
  have ha := add_price F.repair (fun _ => ()) (trial f) G (fun _ _ _ => rfl)
  have hstart := (H_le_of_factors (F.start f g) (pair (F.repair ∘ trial f) G) (by
    intro i j h
    exact Prod.ext (Prod.ext (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h))
      (congrArg (fun p => p.2.2) h))).trans (ha.trans (add_le_add le_rfl hG))
  have hmid := (F.add_second_D f g hc).trans (add_le_add le_rfl hstart)
  have hfull := (add_price F.ext F.context (trial g) (F.mid f g)
    (F.mid_context f g)).trans (add_le_add le_rfl hmid)
  have hend := (F.finish f g hc).trans (add_le_add he
    ((F.add_X f g hc).trans (add_le_add le_rfl hfull)))
  simp only [diff, expect_sub_distrib]
  dsimp only [trial] at hend ⊢
  linarith only [hs, hend]

theorem comparison (hc : F.Correct)
    (hs : width I + width K + width L ≤ 2 * (Size N m w J : ℝ) + Len N m w J + 4 * N)
    (hq : width (Query N Z) ≤ 3 * (N : ℝ)) (hv : width (B × Word N) ≤ 3 * (N : ℝ))
    (he : H F.repair ≤ 2 * (N : ℝ)) :
    ∃ (t : Data N m w J) (b : Query N Z → ℝ),
      (𝔼 q, b q) ≤ 27 * (N : ℝ) ∧ ∀ q r, F.diff t q r ≤ b q + b r := by
  have h₁ : (𝔼 u, price F.repair (fun _ => ()) u) ≤ 2 * (N : ℝ) :=
    (condH_eq F.repair (fun _ => ())).symm.trans_le ((condH_const _ _).trans_le he)
  have h₂ := F.residual hc hs ((Hwidth _).trans hv) he
  obtain ⟨t,b,hb,hd⟩ := freeze F.diff (price F.repair (fun _ => ())) (price F.ext F.context)
    _ _ (15 * N) (price_nonneg _ _) (price_nonneg _ _) h₁
    ((condH_eq F.ext F.context).symm.trans_le h₂)
    (fun f g => F.signed_excess_cancellation f g hc hs hq hv he)
  exact ⟨t,b,by linarith only [hb, Nat.cast_nonneg (α := ℝ) N],hd⟩

end Experiment

#print axioms four_reads
#print axioms Experiment.xor_budget
#print axioms Experiment.residual
#print axioms Experiment.signed_excess_cancellation
#print axioms Experiment.comparison

end ExtraChannels.SC3
end
