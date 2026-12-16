module

public import IC.FourColor
public import Relay.BudgetAndCoupling

/-!
# Fixed matching from the two source-probe comparisons

Only the challenge and selector are random here. The tape has already been
fixed. First use independent challenges at all-changed selectors, then change
the unused selectors. The final derangement is performed at common labels.
-/

@[expose] public section
noncomputable section
namespace ExtraChannels.SC3.Round

open Finset Relay.Budget
open IC.FourColor (transition transition_sum transition_col_sum transition_pos_iff
  transition_nonneg four_color_ports)
open scoped BigOperators Classical

variable {N m w J : ℕ} {Z : Type} [Fintype Z] [Nonempty Z]

abbrev Q (N : ℕ) (Z : Type) := Word N × Z
abbrev Perm4 := Equiv.Perm (Fin 4)
abbrev dist (x y : Word N) := (hammingDist x y : ℝ)
def pred (i : Fin N → Fin N) (σ : Fin N → Perm4) (x : Word N) : Word N :=
  fun j => σ j (x (i j))

theorem dist_sum (x y : Word N) :
    dist x y = ∑ j, if x j = y j then (0 : ℝ) else 1 := by
  simp only [dist, hamming_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

theorem dist_tri (x y z : Word N) : dist x z ≤ dist x y + dist y z := by
  exact_mod_cast hammingDist_triangle x y z

theorem same_sum (x y : Word N) :
    (∑ j, if x j = y j then (1 : ℝ) else 0) = N - dist x y := by
  rw [eq_sub_iff_add_eq, dist_sum, ← sum_add_distrib]
  convert sum_congr (s₁ := univ) (s₂ := univ) (g := fun _ : Fin N => (1 : ℝ)) rfl
    (f := fun j => (if x j = y j then (1 : ℝ) else 0) + if x j = y j then 0 else 1)
    (by intro j _; split <;> simp) using 1
  simp

theorem change_all {x y : Word N} (h : 0 < transition x y) : dist x y = N := by
  simp [dist_sum, (transition_pos_iff x y).mp h]

def coarse (m w : ℕ) (R : Q N Z → Word N) (b : Q N Z → ℝ) : Prop :=
  ∀ x y, (m : ℝ) * dist x.1 y.1 ≤ m * dist (R x) (R y) + w * (N : ℝ) + b x + b y

theorem transition_average (b : Word N → ℝ) (c : Word N → Word N → ℝ) (k : ℝ)
    (h : ∀ x y, 0 < transition x y → (m : ℝ) * c x y ≤ k + b x + b y) :
    (m : ℝ) * (𝔼 x, ∑ y, transition x y * c x y) ≤ k + 2 * 𝔼 x, b x := by
  have hr (x) : (m : ℝ) * ∑ y, transition x y * c x y ≤
      k + b x + ∑ y, transition x y * b y := by
    rw [mul_sum]
    calc
      _ ≤ ∑ y, transition x y * (k + b x + b y) := by
        refine sum_le_sum fun y _ => ?_
        rw [mul_left_comm]
        rcases (transition_nonneg x y).eq_or_lt with he | he
        · simp [← he]
        exact mul_le_mul_of_nonneg_left (h x y he) he.le
      _ = _ := by rw [show (fun y => transition x y * (k + b x + b y)) =
          fun y => transition x y * (k + b x) + transition x y * b y by funext; ring,
          sum_add_distrib, ← sum_mul, transition_sum, one_mul]
  have hcol : (𝔼 x, ∑ y, transition x y * b y) = 𝔼 y, b y := by
    rw [Fintype.expect_eq_sum_div_card, sum_comm, Fintype.expect_eq_sum_div_card]
    simp only [← sum_mul, transition_col_sum, one_mul]
  rw [mul_expect]
  refine (expect_le_expect fun i _ => hr i).trans_eq ?_
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, hcol]
  ring

def draw (x : Word N) (q : Q N Z) : ℝ :=
  if q.1 = x then (Fintype.card Z : ℝ)⁻¹ else 0

omit [Nonempty Z] in
theorem draw_mean (x : Word N) (f : Q N Z → ℝ) :
    (∑ u, draw x u * f u) = 𝔼 z, f (x,z) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp [draw, ite_mul, ← mul_sum]

theorem draw_sum (x : Word N) : ∑ u : Q N Z, draw x u = 1 := by
  simpa using draw_mean x (fun _ : Q N Z => 1)

omit [Nonempty Z] in
theorem draw_pair (x y : Word N) (f : Q N Z → Q N Z → ℝ) :
    (∑ u, ∑ v, draw x u * draw y v * f u v) = 𝔼 z, 𝔼 z', f (x,z) (y,z') := by
  simp_rw [mul_assoc, ← mul_sum, draw_mean]

theorem initial_prediction (hN : 0 < N) (hm : 0 < m) (R : Q N Z → Word N) (b : Q N Z → ℝ)
    (hc : coarse m w R b) {ρ : ℝ}
    (hb : (w : ℝ) * N + 2 * (𝔼 q, b q) ≤ m * (ρ * N)) :
    ∃ (i : Fin N → Fin N) (σ : Fin N → Perm4),
      (𝔼 q, dist (R q) (pred i σ q.1)) ≤ 2 ^ 32 * Real.sqrt ρ * N := by
  let equiv (x y : Word N) (z z' : Z) j : ℝ :=
    if R (x,z) j = R (y,z') j then 1 else 0
  let c (x y : Word N) := 𝔼 z, 𝔼 z', ∑ j, equiv x y z z' j
  have hc' (x y : Word N) (hxy : 0 < transition x y) :
      (m : ℝ) * c x y ≤ w * (N : ℝ) + (𝔼 z, b (x,z)) + (𝔼 z', b (y,z')) := by
    have h (z z' : Z) : (m : ℝ) * (∑ j, equiv x y z z' j) ≤
        w * (N : ℝ) + b (x,z) + b (y,z') := by
      have he := hc (x,z) (y,z')
      dsimp only at he
      rw [change_all hxy] at he
      unfold equiv
      rw [same_sum]
      linarith only [he]
    have ha := expect_le_expect (s := univ) fun z _ =>
      expect_le_expect (s := univ) fun z' _ => h z z'
    simpa only [c, expect_add_distrib, Fintype.expect_const, ← mul_expect] using ha
  have ha := transition_average (fun x => 𝔼 z, b (x,z)) c (w * (N : ℝ)) hc'
  have hsum : (𝔼 x, ∑ y, transition x y * c x y) ≤ ρ * N := by
    rw [← univ_product_univ, expect_product] at hb
    exact le_of_mul_le_mul_left (ha.trans hb) (by positivity : (0 : ℝ) < m)
  have h0 (x : Word N) (u : Q N Z) : 0 ≤ draw x u := by unfold draw; split <;> positivity
  have hp : (∑ j, 𝔼 x, ∑ y, transition x y *
      ∑ u, ∑ v, draw x u * draw y v * (if R u j = R v j then 1 else 0)) ≤ ρ * N := by
    rw [← expect_sum_comm]
    refine le_trans (le_of_eq ?_) hsum
    refine expect_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    congr 1
    simp_rw [draw_pair x y (fun u v => if R u _ = R v _ then 1 else 0)]
    simp only [c, equiv, expect_sum_comm]
  obtain ⟨i, σ, h⟩ := four_color_ports hN draw h0 draw_sum R hp
  refine ⟨i, σ, le_trans (le_of_eq ?_) h⟩
  conv_lhs => rw [← univ_product_univ, expect_product]
  simp only [draw_mean]
  simp only [dist_sum, pred, expect_sum_comm]
  rfl

theorem complete_map (i : Fin N → Fin N) :
    ∃ π : Equiv.Perm (Fin N), #{j | π j ≠ i j} ≤ #(univ \ univ.image i) := by
  let S := univ.image i
  have h (x : S) : ∃ j, i j = x.val := by
    obtain ⟨j, _, he⟩ := mem_image.mp x.property
    exact ⟨j, he⟩
  choose rep hrep using h
  have hir : Function.Injective rep := fun a b he => Subtype.ext
    ((hrep a).symm.trans ((congrArg i he).trans (hrep b)))
  let e := Equiv.ofInjective rep hir
  let π : Equiv.Perm (Fin N) := e.extendSubtype
  have yes (x : S) : π x = rep x := Equiv.extendSubtype_apply_of_mem e x x.property
  refine ⟨π.symm, ?_⟩
  have sub : univ.filter (fun j => π.symm j ≠ i j) ⊆
      (univ.image fun x : S => rep x)ᶜ := by
    intro j hj
    apply mem_compl.mpr
    rintro he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2 (by rw [← yes, Equiv.symm_apply_apply, yes, hrep])
  refine (card_le_card sub).trans_eq ?_
  rw [card_compl, card_image_of_injective _ hir, card_univ, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _), card_univ]

theorem bijection (hN : 0 < N) (hm : 0 < m) (R : Q N Z → Word N) (b : Q N Z → ℝ)
    (hc : coarse m w R b) {ρ τ : ℝ} (hr : ρ ≤ τ) (ht : 2 ^ 32 * Real.sqrt ρ ≤ τ)
    (hb : (w : ℝ) * N + 2 * (𝔼 q, b q) ≤ m * (ρ * N)) :
    ∃ (π : Equiv.Perm (Fin N)) (σ : Fin N → Perm4),
      (𝔼 q, dist (R q) (pred π σ q.1)) ≤ 4 * τ * N := by
  obtain ⟨i,σ,hi⟩ := initial_prediction hN hm R b hc hb
  have hi' := hi.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N))
  let S := univ.image i
  let missed := univ \ S
  let p (k : Fin N) := if k ∈ S then Equiv.refl (Fin 4) else matching 0
  let e : Equiv.Perm (Q N Z) := Equiv.prodCongr (Equiv.piCongrRight p) (Equiv.refl Z)
  have hd (q : Q N Z) : dist q.1 (e q).1 = missed.card := by
    have hf : univ.filter (fun j => q.1 j ≠ (e q).1 j) = missed := by
      ext j
      change j ∈ univ.filter (fun j => q.1 j ≠ p j (q.1 j)) ↔ _
      rw [mem_filter, mem_sdiff]
      by_cases hj : j ∈ S
      · simp [p, hj]
      simp [p, hj, matching, (mate_ne 0 (q.1 j)).symm]
    exact congrArg (fun s : Finset (Fin N) => (s.card : ℝ)) hf
  have hp (q : Q N Z) : pred i σ (e q).1 = pred i σ q.1 := by
    funext j
    change σ j (p (i j) (q.1 (i j))) = _
    simp [p, S, pred]
  let loss (q : Q N Z) := dist (R q) (pred i σ q.1)
  have hq (q : Q N Z) : (m : ℝ) * missed.card ≤
      (m : ℝ) * (loss q + loss (e q)) + w * (N : ℝ) + b q + b (e q) := by
    have h := hc q (e q)
    rw [hd] at h
    have htri : dist (R q) (R (e q)) ≤ loss q + loss (e q) := by
      unfold loss
      rw [hp, show dist (R (e q)) (pred i σ q.1) = dist (pred i σ q.1) (R (e q))
        from congrArg Nat.cast (hammingDist_comm _ _)]
      exact dist_tri ..
    exact h.trans (by gcongr)
  have hm' : (0 : ℝ) < m := by positivity
  have hmiss : (missed.card : ℝ) ≤ 3 * τ * N := by
    have hav := expect_le_expect (s := univ) (fun q _ => hq q)
    have he (g : Q N Z → ℝ) : (𝔼 q, g (e q)) = 𝔼 q, g q :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, he] at hav
    change (𝔼 q, loss q) ≤ _ at hi'
    apply le_of_mul_le_mul_left _ hm'
    linarith only [hav, hb, mul_le_mul_of_nonneg_left hi' hm'.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)) hm'.le]
  obtain ⟨π, hπ⟩ := complete_map i
  have hfix (q : Q N Z) : dist (R q) (pred π σ q.1) ≤ loss q + missed.card := by
    refine (dist_tri _ (pred i σ q.1) _).trans (add_le_add le_rfl (Nat.cast_le.mpr ?_))
    refine (card_le_card ?_).trans hπ
    exact fun j hj => mem_filter.mpr ⟨mem_univ _, fun he =>
      (mem_filter.mp hj).2 (by simp [pred, he])⟩
  refine ⟨π, σ, (expect_le_expect fun q _ => hfix q).trans ?_⟩
  rw [expect_add_distrib, Fintype.expect_const]
  change (𝔼 q, loss q) ≤ _ at hi'
  linarith only [hi', hmiss]

section Common
variable {U B : Type} [Fintype U] [Nonempty U]

omit [Nonempty U] in
theorem product_cost {Λ : U → B} {K : U → Word N → ℝ} (h : ProductKernel Λ K)
    (f : B → Word N → ℝ) :
    (𝔼 u, ∑ v, K u v * f (Λ u) v) = 𝔼 u, 𝔼 v, f (Λ u) v := by
  rw [expect_sum_comm, expect_comm (f := fun u v => f (Λ u) v),
    Fintype.expect_eq_sum_div_card (fun v => 𝔼 u, f (Λ u) v), sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [mul_comm (K _ v)]
  simpa only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    h.indep (fun l => f l v) v

/-- Minimize separately on each nonempty label fiber. The two minima
are evaluated at a word and its partner; both have the same uniform mean. -/
theorem common_labels {Λ : U → B} {K : U → Word N → ℝ} (hk : ProductKernel Λ K)
    (cost : U → Word N → ℝ) (bad : B → ℝ) (φ : B → Equiv.Perm (Word N))
    (h : ∀ u u' v, Λ u = Λ u' → bad (Λ u) ≤ cost u v + cost u' (φ (Λ u) v)) :
    (𝔼 u, bad (Λ u)) ≤ 2 * 𝔼 u, ∑ v, K u v * cost u v := by
  let S (l : B) := univ.filter fun u => Λ u = l
  have aux (l : B) (v : Word N) : ∃ i : U, l ∈ Set.range Λ →
      Λ i = l ∧ ∀ u, Λ u = l → cost i v ≤ cost u v := by
    by_cases hl : l ∈ Set.range Λ
    · obtain ⟨u,rfl⟩ := hl
      obtain ⟨i,hi,hmin⟩ := exists_min_image (S (Λ u)) (fun x => cost x v)
        (show (S (Λ u)).Nonempty from ⟨u,by simp [S]⟩)
      exact ⟨i, fun _ => ⟨(mem_filter.mp hi).2, fun x hx => hmin x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩⟩
    exact ⟨Classical.arbitrary _, fun h' => (hl h').elim⟩
  choose i hi using aux
  let f (l : B) (v : Word N) := cost (i l v) v
  have lower (u : U) : bad (Λ u) ≤ 2 * 𝔼 v, f (Λ u) v := by
    have he (v) : Λ (i (Λ u) v) = Λ u := (hi _ v ⟨u,rfl⟩).1
    have hp (v) : bad (Λ u) ≤ f (Λ u) v + f (Λ u) (φ (Λ u) v) := by
      have hb := h _ _ v ((he v).trans (he (φ (Λ u) v)).symm)
      rw [he] at hb
      exact hb
    refine (le_expect univ_nonempty (fun v _ => hp v)).trans_eq ?_
    rw [expect_add_distrib, two_mul]
    exact congrArg (_ + ·) (Fintype.expect_equiv (φ (Λ u)) _ _ fun _ => rfl)
  refine (expect_le_expect fun u _ => lower u).trans ?_
  rw [← mul_expect, ← product_cost hk]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ((hi _ v ⟨u,rfl⟩).2 u rfl) (hk.nonneg u v)) (by norm_num)

end Common

def fine {B : Type} (m w : ℕ) (R : Q N Z → Word N) (b : Q N Z → ℝ)
    (Λ : Q N Z → B) (P D : B → Fin N → ℕ) : Prop :=
  ∀ x y, Λ x = Λ y →
    (∑ i, (d m w (P (Λ x) i) (x.1 i) (y.1 i) : ℝ)) ≤
      (∑ j, (d m w (D (Λ x) j) (R x j) (R y j) : ℝ)) + b x + b y

theorem charge_one (m w p r : ℕ) (hp : p ≤ w) (hr : r ≤ w)
    (σ : Perm4) (x y a a' v v' : Fin 4) (hn : v ≠ v')
    (hw : t w r (σ v) (σ v') + (if p = r then 0 else 1) ≤ t w p v v') :
    (if p = r then (0 : ℝ) else 1) + (d m w r a a' : ℝ) ≤
      (d m w p x y : ℝ) + ((m : ℝ) + 2 * w) *
        ((if x = v then (0 : ℝ) else 1) + if y = v' then 0 else 1) +
      (w : ℝ) * ((if a = σ x then (0 : ℝ) else 1) + if a' = σ y then 0 else 1) := by
  have hl : d m w p v v' ≤ d m w p x y +
      (m + w) * ((if x = v then 0 else 1) + if y = v' then 0 else 1) := by
    have hb := d_le (m := m) hp v v'
    by_cases he : x = v ∧ y = v'
    · rw [he.1, he.2]; simp
    have h₁ : 1 ≤ (if x = v then 0 else 1) + (if y = v' then 0 else 1) := by
      split_ifs <;> omega
    have hh := Nat.mul_le_mul_left (m + w) h₁
    rw [mul_one] at hh
    omega
  have hu : d m w r a a' ≤ m + t w r (σ v) (σ v') +
      w * ((if x = v then 0 else 1) + (if y = v' then 0 else 1) +
        ((if a = σ x then 0 else 1) + if a' = σ y then 0 else 1)) := by
    have hb := d_le (m := m) hr a a'
    by_cases he : x = v ∧ y = v' ∧ a = σ x ∧ a' = σ y
    · rcases he with ⟨rfl,rfl,rfl,rfl⟩
      simp [d, hn]
    have h₁ : 1 ≤ ((if x = v then 0 else 1) + (if y = v' then 0 else 1) +
        ((if a = σ x then 0 else 1) + if a' = σ y then 0 else 1)) := by
      split_ifs <;> omega
    have hh := Nat.mul_le_mul_left w h₁
    rw [mul_one] at hh
    omega
  have hs : m + t w r (σ v) (σ v') + (if p = r then 0 else 1) ≤ d m w p v v' := by
    simp only [d, ite_eq_right hn]
    omega
  have hc := Nat.cast_le (α := ℝ) |>.mpr (show d m w r a a' + (if p = r then 0 else 1) ≤
      d m w p x y + (m + w) * ((if x = v then 0 else 1) + if y = v' then 0 else 1) +
      w * ((if x = v then 0 else 1) + (if y = v' then 0 else 1) +
        ((if a = σ x then 0 else 1) + if a' = σ y then 0 else 1)) by omega)
  push_cast at hc
  linarith only [hc]

variable {B : Type}

theorem mismatch (R : Q N Z → Word N) (b : Q N Z → ℝ)
    (Λ : Q N Z → B) (P D : B → Fin N → ℕ)
    (hl : ∀ l i j, 0 < P l i ∧ 0 < D l j ∧ P l i + D l j < w)
    (hf : fine m w R b Λ P D) (π : Equiv.Perm (Fin N)) (σ : Fin N → Perm4)
    (K : Q N Z → Word N → ℝ) (hk : ProductKernel Λ K) :
    (𝔼 q, ∑ j, if P (Λ q) (π j) = D (Λ q) j then (0 : ℝ) else 1) ≤
      2 * ((𝔼 q, b q) + ((m : ℝ) + 2 * w) * (𝔼 q, ∑ v, K q v * dist q.1 v) +
        w * (𝔼 q, dist (R q) (pred π σ q.1))) := by
  choose φ _ hn hw using fun l j =>
    label_separation (hl l (π j) j).1 (hl l (π j) j).2.1 (hl l (π j) j).2.2 (σ j)
  let e (l : B) : Equiv.Perm (Word N) := Equiv.piCongrRight fun i => φ l (π.symm i)
  let cost (q : Q N Z) (v : Word N) := b q + ((m : ℝ) + 2 * w) * dist q.1 v +
    w * dist (R q) (pred π σ q.1)
  let bad (l : B) := ∑ j, if P l (π j) = D l j then (0 : ℝ) else 1
  have h (x y : Q N Z) (v : Word N) (hxy : Λ x = Λ y) :
      bad (Λ x) ≤ cost x v + cost y (e (Λ x) v) := by
    let v' := e (Λ x) v
    have hstep (j : Fin N) : v' (π j) = φ (Λ x) j (v (π j)) := by
      change φ (Λ x) (π.symm (π j)) _ = _
      rw [Equiv.symm_apply_apply]
    have hcharge (j : Fin N) := charge_one m w (P (Λ x) (π j)) (D (Λ x) j)
      (by have := hl (Λ x) (π j) j; omega) (by have := hl (Λ x) (π j) j; omega)
      (σ j) (x.1 (π j)) (y.1 (π j)) (R x j) (R y j) (v (π j)) (v' (π j))
      (by rw [hstep]; exact (hn _ _ _).symm) (by rw [hstep]; exact hw _ _ _)
    have hh := sum_le_sum (s := univ) fun j _ => hcharge j
    simp only [sum_add_distrib, ← mul_sum] at hh
    have re (f : Fin N → ℝ) : ∑ j, f (π j) = ∑ j, f j := Equiv.sum_comp π f
    rw [re (fun i => (d m w (P (Λ x) i) (x.1 i) (y.1 i) : ℝ)),
      re (fun i => if x.1 i = v i then (0 : ℝ) else 1),
      re (fun i => if y.1 i = v' i then (0 : ℝ) else 1)] at hh
    have hu := hf x y hxy
    change bad (Λ x) ≤ cost x v + cost y v'
    simp only [cost, bad, dist_sum, pred]
    linarith! only [hh, hu]
  refine (common_labels hk cost bad e h).trans_eq ?_
  have hc (q : Q N Z) : (∑ v, K q v * cost q v) =
      b q + ((m : ℝ) + 2 * w) * (∑ v, K q v * dist q.1 v) +
        w * dist (R q) (pred π σ q.1) := by
    simp only [cost, mul_add, sum_add_distrib, ← sum_mul, hk.row, one_mul]
    simp_rw [mul_left_comm (K q _) ((m : ℝ) + 2 * w), ← mul_sum]
  simp only [hc, expect_add_distrib, ← mul_expect]

theorem rounded (hN : 0 < N) (hm : 0 < m) (hJ : 0 < J) (R : Q N Z → Word N)
    (b : Q N Z → ℝ) (Λ : Q N Z → B) (P D : B → Fin N → ℕ)
    (hl : ∀ l i j, 0 < P l i ∧ 0 < D l j ∧ P l i + D l j < w)
    (hpair : ∀ q r, (unionSize m w J (P (Λ q)) (P (Λ r)) q.1 r.1 : ℝ) -
      (unionSize m w J (D (Λ q)) (D (Λ r)) (R q) (R r) : ℝ) ≤ b q + b r)
    {α ρ τ ζ : ℝ} (hb : (𝔼 q, b q) / J ≤ α * N / 2)
    (hr : ρ ≤ τ) (ht : 2 ^ 32 * Real.sqrt ρ ≤ τ) (hm' : (w : ℝ) + α ≤ m * ρ)
    (ht' : 8 * w * τ ≤ α) (hz : 2 * ((m : ℝ) + 2 * w) * ζ ≤ α)
    (K : Q N Z → Word N → ℝ) (hk : ProductKernel Λ K)
    (hk' : (𝔼 q, ∑ v, K q v * dist q.1 v) ≤ ζ * N) :
    ∃ π : Equiv.Perm (Fin N),
      (𝔼 q, ∑ j, if P (Λ q) (π j) = D (Λ q) j then (0 : ℝ) else 1) ≤ 3 * α * N := by
  let cost q := b q / J
  have hj : (0 : ℝ) < J := by positivity
  have hc : coarse m w R cost := by
    intro q r
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr
      (union_coarse m w J (P (Λ q)) (P (Λ r)) q.1 r.1).1
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr
      (union_coarse m w J (D (Λ q)) (D (Λ r)) (R q) (R r)).2
    push_cast at h₁ h₂
    unfold cost dist
    field_simp
    linarith only [h₁,h₂,hpair q r]
  have hf : fine m w R cost Λ P D := by
    intro q r h
    have ha := hpair q r
    have hp (i) : P (Λ q) i ≤ w := by have := hl (Λ q) i i; omega
    have hd (i) : D (Λ q) i ≤ w := by have := hl (Λ q) i i; omega
    rw [← h, union_fine m J _ hp, union_fine m J _ hd] at ha
    push_cast at ha
    unfold cost
    field_simp
    linarith only [ha]
  have hb' : (𝔼 q, cost q) ≤ α * N / 2 := by simpa only [cost, ← expect_div] using hb
  obtain ⟨π,σ,hp⟩ := bijection hN hm R cost hc hr ht
    (by linarith only [hb', mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg N)])
  refine ⟨π, (mismatch R cost Λ P D hl hf π σ K hk).trans ?_⟩
  linarith only [hb', mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hk' (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2 * w)]

#print axioms bijection
#print axioms mismatch
#print axioms rounded

end ExtraChannels.SC3.Round
end
