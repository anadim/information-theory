module

public import ExtraChannels.ZInterference

/-!
# Positive one-sided channels: vanishing average error only

Apply a small independent dyadic reset to each output. To avoid any dependence
on the (unknown) witness length, thin the two deterministic codebooks at the
actual block length. A soft list score gives a dimension-independent loss of
three bits per user. The deterministic fixed-error theorem absorbs this loss.
-/

@[expose] public section

open IC Finset
open scoped Classical BigOperators
noncomputable section

namespace ExtraChannels

/-- Full support and a common dyadic denominator, with independent output
laws given the inputs. The first law has no second-input argument. -/
def PositiveDyadicZIC (N : RatDMIC2) : Prop :=
  (∃ k : ℕ, ∀ x y u v, (N.trans x y u v).2 + 1 = 2 ^ k) ∧
  ∃ (p : Fin N.a1 → Fin N.b1 → ℝ) (q : Fin N.a1 → Fin N.a2 → Fin N.b2 → ℝ),
    (∀ x, ∑ u, p x u = 1) ∧ (∀ x y, ∑ v, q x y v = 1) ∧
    ∀ x y u v, 0 < p x u ∧ 0 < q x y v ∧
      probVal (N.trans x y u v) = p x u * q x y v

namespace ZIC.Smoothing

variable {b n M K : ℕ}

def den (b : ℕ) := 2 ^ (b + b)
def num (b a c : ℕ) := (if a = c then den b - b else 0) + 1
def p (a c : Fin b) : ℝ := (num b a c : ℝ) / den b

lemma den_bound (b : ℕ) : b ^ 2 ≤ den b := by
  rw [den, pow_add, ← sq]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma den_pos (b : ℕ) : 0 < den b := Nat.two_pow_pos _

lemma p_pos (a c : Fin b) : 0 < p a c :=
  div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (den_pos _))

lemma p_sum (a : Fin b) : ∑ c, p a c = 1 := by
  have h : b ≤ den b := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans (den_bound b)
  have hd : (den b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (den_pos _).ne'
  simp only [p, num, ← sum_div, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    Fin.val_inj, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub h, sub_add_cancel, div_self hd]

def entry (b d a c u v : ℕ) : ℕ × ℕ :=
  (num b a u * num d c v, den b * den d - 1)

lemma entry_val {d : ℕ} (a u : Fin b) (c v : Fin d) :
    probVal (entry b d a c u v) = p a u * p c v := by
  have hd : (den b * den d - 1).succ = den b * den d :=
    Nat.sub_add_cancel (Nat.mul_pos (den_pos b) (den_pos d))
  simp only [entry, probVal, ← Nat.cast_succ, hd, Nat.cast_mul, p,
    div_mul_div_comm]

def smooth (W : DetIC2) : RatDMIC2 where
  a1 := W.a1
  a2 := W.a2
  b1 := W.b1
  b2 := W.b2
  a1_pos := W.a1_pos
  a2_pos := W.a2_pos
  b1_pos := W.b1_pos
  b2_pos := W.b2_pos
  trans x y u v := entry W.b1 W.b2 (W.f1 x y) (W.f2 x y) u v
  sum_one x y := by simp only [entry_val, ← mul_sum, p_sum, mul_one]

theorem positive {W : DetIC2} (h : PureZIC W) : PositiveDyadicZIC (smooth W) := by
  refine ⟨⟨(W.b1 + W.b1) + (W.b2 + W.b2), fun _ _ _ _ => ?_⟩,
    fun x => p (W.f1 x ⟨0, W.a2_pos⟩), fun x y => p (W.f2 x y),
    fun _ => p_sum _, fun _ _ => p_sum _, fun x y u v => ⟨p_pos .., p_pos .., ?_⟩⟩
  · exact (Nat.sub_add_cancel (Nat.mul_pos (den_pos W.b1) (den_pos W.b2))).trans
      (pow_add 2 _ _).symm
  · exact (entry_val (W.f1 x y) u (W.f2 x y) v).trans
      (congrArg (fun a => p a u * p (W.f2 x y) v) (h x y _))

section Printer

open Primrec

lemma pr_den : Primrec den :=
  IC.Probe.primrec_nat_pow.comp (const 2) (nat_add.comp Primrec.id Primrec.id)

lemma pr_num {A : Type} [Primcodable A] {b a c : A → ℕ}
    (hb : Primrec b) (ha : Primrec a) (hc : Primrec c) :
    Primrec fun i => num (b i) (a i) (c i) :=
  succ.comp (Primrec.ite (Primrec.eq.comp ha hc)
    (nat_sub.comp (pr_den.comp hb) hb) (const 0))

theorem primrec_smooth : Primrec smooth := by
  rw [RatDMIC2.primrec_iff]
  let row (W : DetIC2) (i : ℕ) :=
    let r := i / (W.b1 * W.b2)
    let c := i % (W.b1 * W.b2)
    let z := (W.lookup (r / W.a2, r % W.a2)).getD (0, 0)
    entry W.b1 W.b2 z.1 z.2 (c / W.b2) (c % W.b2)
  have hb := DetIC2.primrec_b1
  have hd := DetIC2.primrec_b2
  have hlen := nat_mul.comp (nat_mul.comp DetIC2.primrec_a1 DetIC2.primrec_a2)
    (nat_mul.comp hb hd)
  have hrow : Primrec₂ row := by
    have hW : Primrec (fun i : DetIC2 × ℕ => i.1) := Primrec.fst
    have h := (nat_mul.comp hb hd).comp hW
    have hr := nat_div.comp Primrec.snd h
    have hc := nat_mod.comp Primrec.snd h
    have ha := DetIC2.primrec_a2.comp hW
    have hz := option_getD.comp (DetIC2.primrec₂_lookup.comp hW
      ((nat_div.comp hr ha).pair (nat_mod.comp hr ha))) (const (0, 0))
    have h1 := hb.comp hW
    have h2 := hd.comp hW
    exact ((nat_mul.comp (pr_num h1 (Primrec.fst.comp hz) (nat_div.comp hc h2))
      (pr_num h2 (Primrec.snd.comp hz) (nat_mod.comp hc h2))).pair
        (nat_sub.comp (nat_mul.comp (pr_den.comp h1) (pr_den.comp h2)) (const 1))).to₂
  refine (DetIC2.primrec_dims.pair (list_map (list_range.comp hlen) hrow)).of_eq fun W =>
    Prod.ext rfl ?_
  apply List.ext_getElem
  · simp [RatDMIC2.toRaw, smooth]
  · intro i _ hi
    let k : Fin (W.a1 * W.a2 * (W.b1 * W.b2)) := ⟨i, by simpa [RatDMIC2.toRaw, smooth] using hi⟩
    let rc := finProdFinEquiv.symm k
    let x := finProdFinEquiv.symm rc.1
    let y := finProdFinEquiv.symm rc.2
    simp only [RatDMIC2.toRaw, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change entry W.b1 W.b2 ((W.lookup (x.1.val, x.2.val)).getD (0, 0)).1
      ((W.lookup (x.1.val, x.2.val)).getD (0, 0)).2 y.1 y.2 = _
    rw [DetIC2.lookup_fin]
    rfl

end Printer

abbrev Seq (n b : ℕ) := Fin n → Fin b

def mass (x y : Seq n b) := ∏ t, p (x t) (y t)

lemma mass_pos (x y : Seq n b) : 0 < mass x y := prod_pos fun _ _ => p_pos ..

lemma mass_sum (x : Seq n b) : ∑ y, mass x y = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun t y => p (x t) y)]
  simp [p_sum]

def hit (d : Seq n b → Fin M) (x : Seq n b) (i : Fin M) :=
  ∑ y, if d y = i then mass x y else 0

lemma hit_le (d : Seq n b → Fin M) (x : Seq n b) (i : Fin M) : hit d x i ≤ 1 := by
  rw [← mass_sum x]
  exact sum_le_sum fun y _ => by split <;> first | exact le_rfl | exact (mass_pos x y).le

variable {W : DetIC2} {M₁ M₂ : ℕ}

def out₁ (C : DMICCode (smooth W) n M₁ M₂) (i : Fin M₁) (j : Fin M₂) :=
  fun t => W.f1 (C.enc1 i t) (C.enc2 j t)

def out₂ (C : DMICCode (smooth W) n M₁ M₂) (i : Fin M₁) (j : Fin M₂) :=
  fun t => W.f2 (C.enc1 i t) (C.enc2 j t)

lemma error_formula (C : DMICCode (smooth W) n M₁ M₂) :
    C.avgJointError = 1 - 𝔼 i, 𝔼 j,
      hit C.dec1 (out₁ C i j) i * hit C.dec2 (out₂ C i j) j := by
  have h (i : Fin M₁) (j : Fin M₂) (y : Seq n (smooth W).b1) (z : Seq n (smooth W).b2) :
      DMICCode.probOut (N := smooth W) (C.enc1 i) (C.enc2 j) y z =
        mass (out₁ C i j) y * mass (out₂ C i j) z := by
    unfold DMICCode.probOut mass
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun t _ =>
      entry_val (out₁ C i j t) (y t) (out₂ C i j t) (z t)
  simp only [DMICCode.avgJointError, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← sum_div, div_div, mul_comm (M₂ : ℝ) (M₁ : ℝ)]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold hit
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [h i j y z]
  by_cases he : C.dec1 y = i <;> by_cases hz : C.dec2 z = j <;> simp [he, hz]
  rfl

lemma det_error (C : ICCode W n M₁ M₂) :
    C.avgJointError = 1 - 𝔼 i, 𝔼 j, if C.Correct i j then (1 : ℝ) else 0 := by
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp C.M1_pos
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp C.M2_pos
  have he : C.avgJointError =
      𝔼 i : Fin M₁ × Fin M₂, if ¬C.Correct i.1 i.2 then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, ICCode.avgJointError, ICCode.errors, card_filter,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hi (i j) : (if ¬C.Correct i j then (1 : ℝ) else 0) =
      1 - (if C.Correct i j then 1 else 0) := by by_cases h : C.Correct i j <;> simp [h]
  rw [he, ← univ_product_univ, expect_product]
  simp only [hi, expect_sub_distrib, Fintype.expect_const]

section Converse

/-- Optimize a deterministic decision for each clean word, keeping the
other decoder's success probability as the weight. -/
lemma optimise {I : Type} [Fintype I] [Nonempty (Fin M)]
    (x : I → Seq n b) (msg : I → Fin M) (d : Seq n b → Fin M) (w : I → ℝ) :
    ∃ g : Seq n b → Fin M, (𝔼 i, hit d (x i) (msg i) * w i) ≤
      𝔼 i, if g (x i) = msg i then w i else 0 := by
  let f (a : Seq n b) (j : Fin M) :=
    𝔼 i, if x i = a then (if j = msg i then w i else 0) else 0
  choose g _ hg using fun a => exists_max_image univ (f a) univ_nonempty
  have h (a : Seq n b) : (∑ y, mass a y * f a (d y)) ≤ f a (g a) := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg a (d y) (mem_univ _))
      (mass_pos a y).le).trans_eq ?_
    rw [← sum_mul, mass_sum, one_mul]
  refine ⟨g, ?_⟩
  have hl := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_comm] at hl
  simpa only [f, mul_expect, ← expect_sum_comm, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, ↓reduceIte, hit, sum_mul, ite_mul, zero_mul] using hl

theorem derandomize (C : DMICCode (smooth W) n M₁ M₂) (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    ∃ D : ICCode W n M₁ M₂, D.avgJointError ≤ C.avgJointError := by
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp h₁
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp h₂
  let x := fun i : Fin M₁ × Fin M₂ => out₁ C i.1 i.2
  let y := fun i : Fin M₁ × Fin M₂ => out₂ C i.1 i.2
  obtain ⟨g, hg⟩ := optimise x Prod.fst C.dec1 (fun i => hit C.dec2 (y i) i.2)
  obtain ⟨l, hl⟩ := optimise y Prod.snd C.dec2 (fun i => if g (x i) = i.1 then 1 else 0)
  let D : ICCode W n M₁ M₂ := ⟨C.enc1, C.enc2, g, l⟩
  refine ⟨D, ?_⟩
  rw [det_error, error_formula]
  apply sub_le_sub_left
  simp only [← univ_product_univ, expect_product] at hg hl
  simp only [mul_ite, mul_one, mul_zero] at hl
  refine (hg.trans hl).trans (expect_le_expect fun i _ => expect_le_expect fun j _ => ?_)
  change (if l (y (i,j)) = j then if g (x (i,j)) = i then (1 : ℝ) else 0 else 0) ≤
    if g (x (i,j)) = i ∧ l (y (i,j)) = j then (1 : ℝ) else 0
  by_cases he : l (y (i,j)) = j <;> simp [he]

theorem region_le {R : ℝ × ℝ} (h : InDMICCapacityRegion (smooth W) R) :
    InICCapacityRegion W R := by
  refine ⟨h.1, h.2.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2.2 ε hε
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨M₁, M₂, C, h₁, h₂, hr, hs, he⟩ := hN n hn hn'
  obtain ⟨D, hd⟩ := derandomize C h₁ h₂
  exact ⟨M₁, M₂, D, h₁, h₂, hr, hs, hd.trans he⟩

end Converse

section Scores

/-- A letter score dominates the square root of the reset probability,
but its sum over the alphabet is only two, independent of the alphabet. -/
def weight (a c : Fin b) : ℝ := (if a = c then 1 else 0) + (b : ℝ)⁻¹

lemma weight_nonneg (a c : Fin b) : 0 ≤ weight a c := by
  unfold weight
  split <;> positivity

lemma weight_sum (a : Fin b) : ∑ c, weight a c = 2 := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt a.isLt).ne'
  simp [weight, sum_add_distrib, mul_inv_cancel₀ hb, one_add_one_eq_two]

lemma p_le_sq (a c : Fin b) : p a c ≤ weight a c ^ 2 := by
  by_cases h : a = c
  · have hp : p a c ≤ 1 :=
      (single_le_sum (f := p a) (fun j _ => (p_pos a j).le) (mem_univ c)).trans_eq (p_sum a)
    have hw : 1 ≤ weight a c := by simp [weight, h]
    exact hp.trans (one_le_pow₀ hw)
  · have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
    have hd : (b : ℝ)^2 ≤ den b := by exact_mod_cast den_bound b
    simpa only [p, num, Fin.val_inj, h, ↓reduceIte, zero_add, Nat.cast_one, weight,
      inv_pow, one_div] using one_div_le_one_div_of_le (by positivity) hd

def soft (x y : Seq n b) := ∏ t, weight (x t) (y t)

lemma soft_nonneg (x y : Seq n b) : 0 ≤ soft x y :=
  prod_nonneg fun _ _ => weight_nonneg ..

lemma soft_sum (x : Seq n b) : ∑ y, soft x y = 2 ^ n := by
  unfold soft
  rw [← Fintype.prod_sum (fun t y => weight (x t) y)]
  simp [weight_sum]

lemma mass_le_sq (x y : Seq n b) : mass x y ≤ soft x y ^ 2 := by
  unfold soft
  rw [← prod_pow]
  exact prod_le_prod₀ (fun _ _ => (p_pos ..).le) fun _ _ => p_le_sq ..

variable (d : Seq n b → Fin M)

def score (y : Seq n b) (a : Fin M) : ℝ :=
  ∑ x, if d x = a then soft x y else 0

lemma score_nonneg (y : Seq n b) (a : Fin M) : 0 ≤ score d y a :=
  sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact soft_nonneg ..

lemma score_sum (y : Seq n b) : ∑ a, score d y a = 2 ^ n := by
  unfold score
  rw [sum_comm, ← soft_sum y]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  exact prod_congr rfl fun i _ => by simp only [weight, eq_comm]

def charge (x : Seq n b) (a : Fin M) := ∑ y, soft x y * score d y a

lemma charge_sum (x : Seq n b) : ∑ a, charge d x a = 4 ^ n := by
  unfold charge
  rw [sum_comm]
  simp only [← mul_sum, score_sum, ← sum_mul, soft_sum, ← mul_pow]
  norm_num

variable [Nonempty (Fin K)] (e : Fin K → Fin M)

def decode (y : Seq n b) : Fin K :=
  (exists_max_image univ (fun i => score d y (e i)) univ_nonempty).choose

/-- If a competing index wins, its list score is at least the true
word's score. This also covers collisions of two equal codewords. -/
lemma competitor_bound (i : Fin K) (x : Seq n b) :
    (if d x = e i then 1 else 0) - (∑ k ∈ univ.erase i, charge d x (e k)) ≤
      hit (decode d e) x i := by
  rw [sub_le_iff_le_add, hit]
  unfold charge
  rw [sum_comm (s := univ.erase i), ← sum_add_distrib]
  have hn (y : Seq n b) (k : Fin K) (_ : k ∈ univ.erase i) :
      0 ≤ soft x y * score d y (e k) := mul_nonneg (soft_nonneg ..) (score_nonneg ..)
  split
  next hx =>
    rw [← mass_sum x]
    refine sum_le_sum fun y _ => ?_
    split
    · exact le_add_of_nonneg_right (sum_nonneg (hn y))
    next hy =>
      rw [zero_add]
      have hs : soft x y ≤ score d y (e i) := by
        rw [← hx, score]
        simpa only [↓reduceIte] using
          (single_le_sum (f := fun z => if d z = d x then soft z y else 0)
            (fun z _ => by split <;> first | exact le_rfl | exact soft_nonneg ..) (mem_univ x))
      have hm : score d y (e i) ≤ score d y (e (decode d e y)) :=
        (exists_max_image univ (fun k => score d y (e k)) univ_nonempty).choose_spec.2 i
          (mem_univ i)
      refine (mass_le_sq x y).trans ?_
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (hs.trans hm) (soft_nonneg ..)).trans
        (single_le_sum (hn y) (mem_erase.mpr ⟨hy, mem_univ _⟩))
  · exact sum_nonneg fun y _ => add_nonneg
      (by split <;> first | exact le_rfl | exact (mass_pos x y).le) (sum_nonneg (hn y))

end Scores

section Thinning

lemma expect_at {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (i : I) (f : A → ℝ) :
    (𝔼 e : I → A, f (e i)) = 𝔼 a, f a := by
  calc
    _ = 𝔼 p : A × ({j // j ≠ i} → A), f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i fun _ => A) _ _ fun _ => rfl
    _ = _ := by rw [← univ_product_univ, expect_product]; simp

lemma expect_at_pair {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {i j : I} (h : j ≠ i) (f : A → A → ℝ) :
    (𝔼 e : I → A, f (e i) (e j)) = 𝔼 a, 𝔼 c, f a c := by
  calc
    _ = 𝔼 p : A × ({k // k ≠ i} → A), f p.1 (p.2 ⟨j,h⟩) :=
      Fintype.expect_equiv (Equiv.piSplitAt i fun _ => A) _ _ fun _ => rfl
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      exact expect_congr rfl fun a _ => expect_at (⟨j,h⟩ : {k // k ≠ i}) (f a)

def thin (n M : ℕ) := M / 8 ^ n + 1

instance : NeZero (thin n M) := ⟨Nat.succ_ne_zero _⟩

lemma thin_bound (hM : 0 < M) (n : ℕ) :
    (↑(thin n M - 1) : ℝ) * (4 ^ n / M) ≤ (1 / 2 : ℝ) ^ n := by
  have hm : (↑(thin n M - 1) : ℝ) * 8 ^ n ≤ M := by
    exact_mod_cast Nat.div_mul_le_self M (8 ^ n)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < M)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (by positivity :
    (0 : ℝ) ≤ (1 / 2 : ℝ)^n))
  rw [mul_left_comm ((1 / 2 : ℝ)^n), ← mul_pow]
  norm_num

abbrev Book (n M : ℕ) := Fin (thin n M) → Fin M

lemma mean_hit (hM : 0 < M) (d : Seq n b → Fin M) (x : Fin M → Seq n b)
    (i : Fin (thin n M)) :
    (𝔼 a, if d (x a) = a then (1 : ℝ) else 0) - (1 / 2 : ℝ) ^ n ≤
      𝔼 e : Book n M, hit (decode d e) (x (e i)) i := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have h := expect_le_expect (s := univ) fun e : Book n M => fun _ =>
    competitor_bound d e i (x (e i))
  rw [expect_sub_distrib, expect_at i (fun a => if d (x a) = a then (1 : ℝ) else 0),
    expect_sum_comm] at h
  refine le_trans (sub_le_sub le_rfl ?_) h
  have hm (k : Fin (thin n M)) (hk : k ∈ univ.erase i) :
      (𝔼 e : Book n M, charge d (x (e i)) (e k)) = 4 ^ n / (M : ℝ) := by
    rw [expect_at_pair (mem_erase.mp hk).1 (fun a c => charge d (x a) c)]
    have hsum (a : Fin M) : (𝔼 c, charge d (x a) c) = 4 ^ n / (M : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, charge_sum, Fintype.card_fin]
    simp only [hsum, Fintype.expect_const]
  rw [sum_congr rfl hm, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact thin_bound hM n

lemma mean_side {L : ℕ} (hM : 0 < M) (hL : 0 < L) (d : Seq n b → Fin M)
    (x : Fin M → Fin L → Seq n b) (ok : Fin M → Fin L → Prop)
    [∀ a c, Decidable (ok a c)] (hd : ∀ a c, ok a c → d (x a c) = a)
    (i : Fin (thin n M)) (j : Fin (thin n L)) :
    (𝔼 a, 𝔼 c, if ok a c then (1 : ℝ) else 0) - (1 / 2 : ℝ) ^ n ≤
      𝔼 e : Book n M, 𝔼 f : Book n L, hit (decode d e) (x (e i) (f j)) i := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have hh (c : Fin L) : (𝔼 a, if ok a c then (1 : ℝ) else 0) - (1 / 2 : ℝ) ^ n ≤
      𝔼 e : Book n M, hit (decode d e) (x (e i) c) i := by
    refine le_trans (sub_le_sub ?_ le_rfl) (mean_hit hM d (fun a => x a c) i)
    refine expect_le_expect fun a _ => ?_
    by_cases h : ok a c
    · simp [h, hd a c h]
    · simp [h]; split <;> norm_num
  have h := expect_le_expect (s := univ) fun c _ => hh c
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm] at h
  rw [expect_comm (s := (univ : Finset (Book n M))),
    expect_at j (fun c => 𝔼 e : Book n M, hit (decode d e) (x (e i) c) i)]
  exact h

def recode (C : ICCode W n M₁ M₂) (e : Book n M₁) (f : Book n M₂) :
    DMICCode (smooth W) n (thin n M₁) (thin n M₂) where
  enc1 i := C.enc1 (e i)
  enc2 j := C.enc2 (f j)
  dec1 := decode C.dec1 e
  dec2 := decode C.dec2 f

lemma joint_hit (C : ICCode W n M₁ M₂) (i : Fin (thin n M₁)) (j : Fin (thin n M₂)) :
    1 - 2 * C.avgJointError - 2 * (1 / 2 : ℝ)^n ≤
      𝔼 e : Book n M₁, 𝔼 f : Book n M₂,
        hit (decode C.dec1 e) (C.out1 (e i) (f j)) i *
        hit (decode C.dec2 f) (C.out2 (e i) (f j)) j := by
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp C.M1_pos
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp C.M2_pos
  let a (e : Book n M₁) (f : Book n M₂) := hit (decode C.dec1 e) (C.out1 (e i) (f j)) i
  let c (e : Book n M₁) (f : Book n M₂) := hit (decode C.dec2 f) (C.out2 (e i) (f j)) j
  have he (e f) : a e f + c e f - 1 ≤ a e f * c e f := by
    have h₁ : a e f ≤ 1 := hit_le ..
    have h₂ : c e f ≤ 1 := hit_le ..
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hl := expect_le_expect (s := univ) fun e _ =>
    expect_le_expect (s := univ) fun f _ => he e f
  simp only [expect_sub_distrib, expect_add_distrib, Fintype.expect_const] at hl
  have h₁ := mean_side C.M1_pos C.M2_pos C.dec1 C.out1 C.Correct (fun _ _ h => h.1) i j
  have h₂ := mean_side C.M2_pos C.M1_pos C.dec2 (fun y x => C.out2 x y)
    (fun y x => C.Correct x y) (fun _ _ h => h.2) j i
  rw [expect_comm, expect_comm (s := (univ : Finset (Book n M₂)))] at h₂
  refine le_trans ?_ hl
  rw [det_error]
  dsimp only [a, c]
  linarith only [h₁, h₂]

/-- Thin each independent message set with replacement. Only the joint
average error is averaged over the two books; the selected code is deterministic. -/
theorem recode_bound (C : ICCode W n M₁ M₂) :
    ∃ D : DMICCode (smooth W) n (thin n M₁) (thin n M₂),
      D.avgJointError ≤ 2 * C.avgJointError + 2 * (1 / 2 : ℝ)^n := by
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp C.M1_pos
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp C.M2_pos
  let s (u : Book n M₁ × Book n M₂) (i : Fin (thin n M₁)) (j : Fin (thin n M₂)) :=
    hit (decode C.dec1 u.1) (C.out1 (u.1 i) (u.2 j)) i *
    hit (decode C.dec2 u.2) (C.out2 (u.1 i) (u.2 j)) j
  obtain ⟨u, _, hu⟩ := exists_max_image univ (fun u => 𝔼 i, 𝔼 j, s u i j) univ_nonempty
  have h : 1 - 2 * C.avgJointError - 2 * (1 / 2 : ℝ)^n ≤ 𝔼 v, 𝔼 i, 𝔼 j, s v i j := by
    rw [expect_comm]
    refine le_expect univ_nonempty fun i _ => ?_
    rw [expect_comm]
    refine le_expect univ_nonempty fun j _ => ?_
    rw [← univ_product_univ, expect_product]
    exact joint_hit C i j
  have h' := h.trans (expect_le univ_nonempty hu)
  refine ⟨recode C u.1 u.2, ?_⟩
  rw [error_formula]
  change 1 - (𝔼 i, 𝔼 j, s u i j) ≤ _
  linarith only [h']

lemma thin_rate (hn : 0 < n) (hM : 0 < M) :
    Real.logb 2 M / n - 3 ≤ Real.logb 2 (thin n M) / n := by
  have hk : 0 < thin n M := Nat.succ_pos _
  have hm : M ≤ thin n M * 8 ^ n := by
    rw [thin, Nat.add_mul, Nat.one_mul]
    exact (Nat.lt_div_mul_add (by positivity : 0 < 8 ^ n)).le
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr hM : (0 : ℝ) < M) (Nat.cast_le.mpr hm)
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow] at hl
  have h8 : Real.logb 2 (8 : ℕ) = 3 := by
    rw [show (↑(8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h8] at hl
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < n), add_mul,
    div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  linarith only [hl]

end Thinning

section Capacity

def clip (r : ℝ) := max 0 (r - 3)

lemma clipped_rate {ε r : ℝ} (hε : 0 < ε) (hn : 0 < n) (hM : 0 < M)
    (hr : r - ε / 4 ≤ Real.logb 2 M / n) :
    clip r - ε ≤ Real.logb 2 (thin n M) / n := by
  have hk : 0 < thin n M := Nat.succ_pos _
  have h0 : 0 ≤ Real.logb 2 (thin n M) / n :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)) (Nat.cast_nonneg _)
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg h0 hε.le) (by linarith only [thin_rate hn hM, hr, hε])

theorem region_lower {R : ℝ × ℝ} (h : InICCapacityRegion W R) :
    InDMICCapacityRegion (smooth W) (clip R.1, clip R.2) := by
  refine ⟨le_max_left .., le_max_left .., fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2.2 (ε / 4) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨max N L, fun n hmax hn => ?_⟩
  obtain ⟨M₁, M₂, C, h₁, h₂, hr, hs, he⟩ := hN n ((le_max_left _ _).trans hmax) hn
  obtain ⟨D, hd⟩ := recode_bound C
  refine ⟨_, _, D, Nat.succ_pos _, Nat.succ_pos _, clipped_rate hε hn h₁ hr,
    clipped_rate hε hn h₂ hs, hd.trans ?_⟩
  have hsmall : (1 / 2 : ℝ)^n < ε / 4 := hL n ((le_max_right _ _).trans hmax)
  linarith only [he, hsmall]

/-- Operational bounds, uniform even as the alphabets and the witness
block length grow. No continuity modulus or single-letter formula is used. -/
theorem bounds (W : DetIC2) :
    ICSumCapacity W - 6 ≤ DMICSumCapacity (smooth W) ∧
      DMICSumCapacity (smooth W) ≤ ICSumCapacity W := by
  let A := {s : ℝ | ∃ R : ℝ × ℝ, InDMICCapacityRegion (smooth W) R ∧ s = R.1 + R.2}
  have hu : ICSumCapacity W ∈ upperBounds A := by
    rintro _ ⟨R, hR, rfl⟩
    exact le_icSumCapacity (region_le hR)
  have hn : A.Nonempty := ⟨_, _, region_lower (zero_mem_icCapacityRegion W), rfl⟩
  refine ⟨sub_le_iff_le_add.mpr (csSup_le (icSumCapacity_nonempty W) ?_), csSup_le hn hu⟩
  rintro _ ⟨R, hR, rfl⟩
  have hl : clip R.1 + clip R.2 ≤ DMICSumCapacity (smooth W) :=
    le_csSup (s := A) ⟨_, hu⟩ ⟨_, region_lower hR, rfl⟩
  have h₁ : R.1 - 3 ≤ clip R.1 := le_max_right ..
  have h₂ : R.2 - 3 ≤ clip R.2 := le_max_right ..
  linarith only [hl, h₁, h₂]

theorem toy_sanity :
    PositiveDyadicZIC (smooth (toy.group 4)) ∧ 2 ≤ DMICSumCapacity (smooth (toy.group 4)) := by
  obtain ⟨hp, _, _, h⟩ := ZIC.toy_sanity
  refine ⟨positive (pure_group hp _), le_trans ?_ (bounds _).1⟩
  rw [icSumCapacity_group _ (by decide : 0 < 4)]
  norm_num
  linarith only [h]

theorem no_partrec :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 →. ℕ, Partrec f ∧
      ∀ N, PositiveDyadicZIC N →
        ∃ q : ICRat, Encodable.encode q ∈ f N ∧ |q.toReal - DMICSumCapacity N| ≤ ε := by
  rintro ε hε ⟨f, hf, ha⟩
  refine hard_sum (ε + 6) (by positivity) ⟨_, hf.comp primrec_smooth.to_comp, fun W hp _ => ?_⟩
  obtain ⟨q, hq, he⟩ := ha (smooth W) (positive hp)
  obtain ⟨hl, hu⟩ := bounds W
  refine ⟨q, hq, (abs_sub_le _ (DMICSumCapacity (smooth W)) _).trans (add_le_add he ?_)⟩
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end Capacity

#print axioms positive
#print axioms primrec_smooth
#print axioms derandomize
#print axioms recode_bound
#print axioms bounds
#print axioms toy_sanity
#print axioms no_partrec

end ZIC.Smoothing

theorem pureZIC_positive_sum_capacity_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : RatDMIC2 → ICRat, Computable f ∧
      ∀ N, PositiveDyadicZIC N → |(f N).toReal - DMICSumCapacity N| ≤ ε := by
  rintro ε hε ⟨f, hf, ha⟩
  exact ZIC.Smoothing.no_partrec ε hε ⟨_, (Computable.encode.comp hf).partrec,
    fun N hN => ⟨f N, by simp, ha N hN⟩⟩

theorem pureZIC_positive_no_program :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Nat.Partrec.Code, ∀ N, PositiveDyadicZIC N →
      ∃ q : ICRat, Encodable.encode q ∈ p.eval (Encodable.encode N.toRaw) ∧
        |q.toReal - DMICSumCapacity N| ≤ ε := by
  rintro ε hε ⟨p, hp⟩
  exact ZIC.Smoothing.no_partrec ε hε ⟨_, Nat.Partrec.Code.eval_part.comp
    (Computable.const p) (Computable.encode.comp RatDMIC2.primrec_toRaw.to_comp), hp⟩

#print axioms pureZIC_positive_sum_capacity_uncomputable
#print axioms pureZIC_positive_no_program

end ExtraChannels
