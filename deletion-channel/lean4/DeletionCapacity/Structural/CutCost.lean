import DeletionCapacity.Structural.InformationSpine
import DeletionCapacity.Structural.PacketAlgebra

/-! # One-sided cut costs and the finite interfaces for marker contrasts -/

namespace DeletionCapacity.Structural

open BDCFormal Information Finset

set_option autoImplicit false
noncomputable section

def W (q : DeletionRate) (x : Word) : Law (Output x.length) :=
  deletionChannel x.length q.d q.pos.le q.lt_one.le x.get

def noise (q : DeletionRate) (x : Word) : ℝ := (W q x).entropy / Real.log 2

def price (P : StationaryLaw) (y : Word) : ℝ := -Real.log (P y) / Real.log 2

def score (q : DeletionRate) (P : StationaryLaw) (x : Word) : ℝ :=
  (∑ y, (W q x).mass y * price P y.val) - noise q x

def cut (q : DeletionRate) (i : ℕ) (x : Word) : ℝ :=
  noise q (x.take i) + noise q (x.drop i) - noise q x

def Dom {α : Type} [Fintype α] (p : ℝ) (P Q : Law α) : Prop :=
  ∀ x, p * P.mass x ≤ Q.mass x

def Joint (R : Word → Word → ℝ) : Prop :=
  R [] [] = 1 ∧ (∀ l r, 0 ≤ R l r) ∧
  (∀ l r, R (false :: l) r + R (true :: l) r = R l r) ∧
  (∀ l r, R l (r ++ [false]) + R l (r ++ [true]) = R l r)

def Fits (μ : StationaryLaw) {t : ℕ} (R : Word → Word → ℝ)
    (η : ℝ) (P : Law (BitWord t)) : Prop :=
  ∀ w, 0 < P.mass w → ∀ l r, η * R l r ≤ μ (l ++ List.ofFn w ++ r)

def raw {t : ℕ} (P : Law (BitWord t)) : Packet.Signed :=
  Packet.encode P List.ofFn

def gapTV (q : DeletionRate) {t : ℕ} (P Q : Law (BitWord t)) : ℝ :=
  Packet.TV (Packet.channel q (raw P)) (Packet.channel q (raw Q))

def bill (q : DeletionRate) {t : ℕ} (P : Law (BitWord t)) : ℝ :=
  ∑ w, P.mass w * noise q (List.ofFn w)

def lg (x : ℝ) := Real.log x / Real.log 2

def CutBound (q : DeletionRate) : Prop :=
  ∃ K : ℝ, ∀ (μ : StationaryLaw), Optimal q μ →
    ∀ (i j : ℕ) (P : Law (BitWord (i+j))) (w : ℝ), 0 < w → w ≤ 1 →
    (Dom w (P.map (front i j)) (μ.block i) ∨
     Dom w (P.map (back i j)) (μ.block j)) →
    (∑ x, P.mass x * cut q i (List.ofFn x)) ≤ K + fee (lg (1/w))

def ScoreTail (q : DeletionRate) : Prop :=
  ∃ K : ℝ, ∀ (μ : StationaryLaw), Optimal q μ →
    (∀ x : Word, score q (q.survivor μ) x ≤ x.length * C q + K) ∧
    (∀ n : ℕ, μ.mean n (fun x =>
      (score q (q.survivor μ) x - n * C q)^2) ≤ K)

def GapBill (q : DeletionRate) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (μ : StationaryLaw), Optimal q μ →
    ∀ (t : ℕ) (P Q : Law (BitWord t)) (R : Word → Word → ℝ) (η B : ℝ),
    Joint R → 0 < η → η ≤ 1 → 1 ≤ B →
    Fits μ R η P → Fits μ R η Q →
    (∀ x, R x [] ≤ B * μ x) → (∀ x, R [] x ≤ B * μ x) →
    |bill q Q - bill q P| ≤ K + 2 * fee (lg B) +
      2 * gapTV q P Q * (K * ((t:ℝ)+1) + lg (1/η))

namespace Trace

open Real

variable {α β : Type} [Fintype α] [Fintype β] {n m : ℕ}

def E (q : DeletionRate) (x : Word) (f : Word → ℝ) : ℝ :=
  ∑ y, (W q x).mass y * f y.val

def H (q : DeletionRate) (x : Word) := (W q x).entropy

abbrev row (q : DeletionRate) (x : BitWord n) :=
  deletionChannel n q.d q.pos.le q.lt_one.le x

variable (q : DeletionRate)

theorem E_fn (x : BitWord n) (f : Word → ℝ) :
    E q (List.ofFn x) f = ∑ y, (row q x).mass y * f y.val := by
  suffices ∀ w : Word, w = List.ofFn x → E q w f = ∑ y, (row q x).mass y * f y.val
    from this _ rfl
  intro w hw
  have he : w.length = n := by simp [hw]
  subst n
  have e : w.get = x := List.ofFn_injective ((List.ofFn_get w).trans hw)
  rw [E, W, e]

theorem H_fn (x : BitWord n) : H q (List.ofFn x) = (row q x).entropy := by
  suffices ∀ w : Word, w = List.ofFn x → H q w = (row q x).entropy from this _ rfl
  intro w hw
  have he : w.length = n := by simp [hw]
  subst n
  have e : w.get = x := List.ofFn_injective ((List.ofFn_get w).trans hw)
  rw [H, W, e]

theorem E_append (x y : Word) (f : Word → ℝ) :
    E q (x ++ y) f = E q x (fun u => E q y (fun v => f (u ++ v))) := by
  induction x using List.ofFnRec with
  | h m a =>
    induction y using List.ofFnRec with
    | h n b =>
      rw [← List.ofFn_fin_append, E_fn, row, channel_append,
        Law.map_expectation _ _ (fun t : Output (m+n) => f t.val), E_fn]
      simp only [E_fn, row, Fintype.sum_prod_type, pair, Law.joint, mul_sum, mul_assoc, join]

@[simp] theorem E_nil (f : Word → ℝ) : E q [] f = f [] := by
  change (∑ y, (deletionChannel 0 q.d q.pos.le q.lt_one.le _).mass y * f y.val) = _
  rw [deletionChannel_zero, sum_eq_single (Output.empty 0)]
  · simp [Law.point, Output.empty]
  · intro y _ hy
    simp [Law.point, hy]
  · simp

theorem E_cons (a : Bool) (x : Word) (f : Word → ℝ) :
    E q (a :: x) f = q.d * E q x f + q.s * E q x (fun y => f (a :: y)) := by
  induction x using List.ofFnRec with
  | h n x =>
    rw [← List.ofFn_cons, E_fn, row, deletionChannel_cons, E_fn, E_fn]
    simp only [Law.blend, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [Law.map_expectation _ _ (fun y : Output (n+1) => f y.val),
      Law.map_expectation _ _ (fun y : Output (n+1) => f y.val)]
    rfl

@[simp] theorem E_const (x : Word) (a : ℝ) : E q x (fun _ => a) = a := by
  rw [E, ← sum_mul, Law.total, one_mul]

theorem E_mono (x : Word) {f g : Word → ℝ} (h : ∀ y, f y ≤ g y) :
    E q x f ≤ E q x g := sum_le_sum fun _ _ =>
  mul_le_mul_of_nonneg_left (h _) ((W q x).nonneg _)

theorem E_add (x : Word) (f g : Word → ℝ) :
    E q x (fun y => f y + g y) = E q x f + E q x g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_mul (x : Word) (a : ℝ) (f : Word → ℝ) :
    E q x (fun y => a * f y) = a * E q x f := by
  simp only [E, mul_left_comm a, mul_sum]

theorem E_neg (x : Word) (f : Word → ℝ) :
    E q x (fun y => -f y) = -E q x f := by simp [E]

theorem E_abs (x : Word) (f : Word → ℝ) :
    |E q x f| ≤ E q x (fun y => |f y|) := by
  simpa only [E, abs_mul, abs_of_nonneg ((W q x).nonneg _)] using
    abs_sum_le_sum_abs (fun y => (W q x).mass y * f y.val) univ

theorem E_length (x : Word) : E q x (fun y => y.length) = q.s * x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [E_cons, List.length_cons, Nat.cast_add, Nat.cast_one, E_add, E_const, ih]
    unfold DeletionRate.s
    ring

theorem E_reverse (x : Word) (f : Word → ℝ) :
    E q x.reverse f = E q x (fun y => f y.reverse) := by
  induction x generalizing f with
  | nil => simp
  | cons a x ih =>
    rw [List.reverse_cons, E_append, ih, E_cons]
    simp only [E_cons, E_nil, List.append_nil, List.reverse_cons, E_add, E_mul]

theorem entropy_eq_neg (P : Law α) : P.entropy = ∑ i, P.mass i * -log (P.mass i) := by
  simp only [Law.entropy, mul_neg, sum_neg_distrib]

theorem gibbs (P : Law α) (f : α → ℝ) :
    P.entropy ≤ (∑ i, P.mass i * f i) + (∑ i, exp (-f i)) - 1 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    Law.gibbs_term _ _ (P.nonneg i) (exp_pos (-f i))
  simp only [sum_sub_distrib, log_exp, sub_neg_eq_add, mul_add, sum_add_distrib, P.total] at h
  unfold Law.entropy
  linarith

theorem kraft (P : Law α) (f : α → ℝ) {r : ℝ} (h : ∑ i, exp (-f i) ≤ exp r) :
    P.entropy ≤ (∑ i, P.mass i * f i) + r := by
  have h' := gibbs P (fun i => f i + r)
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul,
    neg_add, exp_add] at h'
  rw [exp_neg, ← div_eq_mul_inv] at h'
  linarith [(div_le_one (exp_pos r)).mpr h]

theorem sum_output (n : ℕ) (f : Word → ℝ) :
    ∑ y : Output n, f y.val = ∑ k ∈ range (n+1), ∑ y ∈ words k, f y := by
  rw [← sum_sigma _ words (fun y => f y.2)]
  exact sum_bij (fun y _ => ⟨y.val.length, y.val⟩)
    (fun y _ => mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le y.property), mem_words.mpr rfl⟩)
    (fun _ _ _ _ he => Subtype.ext (congrArg (fun z : Σ _ : ℕ, Word => z.2) he))
    (fun ⟨k,y⟩ h => by
      obtain ⟨hk,hy⟩ := mem_sigma.mp h
      simp only [mem_range, mem_words] at hk hy
      subst k
      exact ⟨⟨y, Nat.le_of_lt_succ hk⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)

end Trace

namespace Alignment

open Real Trace

variable {a L : ℝ} {q : DeletionRate} {n : ℕ}

/-- A single mask refresh is a single insertion or deletion. -/
def Lip (L : ℝ) (f : Word → ℝ) : Prop :=
  ∀ (l r : Word) (b : Bool), |f (l ++ b :: r) - f (l ++ r)| ≤ L

theorem Lip.neg {f : Word → ℝ} (h : Lip L f) : Lip L (fun y => -f y) := by
  intro l r b
  simpa only [neg_sub_neg, abs_sub_comm (f (l ++ r))] using h l r b

theorem Lip.rev {f : Word → ℝ} (h : Lip L f) : Lip L (fun y => f y.reverse) := by
  intro l r b
  simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] using h r.reverse l.reverse b

theorem Lip.pre {f : Word → ℝ} (h : Lip L f) (c : Bool) : Lip L (fun y => f (c :: y)) :=
  fun l r b => h (c :: l) r b

theorem Lip.start {f : Word → ℝ} (h : Lip L f) (x y : Word) :
    |f (x ++ y) - f y| ≤ L * x.length := by
  induction x with
  | nil => simp
  | cons c x ih =>
    have e := h [] (x ++ y) c
    simp only [List.nil_append] at e
    rw [List.cons_append, List.length_cons, Nat.cast_succ]
    exact (abs_sub_le _ _ _).trans ((add_le_add e ih).trans_eq (by ring))

theorem Lip.finish {f : Word → ℝ} (h : Lip L f) (x y : Word) :
    |f (x ++ y) - f x| ≤ L * y.length := by simpa using h.rev.start y.reverse x.reverse

theorem Lip.takes {f : Word → ℝ} (h : Lip L f) (hL : 0 ≤ L) (x : Word) (i j : ℕ) :
    |f (x.take i) - f (x.take j)| ≤ L * |(i:ℝ) - j| := by
  wlog hij : j ≤ i generalizing i j
  · rw [abs_sub_comm, abs_sub_comm (i:ℝ)]
    exact this j i (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  exact (h.finish _ _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (List.length_take_le _ _)) hL)

def slice (i k : ℕ) (x : Word) := (x.drop i).take k

theorem Lip.slices {f : Word → ℝ} (h : Lip L f) (hL : 0 ≤ L) (x : Word) (i j k : ℕ) :
    |f (slice i k x) - f (slice j k x)| ≤ L * (2 * |(i:ℝ) - j|) := by
  wlog hij : j ≤ i generalizing i j
  · rw [abs_sub_comm, abs_sub_comm (i:ℝ)]
    exact this j i (by omega)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [slice, slice, ← List.drop_drop, Nat.cast_add, add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  let y := x.drop j
  have h₁ := h.start (y.take r) ((y.drop r).take k)
  rw [← List.take_add, abs_sub_comm] at h₁
  have h₂ := h.takes hL y (r+k) k
  rw [Nat.cast_add, add_sub_cancel_right, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (List.length_take_le r y)) hL]))

theorem Lip.chunk {f : Word → ℝ} (h : Lip L f) (hL : 0 ≤ L)
    (x y z : Word) (i k : ℕ) :
    |f (slice i k (x ++ (y ++ z))) - f y| ≤
      L * (2 * |(x.length:ℝ) - i| + |(y.length:ℝ) - k|) := by
  have h₁ := h.slices hL (x ++ (y ++ z)) i x.length k
  have h₂ := h.takes hL (y ++ z) k y.length
  rw [show slice x.length k (x ++ (y ++ z)) = (y ++ z).take k by
    rw [slice, List.drop_left], abs_sub_comm (i:ℝ)] at h₁
  rw [List.take_left, abs_sub_comm (k:ℝ)] at h₂
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- Best edit alignment weight. Taking a maximum keeps the log price
Lipschitz even when many alignment paths have the same text. -/
def patch (a : ℝ) : Word → Word → ℝ
  | [], y => a^y.length
  | _ :: z, [] => a^(z.length+1)
  | b :: z, c :: y => max (a * patch a (b :: z) y)
      (max (a * patch a z (c :: y)) (if b = c then patch a z y else 0))
termination_by z y => z.length + y.length

theorem patch_skip (a : ℝ) (z y : Word) (c : Bool) :
    a * patch a z y ≤ patch a z (c :: y) := by
  cases z with
  | nil => simp only [patch, List.length_cons, pow_succ', le_refl]
  | cons b z => rw [patch.eq_3]; exact le_max_left ..

theorem patch_drop (a : ℝ) (z y : Word) (b : Bool) :
    a * patch a z y ≤ patch a (b :: z) y := by
  cases y with
  | nil =>
    cases z <;> simp only [patch, List.length_cons, List.length_nil, pow_succ', le_refl]
  | cons c y => rw [patch.eq_3]; exact le_max_of_le_right (le_max_left ..)

theorem patch_match (a : ℝ) (z y : Word) (b : Bool) :
    patch a z y ≤ patch a (b :: z) (b :: y) := by
  rw [patch.eq_3, ite_eq_left rfl]
  exact le_max_of_le_right (le_max_right ..)

theorem patch_diag (a : ℝ) (z : Word) : 1 ≤ patch a z z := by
  induction z with
  | nil => simp [patch]
  | cons b z ih => exact ih.trans (patch_match ..)

theorem patch_pos (ha : 0 < a) (z y : Word) : 0 < patch a z y := by
  induction y with
  | nil => cases z <;> rw [patch] <;> positivity
  | cons c y ih => exact (mul_pos ha ih).trans_le (patch_skip ..)

theorem patch_edit (ha : 0 < a) (h₁ : a ≤ 1) (z l r : Word) (b : Bool) :
    a * patch a z (l ++ r) ≤ patch a z (l ++ b :: r) ∧
    a * patch a z (l ++ b :: r) ≤ patch a z (l ++ r) := by
  have small (t : ℝ) (ht : 0 < t) : a * (a*t) ≤ t :=
    (mul_le_of_le_one_left (mul_pos ha ht).le h₁).trans (mul_le_of_le_one_left ht.le h₁)
  induction z generalizing l with
  | nil =>
    simp only [patch, List.length_append, List.length_cons, add_comm r.length 1,
      ← add_assoc, add_right_comm l.length 1 r.length, pow_succ']
    exact ⟨le_rfl, small _ (by positivity)⟩
  | cons c z ih =>
    induction l with
    | nil =>
      simp only [List.nil_append]
      refine ⟨patch_skip .., ?_⟩
      rw [patch.eq_3, mul_max_of_nonneg _ _ ha.le, mul_max_of_nonneg _ _ ha.le]
      refine max_le (small _ (patch_pos ha _ _)) (max_le ?_ ?_)
      · exact (mul_le_mul_of_nonneg_left (ih []).2 ha.le).trans (patch_drop ..)
      · split
        · exact patch_drop ..
        · rw [mul_zero]; exact (patch_pos ha _ _).le
    | cons d l il =>
      simp only [List.cons_append]
      rw [patch.eq_3, patch.eq_3]
      simp only [mul_max_of_nonneg _ _ ha.le]
      constructor
      · refine max_le_max (mul_le_mul_of_nonneg_left il.1 ha.le)
          (max_le_max (mul_le_mul_of_nonneg_left (ih (d :: l)).1 ha.le) ?_)
        split
        · exact (ih l).1
        · simp
      · refine max_le_max (mul_le_mul_of_nonneg_left il.2 ha.le)
          (max_le_max (mul_le_mul_of_nonneg_left (ih (d :: l)).2 ha.le) ?_)
        split
        · exact (ih l).2
        · simp

private def vol (a : ℝ) (z : Word) (n : ℕ) :=
  ∑ k ∈ range (n+1), ∑ y ∈ words k, patch a z y

private theorem vol_succ (a : ℝ) (z : Word) (n : ℕ) :
    vol a z (n+1) = (∑ k ∈ range (n+1), ∑ y ∈ words k,
      (patch a z (false :: y) + patch a z (true :: y))) + patch a z [] := by
  rw [vol, sum_range_succ']
  simp only [sum_words_succ, show words 0 = {[]} from rfl, sum_singleton]

private theorem vol_step (ha : 0 < a) (z : Word) (b : Bool) (n : ℕ) :
    vol a (b :: z) (n+1) ≤
      2*a*vol a (b :: z) n + a*vol a z (n+1) + vol a z n := by
  have h (y : Word) (c : Bool) :
      patch a (b :: z) (c :: y) ≤ a * patch a (b :: z) y +
        a * patch a z (c :: y) + if b = c then patch a z y else 0 := by
    rw [patch.eq_3]
    have h₁ := mul_pos ha (patch_pos ha (b :: z) y)
    have h₂ := mul_pos ha (patch_pos ha z (c :: y))
    have h₃ := patch_pos ha z y
    split <;> exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rw [vol_succ, vol_succ a z, mul_add, ← add_assoc, add_right_comm _ (a * patch a z [])]
  have he : patch a (b :: z) [] = a * patch a z [] := by
    cases z <;> simp only [patch, List.length_nil, List.length_cons, pow_succ']
  rw [he]
  apply add_le_add_left
  simp only [vol, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro y _
  have e (b : Bool) : (if b = false then patch a z y else 0) +
      (if b = true then patch a z y else 0) = patch a z y := by cases b <;> simp
  linarith only [h y false, h y true, e b]

theorem patch_sum (ha : 0 < a) (ha' : a ≤ 1/4) (z : Word) (n : ℕ) :
    ∑ y : Output n, patch a z y.val ≤ exp (8*a*((z.length:ℝ)+1)) := by
  rw [sum_output]
  let R := exp (8*a)
  have hr : 1 ≤ R := Real.one_le_exp (by positivity)
  have he : 2*a*R + a + 1 ≤ R := by
    have e : 1 + 8*a ≤ R := by simpa [add_comm] using add_one_le_exp (8*a)
    nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1-2*a)]
  rw [mul_comm, ← Nat.cast_succ, exp_nat_mul]
  change vol a z n ≤ R^(z.length+1)
  induction z generalizing n with
  | nil =>
    simp only [List.length_nil, zero_add, pow_one]
    induction n with
    | zero => simpa [vol, words, patch]
    | succ n ih =>
      have hv : vol a [] (n+1) = 2*a * vol a [] n + 1 := by
        rw [vol_succ]
        simp only [vol, patch, List.length_nil, List.length_cons, pow_zero, pow_succ', ← mul_sum,
          sum_add_distrib]
        ring
      rw [hv]
      linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*a)]
  | cons b z ih =>
    induction n with
    | zero =>
      simp only [vol, zero_add, range_one, sum_singleton, show words 0 = {[]} from rfl, patch]
      exact (pow_le_one₀ ha.le (by linarith)).trans (one_le_pow₀ hr)
    | succ n ih' =>
      refine (vol_step ha z b n).trans ?_
      have hb := mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans hr) (z.length+1))
      rw [List.length_cons, pow_succ R (z.length+1)] at ih' ⊢
      linarith only [hb, mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 2*a),
        mul_le_mul_of_nonneg_left (ih (n+1)) ha.le, ih n]

theorem smooth (q : DeletionRate) (ha : 0 < a) (ha' : a ≤ 1/4) (x : Word) :
    ∃ f : Word → ℝ, Lip (-log a) f ∧ E q x f ≤ H q x ∧
      ∀ m, ∑ y : Output m, exp (-f y.val) ≤ exp (8*a*((x.length:ℝ)+1)) := by
  let g (y : Word) := E q x (fun z => patch a z y)
  have gp (y : Word) : 0 < g y := by
    have hp : ∃ i, 0 < (W q x).mass i := by
      by_contra! he
      have h := sum_nonpos (s := univ) (fun i _ => he i)
      rw [Law.total] at h
      exact one_pos.not_ge h
    obtain ⟨i, hi⟩ := hp
    exact (mul_pos hi (patch_pos ha i.val y)).trans_le (single_le_sum
      (f := fun j => (W q x).mass j * patch a j.val y)
      (fun j _ => mul_nonneg ((W q x).nonneg _) (patch_pos ha _ _).le) (mem_univ i))
  have step (u v : Word) (h : ∀ z, a * patch a z u ≤ patch a z v) :
      log (g u) - log (g v) ≤ -log a := by
    have hh : a * g u ≤ g v := by
      dsimp only [g]; rw [← E_mul]; exact E_mono q x h
    have e := log_le_log (mul_pos ha (gp _)) hh
    rw [log_mul ha.ne' (gp _).ne'] at e
    linarith
  refine ⟨fun y => -log (g y), ?_, ?_, ?_⟩
  · intro l r b
    have he (z) := patch_edit ha (by linarith : a ≤ 1) z l r b
    rw [neg_sub_neg, abs_sub_le_iff]
    exact ⟨step _ _ (fun z => (he z).1), step _ _ (fun z => (he z).2)⟩
  · rw [H, entropy_eq_neg]
    apply sum_le_sum
    intro i _
    rcases ((W q x).nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hi.le
    apply neg_le_neg
    refine log_le_log hi ?_
    exact (le_mul_of_one_le_right hi.le (patch_diag a i.val)).trans (single_le_sum
      (f := fun j => (W q x).mass j * patch a j.val i.val)
      (fun j _ => mul_nonneg ((W q x).nonneg _) (patch_pos ha _ _).le) (mem_univ i))
  · intro m
    simp only [neg_neg, exp_log (gp _)]
    unfold g E
    rw [sum_comm, ← E_const q x (exp _)]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((patch_sum ha ha' i.val m).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (add_le_add_left (Nat.cast_le.mpr i.property) _) (by positivity)))) ((W q x).nonneg _)

def Near (q : DeletionRate) (L D : ℝ) (x y : Word) :=
  ∀ f, Lip L f → |E q x f - E q y f| ≤ D

theorem low_information (ha : 0 < a) (ha' : a ≤ 1/4) (z : Word) (hz : z.length = n)
    {D : ℝ} (V : Law (BitWord n))
    (h : ∀ x, V.mass x ≠ 0 → Near q (-log a) D (List.ofFn x) z) :
    I q V * log 2 ≤ 2 * (D + 8*a*((n:ℝ)+1)) := by
  obtain ⟨f,hf,hz',hs⟩ := smooth q ha ha' z
  have m := kraft (V.mix (row q)) (fun y => f y.val) (hs n)
  rw [Law.mix_expectation, hz] at m
  rw [I, deletionInformation, div_mul_cancel₀ _ log_two.ne', mutualInformation]
  let r := 8*a*((n:ℝ)+1)
  have term (x) : V.mass x * ((∑ y, (row q x).mass y * f y.val) - (row q x).entropy)
      ≤ V.mass x * (2*D + r) := by
    by_cases hx : V.mass x = 0
    · rw [hx, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (V.nonneg x)
    obtain ⟨g,hg,hl,hu⟩ := smooth q ha ha' (List.ofFn x)
    have k := kraft (W q z) (fun y => g y.val) (hu z.length)
    rw [List.length_ofFn] at k
    change H q z ≤ E q z g + r at k
    rw [← E_fn, ← H_fn]
    linarith only [k, hz', hl, (abs_sub_le_iff.mp (h x hx f hf)).1,
      (abs_sub_le_iff.mp (h x hx g hg)).2]
  have b := sum_le_sum (s := univ) fun x _ => term x
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, V.total, one_mul, row, r] at b
  unfold row at m
  linarith only [b, m]

private theorem binary_exp (q : DeletionRate) {u v r : ℝ}
    (hr' : r ≤ 1) (h : |u-v| ≤ r) :
    q.d * exp u + q.s * exp v ≤ exp (r^2 + (q.d*u + q.s*v)) := by
  let z := q.d*u + q.s*v
  have hq : q.d + q.s = 1 := by unfold DeletionRate.s; ring
  have step (x : ℝ) (hx : |x-z| ≤ r) : exp (x-z) ≤ 1 + (x-z) + r^2 := by
    have e := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans hr'))).2
    nlinarith only [e, sq_le_sq.mpr (hx.trans (le_abs_self _))]
  have h₁ : |u-z| ≤ r := by
    rw [show u-z = q.s*(u-v) by unfold z DeletionRate.s; ring, abs_mul, abs_of_pos q.s_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [q.pos])).trans h
  have h₂ : |v-z| ≤ r := by
    rw [show v-z = q.d*(v-u) by unfold z DeletionRate.s; ring, abs_mul, abs_of_pos q.pos,
      abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) q.lt_one.le).trans h
  have h₃ : q.d*exp (u-z) + q.s*exp (v-z) ≤ exp (r^2) := by
    have he : q.d*(1+(u-z)+r^2) + q.s*(1+(v-z)+r^2) = r^2+1 := by
      unfold z DeletionRate.s; ring
    exact (add_le_add (mul_le_mul_of_nonneg_left (step _ h₁) q.pos.le)
      (mul_le_mul_of_nonneg_left (step _ h₂) q.s_pos.le)).trans
      (he.trans_le (add_one_le_exp _))
  rw [exp_sub, exp_sub, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (exp_pos _)]
    at h₃
  rw [exp_add]
  exact h₃

/-- Dual Hamming refresh: an exponential test of the fresh trace remains
valid against any selected subexperiment, with no closeness required of its raw law. -/
theorem mgf (q : DeletionRate) {f : Word → ℝ} (hf : Lip L f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t*L ≤ 1) (x : Word) :
    E q x (fun y => exp (t*f y)) ≤ exp (x.length * (t*L)^2 + t * E q x f) := by
  induction x generalizing f with
  | nil => simp
  | cons b x ih =>
    have he : |E q x f - E q x (fun y => f (b :: y))| ≤ L := by
      have he := E_abs q x (fun y => f y + -f (b :: y))
      rw [E_add, E_neg, ← sub_eq_add_neg] at he
      refine he.trans ?_
      conv_rhs => rw [← E_const q x L]
      exact E_mono q x (fun y => by rw [← sub_eq_add_neg, abs_sub_comm]; exact hf [] y b)
    rw [E_cons, E_cons, List.length_cons, Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) q.pos.le)
      (mul_le_mul_of_nonneg_left (ih (hf.pre b)) q.s_pos.le)).trans ?_
    refine (binary_exp q ht' ?_).trans_eq ?_
    · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left he ht
    · congr 1
      unfold DeletionRate.s
      ring

structure Budget (q : DeletionRate) where
  b : ℕ
  a : ℝ
  L : ℝ
  ε : ℝ
  t : ℝ
  hb : 1 ≤ b
  ha : 0 < a
  ha' : a ≤ 1/4
  hL : 1 ≤ L
  hL' : -log a ≤ L
  he : 0 < ε
  he' : 4 * ε ≤ q.s
  ht : 0 < t
  ht' : t*L ≤ 1
  hsmall : b*(t*L)^2 ≤ t*ε/2
  hrate : 16 ≤ b*(C q * log 2)
  hcost : 2*(8*b*L*ε + 8*a) ≤ C q * log 2 / 2

theorem budget (q : DeletionRate) : Nonempty (Budget q) := by
  let H := C q * log 2
  have hH : 0 < H := mul_pos (infoRate_pos q.d q.pos.le q.lt_one) log_two
  obtain ⟨b,hb⟩ := exists_nat_gt (max 1 (16/H))
  have hb' : 1 ≤ (b:ℝ) := (le_max_left ..).trans hb.le
  have hb₀ : (0:ℝ) < b := by linarith
  let a := min (1/4) (H/128)
  have ha : 0 < a := by unfold a; positivity
  let L := max 1 (-log a)
  have hl : 1 ≤ L := le_max_left ..
  have hl' : 0 < L := by linarith
  let e := min (q.s/4) (H/(128*b*L))
  have hs := q.s_pos
  have he : 0 < e := by unfold e; positivity
  let t := min (1/L) (e/(2*b*L^2))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨⟨b,a,L,e,t,by exact_mod_cast hb',ha,min_le_left ..,hl,le_max_right ..,he,
    ?_,ht,?_,?_,?_,?_⟩⟩
  · linarith [show e ≤ q.s/4 from min_le_left ..]
  · exact (le_div_iff₀ hl').mp (min_le_left ..)
  · have e₁ := (le_div_iff₀ (by positivity : 0 < 2*b*L^2)).mp
      (show t ≤ e/(2*b*L^2) from min_le_right ..)
    linarith only [mul_le_mul_of_nonneg_left e₁ ht.le]
  · exact ((div_le_iff₀ hH).mp ((le_max_right ..).trans hb.le))
  · change _ ≤ H / 2
    have e₁ := (le_div_iff₀ (by positivity : 0 < 128*b*L)).mp
      (show e ≤ H/(128*b*L) from min_le_right ..)
    linarith only [e₁, show a ≤ H/128 from min_le_right .., hH]

namespace Budget

variable (B : Budget q)

def c : ℝ := B.t * B.ε / 2
def T (v : ℕ) : ℝ := 4*B.L*B.ε*v + B.L*(2*B.b+1)

theorem c_pos : 0 < B.c := div_pos (mul_pos B.ht B.he) (by norm_num)
theorem L_pos : 0 < B.L := lt_of_lt_of_le zero_lt_one B.hL
theorem T_pos (v : ℕ) : 0 < B.T v := by
  have := B.L_pos
  have := B.he
  unfold T
  positivity

def alarm (v : ℕ) (a : ℝ) : ℝ := if B.ε*v ≤ |a| then 1 else 0

theorem alarm_nn (v : ℕ) (a : ℝ) : 0 ≤ B.alarm v a := by unfold alarm; split <;> norm_num

theorem upper (v : ℕ) (x : Word) (hx : x.length ≤ B.b*v) {f : Word → ℝ} (hf : Lip B.L f) :
    E q x (fun y => exp (B.t*f y) / exp (B.t * (E q x f + B.ε*v))) ≤
      exp (-B.c*v) := by
  have h := mgf q hf B.ht.le B.ht' x
  simp only [E, div_eq_mul_inv, ← mul_assoc, ← sum_mul] at h ⊢
  rw [← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_sub, exp_le_exp]
  have h₁ : (x.length:ℝ) ≤ B.b*(v:ℝ) := by exact_mod_cast hx
  unfold c
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (B.t*B.L)),
    mul_le_mul_of_nonneg_right B.hsmall (Nat.cast_nonneg v)]

theorem alarm_cost (v : ℕ) (x : Word) (hx : x.length ≤ B.b*v)
    {f : Word → ℝ} (hf : Lip B.L f) :
    E q x (fun y => B.alarm v (f y - E q x f)) ≤ 2 * exp (-B.c*v) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (B.upper v x hx hf) (B.upper v x hx hf.neg))
  rw [← E_add]
  apply E_mono
  intro y
  simp only [alarm, E_neg]
  split
  next h =>
    rcases le_abs.mp h with h | h
    · exact le_add_of_le_of_nonneg ((one_le_div (exp_pos _)).mpr (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) B.ht.le))) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) ((one_le_div (exp_pos _)).mpr
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) B.ht.le)))
  · positivity

theorem count_cost (v : ℕ) (x : Word) (hx : x.length ≤ B.b*v) :
    E q x (fun y => B.alarm v (y.length - q.s*x.length)) ≤ 2 * exp (-B.c*v) := by
  have h : Lip B.L (fun y => y.length) := by
    intro l r b
    simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_sub_add_left_eq_sub, add_sub_cancel_left, abs_one]
    exact B.hL
  simpa only [E_length] using B.alarm_cost v x hx h

def cell (i v : ℕ) (x : Word) := slice (i*v) v x

theorem cell_length {x : Word} {i v : ℕ} (h : i*v+v ≤ x.length) :
    (cell i v x).length = v := by simp only [cell, slice, List.length_take, List.length_drop]; omega

def guardCost (v : ℕ) (a : ℝ) : ℝ := if B.T v ≤ |a| then 1 else 0

theorem guard_nn (v : ℕ) (x : ℝ) : 0 ≤ B.guardCost v x := by
  unfold guardCost; split <;> norm_num

theorem guard_bound (v k i : ℕ) (hi : i < B.b) (hv : |q.s*v - k| ≤ 1)
    (x y : Word) (hx : x.length = i*v) (hy : y.length = v)
    {f : Word → ℝ} (hf : Lip B.L f) (u w r : Word) :
    B.guardCost v (f (slice (i*k) k (u ++ (w ++ r))) - E q y f) ≤
      B.alarm v (u.length - q.s*x.length) +
      B.alarm v (w.length - q.s*y.length) + B.alarm v (f w - E q y f) := by
  have hs := hf.chunk B.L_pos.le u w r (i*k) k
  have hu : |(u.length:ℝ) - ↑(i*k)| ≤ |(u.length:ℝ) - q.s*x.length| + B.b := by
    refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
    rw [hx, Nat.cast_mul, Nat.cast_mul, mul_left_comm, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg i)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hv).trans (Nat.cast_le.mpr hi.le)
  have hw : |(w.length:ℝ) - k| ≤ |(w.length:ℝ) - q.s*y.length| + 1 := by
    rw [hy]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hv)
  have e := abs_sub_le (f (slice (i*k) k (u ++ (w ++ r)))) (f w) (E q y f)
  have hl := B.L_pos
  have he := B.he
  have hL := B.hL
  unfold guardCost alarm
  split_ifs <;> norm_num1
  all_goals
    unfold T at *
    rename_i h₁ h₂ h₃ h₄
    linarith only [e, hs, h₁, h₄, mul_le_mul_of_nonneg_left hu hl.le,
      mul_le_mul_of_nonneg_left hw hl.le, mul_lt_mul_of_pos_left (lt_of_not_ge h₂) hl,
      mul_lt_mul_of_pos_left (lt_of_not_ge h₃) hl, mul_le_mul_of_nonneg_right hL
      (mul_nonneg he.le (Nat.cast_nonneg v))]

theorem guard_cost (v k i : ℕ) (hi : i < B.b) (hv : |q.s*v - k| ≤ 1)
    (x : Word) (hx : B.b*v ≤ x.length) {f : Word → ℝ} (hf : Lip B.L f) :
    E q x (fun w => B.guardCost v (f (slice (i*k) k w) - E q (cell i v x) f)) ≤
      6 * exp (-B.c*v) := by
  have e : i*v+v ≤ B.b*v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hi
  let u := x.take (i*v)
  let w := cell i v x
  let z := x.drop (i*v+v)
  have hu : u.length = i*v := by rw [List.length_take]; omega
  have hw : w.length = v := cell_length (e.trans hx)
  have h₁ : u.length ≤ B.b*v := by omega
  have h₂ : w.length ≤ B.b*v := by omega
  have hx' : x = u ++ (w ++ z) := by
    unfold u w cell slice z
    rw [List.drop_take_append_drop, List.take_append_drop]
  change E q x (fun t => B.guardCost v (f (slice (i*k) k t) - E q w f)) ≤ _
  conv_lhs => arg 2; rw [hx']
  rw [E_append]
  refine le_trans (b := E q u (fun a => E q w (fun d =>
    B.alarm v (a.length - q.s*u.length) + B.alarm v (d.length - q.s*w.length) +
      B.alarm v (f d - E q w f)))) ?_ ?_
  · apply E_mono
    intro a
    rw [E_append]
    apply E_mono
    intro d
    exact (E_mono q z (fun r => B.guard_bound v k i hi hv u w hu hw hf a d r)).trans_eq
      (E_const q z _)
  · simp only [E_add, E_const]
    linarith only [B.count_cost v u h₁, B.count_cost v w h₂, B.alarm_cost v w h₂ hf]

def orient (o : Bool) (x : Word) := if o then x.reverse else x

@[simp] theorem orient_length (o : Bool) (x : Word) : (orient o x).length = x.length := by
  cases o <;> simp [orient]

theorem window_eq {m i v : ℕ} (x : BitWord m) (h : i+v ≤ m) :
    List.ofFn (window m i v x) = slice i v (List.ofFn x) := by
  apply List.ext_getElem
  · simp only [slice, List.length_take, List.length_drop, List.length_ofFn]; omega
  intro j hj _
  rw [List.length_ofFn] at hj
  simp only [slice, List.getElem_ofFn, List.getElem_take, List.getElem_drop, window,
    dite_eq_left (show i+j < m by omega)]

def FitsCell (o : Bool) (v : ℕ) (z u : Word) : Prop :=
  ∀ i, i < B.b → Near q B.L (B.b*(2*B.T v)) (cell i v (orient o u)) z

theorem near_cell {o : Bool} {v : ℕ} {z u : Word} (h : B.FitsCell o v z u)
    (hu : u.length = B.b*v) (i : ℕ) (hi : i < B.b) :
    Near q (-log B.a) (B.b*(2*B.T v)) (cell i v u) (orient o z) := by
  intro f hf
  have hf' : Lip B.L f := fun l r c => (hf l r c).trans B.hL'
  cases o with
  | false => exact h i hi f hf'
  | true =>
    have h' := h (B.b-(i+1)) (by omega) _ hf'.rev
    have e : cell (B.b-(i+1)) v u.reverse = (cell i v u).reverse := by
      have hv : i*v+v ≤ B.b*v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hi
      rw [cell, cell, slice, slice, List.drop_reverse, List.take_reverse, hu,
        Nat.sub_mul, Nat.succ_mul, Nat.sub_sub_self hv, List.length_take, hu, min_eq_left hv,
        Nat.add_sub_cancel, List.take_drop]
    change |E q (cell (B.b-(i+1)) v u.reverse) _ - _| ≤ _ at h'
    rw [e, E_reverse] at h'
    simp only [List.reverse_reverse] at h'
    simpa only [orient, ↓reduceIte, E_reverse] using h'

theorem segment_bill (q : DeletionRate) {m : ℕ} (V : Law (BitWord m)) (b v : ℕ) :
    I q (segment V 0 (b*v)) ≤ ∑ i ∈ range b, I q (segment V (i*v) v) := by
  induction b with
  | zero =>
    rw [range_zero, sum_empty]
    exact (I_le q _).trans (by simp)
  | succ b ih =>
    rw [Nat.succ_mul, sum_range_succ]
    exact (segment_split q V 0 (b*v) v).trans (by rw [zero_add]; exact add_le_add ih le_rfl)

theorem supported_map {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (V : Law α) (f : α → β) {y : β} (hy : (V.map f).mass y ≠ 0) :
    ∃ x, V.mass x ≠ 0 ∧ f x = y := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ x, if f x = y then V.mass x else 0) ≠ 0 from hy)
  by_cases e : f x = y
  · exact ⟨x, by simpa [e] using hx, e⟩
  · simp [e] at hx

def loss : ℝ := B.b * (2*(B.b*(2*(B.L*(2*B.b+1))) + 8*B.a)) + 1 + log B.b

theorem repeated {o : Bool} {v : ℕ} {z : Word} (hz : z.length = v)
    (V : Law (BitWord (B.b*v))) (hV : ∀ x, V.mass x ≠ 0 → B.FitsCell o v z (List.ofFn x)) :
    I q V * log 2 ≤ (B.b:ℝ)*v*(C q * log 2)/2 +
      B.b * (2*(B.b*(2*(B.L*(2*B.b+1))) + 8*B.a)) := by
  have hs := segment_bill q V B.b v
  rw [segment_full] at hs
  have h (i : ℕ) (hi : i ∈ range B.b) :
      I q (segment V (i*v) v) * log 2 ≤ 2 * (B.b*(2*B.T v) + 8*B.a*(v+1:ℝ)) := by
    have hi' := mem_range.mp hi
    apply low_information B.ha B.ha' (orient o z) (by simpa)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := supported_map V (window _ (i*v) v) hy
    rw [window_eq _ (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hi')]
    exact B.near_cell (hV x hx) List.length_ofFn i hi'
  have hh := sum_le_sum h
  rw [← sum_mul, sum_const, card_range, nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_right hs log_two.le).trans (hh.trans ?_)
  unfold T
  linarith only [mul_le_mul_of_nonneg_left B.hcost
    (show 0 ≤ (B.b:ℝ)*v by positivity)]

open scoped Classical in
theorem rare {μ : StationaryLaw} (hμ : Optimal q μ) (o : Bool) (v : ℕ) (z : Word)
    (hz : z.length = v) :
    μ.mean (B.b*v) (fun u => if B.FitsCell o v z u then 1 else 0) ≤ exp (B.loss/2 - 3*v) := by
  let V := μ.block (B.b*v)
  let F := fun x : BitWord (B.b*v) => B.FitsCell o v z (List.ofFn x)
  let p := eventMass V F
  have he : μ.mean (B.b*v) (fun u => if B.FitsCell o v z u then 1 else 0) = p := by
    rw [StationaryLaw.mean_apply, ← sum_words_fn (B.b*v)
      (fun u => μ u * if B.FitsCell o v z u then 1 else 0)]
    simp only [p, V, F, eventMass, StationaryLaw.block, mul_ite, mul_one, mul_zero]
  rw [he]
  rcases le_or_gt p 0 with hp | hp
  · exact hp.trans (exp_pos _).le
  obtain ⟨U,hU,hF⟩ := condition V F hp
  have h := rare_nats hμ U hp (eventMass_le V F) hU
  have hb : 1 ≤ (B.b:ℝ) := by exact_mod_cast B.hb
  have hl : log (1+(↑(B.b*v):ℝ)) ≤ log B.b + v := by
    rw [Nat.cast_mul]
    have e := log_le_log (by positivity : 0 < 1+(B.b:ℝ)*v)
      (show 1+(B.b:ℝ)*v ≤ B.b*(1+(v:ℝ)) by linarith)
    rw [log_mul (by linarith) (by positivity)] at e
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+(v:ℝ))]
  rw [← log_le_log_iff hp (exp_pos _), log_exp]
  have hu := B.repeated (o := o) hz U hF
  rw [Nat.cast_mul] at hl h
  unfold loss
  linarith only [h, hu, hl, mul_le_mul_of_nonneg_right B.hrate (Nat.cast_nonneg v),
    Nat.cast_nonneg (α := ℝ) v]

def strip (o : Bool) (m : ℕ) (x : Word) := orient o ((orient o x).take m)

theorem mean_strip (μ : StationaryLaw) (o : Bool) {n m : ℕ} (h : m ≤ n) (f : Word → ℝ) :
    μ.mean n (fun x => f (strip o m x)) = μ.mean m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  cases o with
  | false =>
    rw [StationaryLaw.mean_apply, sum_words_add, StationaryLaw.mean_apply]
    apply sum_congr rfl
    intro x hx
    have he (y : Word) : strip false m (x ++ y) = x := by
      simpa only [strip, orient, Bool.false_eq_true, ↓reduceIte, mem_words.mp hx]
        using (List.take_left (l₁ := x) (l₂ := y))
    simp only [he, ← sum_mul, μ.sum_suffix]
  | true =>
    rw [Nat.add_comm, StationaryLaw.mean_apply, sum_words_add, sum_comm, StationaryLaw.mean_apply]
    apply sum_congr rfl
    intro y hy
    have he (x : Word) : strip true m (x ++ y) = y := by
      simp only [strip, orient, ↓reduceIte, List.take_reverse, List.reverse_reverse,
        List.length_append, mem_words.mp hy, Nat.add_sub_cancel, List.drop_left]
    simp only [he, ← sum_mul, μ.sum_prefix]

open scoped Classical in
def bad (o : Bool) (v : ℕ) (x : Word) : ℝ :=
  if B.b*v ≤ x.length then
    ∑ z ∈ words v, if B.FitsCell o v z (strip o (B.b*v) x) then 1 else 0
  else 0

theorem bad_nn (o : Bool) (v : ℕ) (x : Word) : 0 ≤ B.bad o v x := by
  unfold bad
  split
  · exact sum_nonneg (fun _ _ => by split <;> norm_num)
  · exact le_rfl

open scoped Classical in
theorem bad_mean {μ : StationaryLaw} (hμ : Optimal q μ) (o : Bool) (n v : ℕ) :
    μ.mean n (B.bad o v) ≤ exp (B.loss/2 - v) := by
  by_cases hn : B.b*v ≤ n
  · let f (u : Word) := ∑ z ∈ words v, if B.FitsCell o v z u then (1:ℝ) else 0
    have h : μ.mean n (B.bad o v) = μ.mean (B.b*v) f := by
      rw [← mean_strip μ o hn, StationaryLaw.mean_apply, StationaryLaw.mean_apply]
      exact sum_congr rfl (fun x hx => by simp only [bad, mem_words.mp hx, ite_eq_left hn, f])
    rw [h, StationaryLaw.mean_apply]
    simp only [f, mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (fun z hz => B.rare hμ o v z (mem_words.mp hz))).trans ?_
    rw [sum_const, nsmul_eq_mul, card_words, Nat.cast_pow, Nat.cast_ofNat,
      ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg v), Nat.cast_nonneg (α := ℝ) v]
  · exact (μ.mean_le n (c := 0) (fun x hx => by simp [bad, hx, hn])).trans (exp_pos _).le

open scoped Classical in
theorem exists_far {o : Bool} {v : ℕ} {x : Word} (hx : B.b*v ≤ x.length)
    (hg : B.bad o v x < 1) :
    ∃ i, i+1 < B.b ∧ ∃ f, Lip B.L f ∧
      2*B.T v < |E q (cell (i+1) v (orient o x)) f - E q (cell i v (orient o x)) f| := by
  by_contra! hf
  let z := cell 0 v (orient o x)
  have hz : z ∈ words v := mem_words.mpr (cell_length (by
    rw [orient_length, zero_mul, zero_add]; exact (Nat.le_mul_of_pos_left v B.hb).trans hx))
  have hc : B.FitsCell o v z (strip o (B.b*v) x) := by
    intro i hi f h
    have near (j : ℕ) (hj : j < B.b) :
        |E q (cell j v (orient o x)) f - E q z f| ≤ j * (2*B.T v) := by
      induction j with
      | zero => simp [z]
      | succ j ih =>
        rw [Nat.cast_succ]
        exact (abs_sub_le _ _ _).trans
          ((add_le_add (hf j hj f h) (ih (by omega))).trans_eq (by ring))
    have ht : orient o (strip o (B.b*v) x) = (orient o x).take (B.b*v) := by
      cases o <;> simp [orient, strip]
    have he : i*v+v ≤ B.b*v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right v hi
    rw [ht, cell, slice, List.drop_take, List.take_take,
      min_eq_left (show v ≤ B.b*v-i*v by omega)]
    exact (near i hi).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
      (mul_nonneg (by norm_num) (B.T_pos v).le))
  unfold bad at hg
  rw [ite_eq_left hx] at hg
  exact hg.not_ge ((show (1:ℝ) ≤ (if B.FitsCell o v z (strip o (B.b*v) x) then 1 else 0)
    by rw [ite_eq_left hc]).trans (single_le_sum
      (f := fun z => if B.FitsCell o v z (strip o (B.b*v) x) then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hz))

/-- A test on just the controlled output. If a second output differs by
`k` initial letters, at least one of the two tests must fire. -/
theorem detector (o : Bool) (k v : ℕ) (hv : |q.s*v - k| ≤ 1) (hs : q.s*v ≤ 2*k)
    (x : Word) :
    ∃ g : Word → ℝ, (∀ y, 0 ≤ g y) ∧
      (∀ y z : Word, (orient o y).drop k = orient o z → y.length = z.length+k →
        1 ≤ g y + g z) ∧
      E q x g ≤ B.bad o v x + 12 * exp (-B.c*v) := by
  have h₀ := B.bad_nn o v x
  by_cases hg : 1 ≤ B.bad o v x
  · exact ⟨fun _ => 1, fun _ => zero_le_one, fun _ _ _ _ => by norm_num, by
      rw [E_const]; exact hg.trans (le_add_of_nonneg_right (by positivity))⟩
  by_cases hx : B.b*v ≤ x.length
  · obtain ⟨i,hi,f,hf,h⟩ := B.exists_far hx (lt_of_not_ge hg)
    let u := orient o x
    let test (j : ℕ) (y : Word) := B.guardCost v
      (f (slice (j*k) k y) - E q (cell j v u) f)
    refine ⟨fun y => test i (orient o y) + test (i+1) (orient o y),
      fun _ => add_nonneg (B.guard_nn ..) (B.guard_nn ..), ?_, ?_⟩
    · intro y z he _
      have hd : slice ((i+1)*k) k (orient o y) = slice (i*k) k (orient o z) := by
        rw [← he, slice, slice, List.drop_drop, Nat.succ_mul, Nat.add_comm (i*k)]
      have h₁ : 1 ≤ test (i+1) (orient o y) + test i (orient o z) := by
        have h₂ := abs_sub_le (E q (cell (i+1) v u) f) (f (slice (i*k) k (orient o z)))
          (E q (cell i v u) f)
        rw [abs_sub_comm (E q (cell (i+1) v u) f) (f (slice (i*k) k (orient o z)))] at h₂
        unfold test guardCost
        rw [hd]
        change 2*B.T v < |E q (cell (i+1) v u) f - E q (cell i v u) f| at h
        split_ifs <;> linarith
      have h₂ : 0 ≤ test i (orient o y) := B.guard_nn ..
      have h₃ : 0 ≤ test (i+1) (orient o z) := B.guard_nn ..
      linarith only [h₁,h₂,h₃]
    · have hu : B.b*v ≤ u.length := by simpa [u]
      have e (j : ℕ) : E q x (fun y => test j (orient o y)) = E q u (test j) := by
        cases o <;> simp only [u, orient, Bool.false_eq_true, ↓reduceIte, E_reverse]
      rw [E_add, e, e]
      have h₁ : E q u (test i) ≤ 6*exp (-B.c*v) := B.guard_cost v k i (by omega) hv u hu hf
      have h₂ : E q u (test (i+1)) ≤ 6*exp (-B.c*v) := B.guard_cost v k (i+1) hi hv u hu hf
      linarith only [h₀,h₁,h₂]
  · refine ⟨fun y => B.alarm v (y.length - q.s*x.length), fun _ => B.alarm_nn .., ?_, ?_⟩
    · intro y z _ he
      dsimp only
      rw [he, Nat.cast_add]
      have hs' := mul_le_mul_of_nonneg_right B.he' (Nat.cast_nonneg v)
      unfold alarm
      split_ifs <;> norm_num1
      rename_i h₁ h₂
      linarith [(abs_lt.mp (lt_of_not_ge h₁)).2, (abs_lt.mp (lt_of_not_ge h₂)).1]
    · exact (B.count_cost v x (by omega)).trans (by linarith only [h₀, exp_pos (-B.c*v)])

def θ := min 1 B.c / 2

theorem θ_pos : 0 < B.θ := div_pos (lt_min one_pos B.c_pos) (by norm_num)

def D := (exp (B.loss/2) + 12) * (1 - exp (-B.θ))⁻¹

theorem series {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ k ∈ range n, exp (-r*k) ≤ (1 - exp (-r))⁻¹ := by
  have h := exp_pos (-r)
  have h' : exp (-r) < 1 := exp_lt_one_iff.mpr (by linarith)
  simp_rw [mul_comm (-r), exp_nat_mul]
  exact ((summable_geometric_of_lt_one h.le h').sum_le_tsum _ (fun i _ =>
    pow_nonneg h.le _)).trans_eq (tsum_geometric_of_lt_one h.le h')

theorem detect_all {μ : StationaryLaw} (hμ : Optimal q μ) (o : Bool) (n N : ℕ) :
    ∃ g : Word → Word → ℝ, (∀ x y, 0 ≤ g x y) ∧
      (∀ x y z : Word, ∀ k : ℕ, k ≤ N → (orient o y).drop k = orient o z →
        y.length = z.length+k → exp (B.θ*k) ≤ g x y + g x z) ∧
      μ.mean n (fun x => E q x (g x)) ≤ B.D := by
  let v (k : ℕ) := ⌈(k:ℝ)/q.s⌉₊
  have hv (k : ℕ) : (k:ℝ) ≤ q.s*v k ∧ q.s*v k ≤ k+q.s := by
    constructor
    · rw [mul_comm, ← div_le_iff₀ q.s_pos]
      exact Nat.le_ceil _
    · have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg k) q.s_pos.le)
      have h' := mul_lt_mul_of_pos_right h q.s_pos
      rw [add_mul, one_mul, div_mul_cancel₀ _ q.s_pos.ne'] at h'
      exact (mul_comm _ _).trans_le h'.le
  have hs : q.s ≤ 1 := sub_le_self _ q.pos.le
  have h₁ (k) : |q.s*v k-k| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hv k).1)]
    linarith [(hv k).2]
  have h₂ (k) : q.s*v k ≤ 2*k := by
    cases k with
    | zero => simp [v]
    | succ k =>
      have he := (hv (k+1)).2
      push_cast at he ⊢
      linarith [Nat.cast_nonneg (α := ℝ) k]
  choose G hG using fun k x => B.detector o k (v k) (h₁ k) (h₂ k) x
  let g (x y : Word) := ∑ k ∈ range (N+1), exp (B.θ*k) * G k x y
  refine ⟨g, fun x y => sum_nonneg fun k _ =>
    mul_nonneg (exp_pos _).le ((hG k x).1 _), ?_, ?_⟩
  · intro x y z k hk he hl
    unfold g
    rw [← sum_add_distrib]
    have h := (hG k x).2.1 y z he hl
    refine le_trans ?_ (single_le_sum (fun i _ => add_nonneg
      (mul_nonneg (exp_pos _).le ((hG i x).1 y)) (mul_nonneg (exp_pos _).le ((hG i x).1 z)))
      (mem_range.mpr (Nat.lt_succ_of_le hk)))
    rw [← mul_add]
    exact le_mul_of_one_le_right (exp_pos _).le h
  have hm (k : ℕ) : μ.mean n (fun x => E q x (G k x)) ≤
      exp (B.loss/2 - v k) + 12 * exp (-B.c*v k) := by
    have he := sum_le_sum (s := words n) (fun x _ =>
      mul_le_mul_of_nonneg_left (hG k x).2.2 (μ.nonneg x))
    simp only [mul_add, sum_add_distrib, ← sum_mul, μ.total, one_mul] at he
    exact he.trans (add_le_add (B.bad_mean hμ o n (v k)) le_rfl)
  have ht (k : ℕ) : exp (B.θ*k) * μ.mean n (fun x => E q x (G k x)) ≤
      (exp (B.loss/2)+12)*exp (-B.θ*k) := by
    have hk : (k:ℝ) ≤ v k := (hv k).1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs)
    have e₁ : 2*B.θ ≤ 1 := by unfold θ; linarith [min_le_left 1 B.c]
    have e₂ : 2*B.θ ≤ B.c := by unfold θ; linarith [min_le_right 1 B.c]
    refine (mul_le_mul_of_nonneg_left (hm k) (exp_pos _).le).trans ?_
    rw [mul_add, add_mul, mul_left_comm _ (12:ℝ), ← exp_add, ← exp_add, ← exp_add]
    refine add_le_add (exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (by norm_num))
    · linarith only [hk, mul_le_mul_of_nonneg_right e₁ (Nat.cast_nonneg k)]
    · linarith only [mul_le_mul_of_nonneg_left hk B.c_pos.le,
        mul_le_mul_of_nonneg_right e₂ (Nat.cast_nonneg k)]
  have he : μ.mean n (fun x => E q x (g x)) =
      ∑ k ∈ range (N+1), exp (B.θ*k) * μ.mean n (fun x => E q x (G k x)) := by
    have aux (x : Word) : E q x (g x) =
        ∑ k ∈ range (N+1), exp (B.θ*k)*E q x (G k x) := by
      simp only [E, g, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl fun y _ => mul_left_comm ..)
    simp only [StationaryLaw.mean_apply, aux, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => sum_congr rfl fun x _ => mul_left_comm ..)
  rw [he]
  refine (sum_le_sum (fun k _ => ht k)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (series B.θ_pos _) (by positivity)

end Budget

end Alignment

namespace Trace

open Real

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- Conditional laws on a finite fibre. Together with a second independent
draw in the fibre this implements the equal-output reweighting. -/
theorem disintegrate (P : Law α) (f : α → β) :
    ∃ K : β → Law α, (P.map f).mix K = P ∧
      P.entropy = (P.map f).entropy + ∑ y, (P.map f).mass y * (K y).entropy ∧
      ∀ y x, (P.map f).mass y * (K y).mass x = if f x = y then P.mass x else 0 := by
  classical
  let F := P.map f
  have c (y : β) : ∃ R : Law α, ∀ x, F.mass y * R.mass x =
      if f x = y then P.mass x else 0 := by
    rcases (F.nonneg y).eq_or_lt with h | h
    · refine ⟨P, fun x => ?_⟩
      rw [← h, zero_mul]
      split
      next he =>
        subst y
        exact le_antisymm (P.nonneg x) ((P.map_mass_ge f x).trans_eq h.symm)
      · rfl
    let R : Law α := {
      mass := fun x => (if f x = y then P.mass x else 0) / F.mass y
      nonneg := fun _ => div_nonneg (by split; exact P.nonneg _; exact le_rfl) h.le
      total := by
        simp only [div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ h.ne' }
    exact ⟨R, fun _ => mul_div_cancel₀ _ h.ne'⟩
  choose K hK using c
  refine ⟨K, ?_, ?_, hK⟩
  · ext x
    change ∑ y, F.mass y * (K y).mass x = P.mass x
    simp [hK]
  · have he : F.joint K = P.map (fun x => (f x,x)) := by
      ext z
      obtain ⟨y,x⟩ := z
      change F.mass y * (K y).mass x = _
      rw [hK]
      simp [Law.map, and_comm, ite_and]
    rw [← Law.entropy_joint, show P.map f = F from rfl, he,
      Law.entropy_map_injective _ _ (fun _ _ e => (Prod.mk.inj e).2)]

theorem kraft_on (P : Law α) (s : Finset α) (h : ∀ x, P.mass x ≠ 0 → x ∈ s)
    (f : α → ℝ) {r : ℝ} (hc : ∑ i ∈ s, exp (-f i) ≤ exp r) :
    P.entropy ≤ (∑ i, P.mass i * f i) + r := by
  classical
  have restrict (g : α → ℝ) : ∑ i ∈ s, P.mass i * g i = ∑ i, P.mass i * g i :=
    sum_subset (subset_univ _) (fun i _ hi => by
      rw [not_ne_iff.mp (mt (h i) hi), zero_mul])
  have ht : ∑ i ∈ s, P.mass i = 1 := by simpa [P.total] using restrict (fun _ => 1)
  have hh := sum_le_sum (s := s) fun i _ =>
    Law.gibbs_term _ _ (P.nonneg i) (exp_pos (-(f i+r)))
  simp only [log_exp, sub_neg_eq_add, mul_add, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ht, P.total, one_mul, restrict] at hh
  simp only [neg_add, exp_add, ← sum_mul] at hh
  rw [exp_neg, ← div_eq_mul_inv] at hh
  unfold Law.entropy
  linarith only [hh, (div_le_one (exp_pos r)).mpr hc]

theorem avg_affine (P : Law α) (a b : ℝ) (F : α → ℝ) :
    ∑ x, P.mass x * (a + b * F x) = a + b * ∑ x, P.mass x * F x := by
  rw [mul_sum]
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
  exact congrArg (a + ·) (sum_congr rfl fun _ _ => mul_left_comm ..)

theorem entropy_avg (P : Law α) (F : α → ℝ) {a b : ℝ}
    (h : ∀ x, P.mass x ≠ 0 → P.entropy ≤ a + b*F x) :
    P.entropy ≤ a + b * ∑ x, P.mass x * F x := by
  have e := sum_le_sum (s := univ) fun x _ => show
      P.mass x * P.entropy ≤ P.mass x * (a + b*F x) by
    by_cases hx : P.mass x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x)
  rwa [avg_affine, ← sum_mul, P.total, one_mul] at e

end Trace

namespace Alignment

open Trace Real Budget

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
  {n m : ℕ} {q : DeletionRate} {μ : StationaryLaw}

def distN (i j : ℕ) := (i-j) + (j-i)

omit [Fintype α] in
private theorem geometric_code (s : Finset α) (l : α → ℕ) (b : ℕ)
    (hb : ∀ x, l x ≤ b) (hi : Set.InjOn l s) (j : ℕ) (hj : j ≤ b)
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ x ∈ s, exp (-(t⁻¹ * distN (l x) j)) ≤ exp (log (4*t)) := by
  classical
  have ht' := zero_lt_one.trans_le ht
  let f (x : α) := (decide (l x ≤ j), distN (l x) j)
  let A := (univ : Finset Bool) ×ˢ range (b+1)
  have hu : s.image f ⊆ A := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    simp only [A, f, mem_product, mem_univ, true_and, mem_range, distN]
    have := hb x
    omega
  have hf : Set.InjOn f s := by
    intro x hx y hy he
    apply hi hx hy
    simp only [f, distN, Prod.mk.injEq, decide_eq_decide] at he
    omega
  let g (p : Bool × ℕ) := exp (-(t⁻¹*p.2))
  change ∑ x ∈ s, g (f x) ≤ _
  rw [← sum_image hf]
  refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [exp_log (by positivity)]
  simp only [A, sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, ← neg_mul]
  have e := series (inv_pos.mpr ht') (b+1)
  have ht₁ := exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr ht'))
  have ht₂ : (1 - exp (-t⁻¹))⁻¹ ≤ t+1 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr ht₁), exp_neg]
    have h := add_one_le_exp t⁻¹
    have h' : (t+1)*(exp t⁻¹)⁻¹ ≤ t := by
      rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have := mul_le_mul_of_nonneg_left h ht'.le
      rw [mul_add, mul_inv_cancel₀ ht'.ne'] at this
      linarith
    linarith
  linarith

private theorem fiber_bound (P : Law α) (l : α → ℕ) (G : α → ℝ) (b : ℕ)
    (hb : ∀ x, l x ≤ b) (s : Finset α) (hi : Set.InjOn l s)
    (hs : ∀ x, P.mass x ≠ 0 → x ∈ s)
    {θ w t : ℝ} (hθ : 0 < θ) (hw : 0 < w) (ht : 1 ≤ t)
    (h : ∀ x ∈ s, ∀ y ∈ s, exp (θ*distN (l x) (l y)) ≤ G x + G y) :
    P.entropy ≤ log (4*t) + t⁻¹ / θ * (log (1/w) + 2*w * ∑ x, P.mass x * G x) := by
  let r := t⁻¹ / θ
  have hr : 0 < r := div_pos (inv_pos.mpr (zero_lt_one.trans_le ht)) hθ
  let M := ∑ x, P.mass x * G x
  have bound : P.entropy ≤ log (4*t) + r*(log (1/w)+w*M) + (r*w)*M := by
    apply entropy_avg P G
    intro y hy
    have h₁ := kraft_on P s hs (fun x => t⁻¹ * distN (l x) (l y))
      (geometric_code s l b hb hi (l y) (hb y) ht)
    have he (x) : P.mass x * (t⁻¹ * distN (l x) (l y)) ≤
        P.mass x * (r * (log (1/w) + w*(G x+G y))) := by
      by_cases hx : P.mass x = 0
      · simp [hx]
      have hb' := mul_le_mul_of_nonneg_left (h x (hs x hx) y (hs y hy)) hw.le
      have he := log_le_sub_one_of_pos (mul_pos hw (exp_pos (θ*distN (l x) (l y))))
      rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at he
      rw [one_div, log_inv]
      apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
      have hd : t⁻¹ = r*θ := (div_mul_cancel₀ t⁻¹ hθ.ne').symm
      rw [hd, mul_assoc r θ]
      exact mul_le_mul_of_nonneg_left (by linarith only [he,hb']) hr.le
    have h₂ := sum_le_sum (s := univ) (fun x _ => he x)
    have h₃ : (∑ x, P.mass x * (r * (log (1/w) + w*(G x+G y)))) =
        r * (log (1/w) + w*(M+G y)) := by
      rw [show (fun x => P.mass x * (r * (log (1/w) + w*(G x+G y)))) =
        (fun x => P.mass x * (r * (log (1/w) + w*G y) + (r*w)*G x)) by funext x; ring,
        avg_affine]
      unfold M
      ring
    rw [h₃] at h₂
    unfold M at *
    linarith only [h₁,h₂]
  unfold M r at bound
  linarith only [bound]

/-- Reweighting by the common output. The outer draw of a centre and the
inner draw being encoded are independent conditional on this output. -/
theorem posterior_bound (P : Law α) (f : α → β) (l : α → ℕ) (G : α → ℝ) (b : ℕ)
    (hb : ∀ x, l x ≤ b) (hi : ∀ x y, f x = f y → l x = l y → x = y)
    {θ w t : ℝ} (hθ : 0 < θ) (hw : 0 < w) (ht : 1 ≤ t)
    (h : ∀ x y, f x = f y → exp (θ*distN (l x) (l y)) ≤ G x + G y) :
    P.entropy - (P.map f).entropy ≤
      log (4*t) + t⁻¹ / θ * (log (1/w) + 2*w * ∑ x, P.mass x * G x) := by
  obtain ⟨K,hK,he,hp⟩ := disintegrate P f
  let F := P.map f
  have step (y) : F.mass y * (K y).entropy ≤ F.mass y *
      (log (4*t) + t⁻¹ / θ * (log (1/w) + 2*w * ∑ x, (K y).mass x * G x)) := by
    by_cases hy : F.mass y = 0
    · simp [hy]
    let s := univ.filter (fun x => f x = y)
    have hs (x) : x ∈ s ↔ f x = y := by simp [s]
    refine mul_le_mul_of_nonneg_left (fiber_bound _ l G b hb s ?_ ?_ hθ hw ht ?_)
      (F.nonneg y)
    · intro x hx z hz
      exact hi _ _ ((hs x).mp hx |>.trans ((hs z).mp hz).symm)
    · intro x hx
      apply (hs _).mpr
      by_contra hn
      exact mul_ne_zero hy hx ((hp y x).trans (ite_eq_right hn))
    · intro x hx z hz
      exact h _ _ ((hs x).mp hx |>.trans ((hs z).mp hz).symm)
  have hs := sum_le_sum (s := univ) (fun y _ => step y)
  have hm := Law.mix_expectation (P.map f) K G
  rw [hK] at hm
  rw [he, add_sub_cancel_left, hm]
  rw [avg_affine F _ _ (fun y => log (1/w) + 2*w * ∑ x, (K y).mass x * G x),
    avg_affine F _ _ (fun y => ∑ x, (K y).mass x * G x)] at hs
  exact hs

def side (o : Bool) (x : Output m × Output n) : Word := if o then x.1.val else x.2.val

theorem side_bound (o : Bool) (x : Output m × Output n) :
    (side o x).length ≤ m+n := by
  have h := x.1.property
  have h' := x.2.property
  cases o <;> simp [side] <;> omega

theorem side_order (o : Bool) {x y : Output m × Output n} (h : join x = join y)
    {k : ℕ} (hl : (side o x).length = (side o y).length+k) :
    (orient o (side o x)).drop k = orient o (side o y) := by
  have he : (side (!o) x).length + (side o x).length =
      (side (!o) y).length + (side o y).length := by
    have e : x.1.val ++ x.2.val = y.1.val ++ y.2.val := congrArg Subtype.val h
    have d := congrArg List.length e
    simp only [List.length_append] at d
    cases o <;> simp only [side, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have hh : orient o (side (!o) x) ++ orient o (side o x) =
      orient o (side (!o) y) ++ orient o (side o y) := by
    have e : x.1.val ++ x.2.val = y.1.val ++ y.2.val := congrArg Subtype.val h
    cases o
    · exact e
    · simpa [orient, side] using congrArg List.reverse e
  have hh' := congrArg (List.drop (orient o (side (!o) y)).length) hh
  rw [List.drop_left, List.drop_append, orient_length, orient_length,
    List.drop_eq_nil_of_le (by rw [orient_length]; omega),
    List.nil_append, show (side (!o) y).length - (side (!o) x).length = k by omega] at hh'
  exact hh'

theorem side_inj (o : Bool) (x y : Output m × Output n) (h : join x = join y)
    (hl : (side o x).length = (side o y).length) : x = y := by
  apply join_count_injective
  refine Prod.ext h (Fin.ext ?_)
  change x.1.val.length = y.1.val.length
  have e : x.1.val ++ x.2.val = y.1.val ++ y.2.val := congrArg Subtype.val h
  have d := congrArg List.length e
  simp only [List.length_append] at d
  cases o <;> simp only [side, Bool.false_eq_true, ↓reduceIte] at hl <;> omega

omit [DecidableEq β] in
theorem pair_entropy (P : Law α) (Q : Law β) :
    (pair P Q).entropy = P.entropy + Q.entropy := by
  rw [pair, Law.entropy_joint, ← sum_mul, P.total, one_mul]

theorem split_cost (q : DeletionRate) (x : BitWord m) (y : BitWord n) :
    cut q m (List.ofFn (Fin.append x y)) * log 2 =
      (pair (row q x) (row q y)).entropy - ((pair (row q x) (row q y)).map join).entropy := by
  rw [List.ofFn_fin_append, cut, List.take_append_of_le_length (by simp),
    show (List.ofFn x).take m = List.ofFn x by simp, List.drop_append, List.length_ofFn,
    Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by simp), List.nil_append]
  change (H q _ / _ + H q _ / _ - H q _ / _) * _ = _
  rw [← add_div, ← sub_div, div_mul_cancel₀ _ log_two.ne', ← List.ofFn_fin_append, H_fn, H_fn,
    H_fn, pair_entropy, row, row, row, channel_append]

def rawSide (o : Bool) (x : BitWord (m+n)) : Word :=
  if o then List.ofFn (front m n x) else List.ofFn (back m n x)

theorem cut_control (B : Budget q) (o : Bool) (g : Word → Word → ℝ)
    (hg : ∀ x y z : Word, ∀ k : ℕ, k ≤ m+n → (orient o y).drop k = orient o z →
        y.length = z.length+k → exp (B.θ*k) ≤ g x y + g x z)
    {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t) (u : BitWord (m+n)) :
    cut q m (List.ofFn u) * log 2 ≤ log (4*t) + t⁻¹/B.θ *
      (log (1/w) + 2*w * E q (rawSide (m := m) (n := n) o u) (g (rawSide o u))) := by
  let x := front m n u
  let y := back m n u
  let a := rawSide (m := m) (n := n) o u
  let R := pair (row q x) (row q y)
  have he : ∑ z, R.mass z * g a (side o z) = E q a (g a) := by
    cases o
    · change _ = E q (List.ofFn y) _
      rw [E_fn]
      simp only [R, pair, Law.joint, Fintype.sum_prod_type, side, Bool.false_eq_true, ↓reduceIte]
      rw [sum_comm]
      simp only [← sum_mul, Law.total, one_mul]
    · change _ = E q (List.ofFn x) _
      rw [E_fn]
      simp only [R, pair, Law.joint, Fintype.sum_prod_type, side, ↓reduceIte, ← sum_mul, ← mul_sum,
        Law.total, mul_one]
  have step (z r : Output m × Output n) (h : join z = join r) :
      exp (B.θ*distN (side o z).length (side o r).length) ≤ g a (side o z) + g a (side o r) := by
    have hz := side_bound o z
    have hr := side_bound o r
    unfold distN
    rcases le_total (side o z).length (side o r).length with hl | hl
    · rw [add_comm (g a _)]
      exact hg a _ _ _ (by omega) (side_order o h.symm (by omega)) (by omega)
    · exact hg a _ _ _ (by omega) (side_order o h (by omega)) (by omega)
  have hh := posterior_bound R join (fun z => (side o z).length) (fun z => g a (side o z))
    (m+n) (side_bound o) (side_inj o) B.θ_pos hw ht step
  rw [he] at hh
  have e : Fin.append x y = u := Fin.append_castAdd_natAdd
  conv_lhs => rw [← e, split_cost]
  exact hh

theorem mean_control (B : Budget q) (P : Law (BitWord (m+n))) {w : ℝ}
    (h : Dom w (P.map (front m n)) (μ.block m) ∨ Dom w (P.map (back m n)) (μ.block n)) :
    ∃ (o : Bool), ∀ (F : Word → ℝ), (∀ x, 0 ≤ F x) →
      μ.mean (if o then m else n) F ≤ B.D →
      w * (∑ x, P.mass x * F (rawSide (m := m) (n := n) o x)) ≤ B.D := by
  have dom {r : ℕ} (f : BitWord (m+n) → BitWord r)
      (hf : Dom w (P.map f) (μ.block r)) (F : Word → ℝ) (hF : ∀ x, 0 ≤ F x) :
      w * (∑ x, P.mass x * F (List.ofFn (f x))) ≤ μ.mean r F := by
    rw [← Law.map_expectation _ f (fun x => F (List.ofFn x)), mul_sum,
      StationaryLaw.mean_apply, ← sum_words_fn r (fun x => μ x * F x)]
    exact sum_le_sum fun x _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hf x) (hF _)
  rcases h with h | h
  · exact ⟨true, fun F hF he => (dom _ h F hF).trans he⟩
  · exact ⟨false, fun F hF he => (dom _ h F hF).trans he⟩

theorem average_cut (B : Budget q) (hμ : Optimal q μ) (P : Law (BitWord (m+n)))
    {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t)
    (h : Dom w (P.map (front m n)) (μ.block m) ∨ Dom w (P.map (back m n)) (μ.block n)) :
    (∑ x, P.mass x * cut q m (List.ofFn x)) * log 2 ≤
      log (4*t) + t⁻¹/B.θ * (log (1/w) + 2*B.D) := by
  obtain ⟨o,ho⟩ := mean_control B P h
  obtain ⟨g,hg,hg',hG⟩ := B.detect_all hμ o (if o then m else n) (m+n)
  let F (x) := E q x (g x)
  have hF : ∀ x, 0 ≤ F x := fun x =>
    sum_nonneg fun y _ => mul_nonneg ((W q x).nonneg _) (hg x y.val)
  have hm := ho F hF hG
  let A := fun x => F (rawSide (m := m) (n := n) o x)
  have hh := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (cut_control (m := m) (n := n) B o g hg' hw ht x) (P.nonneg x)
  simp only [← mul_assoc (P.mass _) (cut _ _ _)] at hh
  rw [← sum_mul, avg_affine P _ _ (fun x => log (1/w) + 2*w*A x), avg_affine P _ _ A] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (div_nonneg (inv_nonneg.mpr (by linarith)) B.θ_pos.le)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

end Alignment

open Alignment

theorem cutBound (q : DeletionRate) : CutBound q := by
  obtain ⟨B⟩ := budget q
  refine ⟨(Real.log 4 + (Real.log 2 + 2*|B.D|)/B.θ) / Real.log 2, ?_⟩
  intro μ hμ m n P w hw hw' h
  let t := 1 + lg (1/w)
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg
    (Real.log_nonneg ((one_le_div hw).mpr hw')) log_two.le)
  have ht' := zero_lt_one.trans_le ht
  have ha := average_cut B hμ P hw ht h
  rw [Real.log_mul (by norm_num) ht'.ne'] at ha
  unfold fee
  rw [← add_div, le_div_iff₀ log_two]
  refine ha.trans ?_
  change Real.log 4 + Real.log t + _ ≤ _ + Real.log t
  rw [add_right_comm, add_le_add_iff_right, add_le_add_iff_left, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right B.θ_pos, inv_mul_le_iff₀ ht']
  have e : t*Real.log 2 = Real.log 2 + Real.log (1/w) := by
    unfold t lg
    rw [add_mul, one_mul, div_mul_cancel₀ _ log_two.ne']
  linarith only [e, log_two, le_abs_self B.D,
    mul_le_mul_of_nonneg_right ht (abs_nonneg B.D)]

end
end DeletionCapacity.Structural
