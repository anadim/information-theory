import DeletionCapacity.Upper.Pressure
import DeletionCapacity.Upper.AllD
import Mathlib.Data.Nat.Choose.Sum

/-! Finite Newton tests for signed gap prices. The two branches of `walk` are
deletion and retention. In a trace gap ending at colour `b` only opposite
letters can be free: a retained `b` settles the price immediately. -/

namespace DeletionCapacity.Upper.PhysicalGap
open BdcUpper BDCFormal
open Finset (range sum_range_succ sum_range_succ' sum_add_distrib sum_congr mem_range)
noncomputable section

abbrev Word := List Bool

def walk (a b : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n+1, i => a * walk a b f n i + b * walk a b f n (i+1)

def cut (q : ℕ) (f : ℕ → ℝ) (j : ℕ) := if j ≤ q then f j else 0

def jet (q : ℕ) (θ : ℝ) (f : ℕ → ℝ) :=
  walk 1 1 (fun j => θ^j * cut q f j)

structure Test (q M : ℕ) (θ : ℝ) (f : ℕ → ℝ) : Prop where
  early : ∀ n < M, 0 ≤ jet q θ f n 0
  tail : ∀ i ≤ q, 0 ≤ jet q θ f M i

variable {q M : ℕ} {θ : ℝ} {f : ℕ → ℝ}

theorem jet_step (n i : ℕ) :
    jet q θ f (n+1) i = jet q θ f n i + jet q θ f n (i+1) := by
  simp only [jet, walk, one_mul]

theorem jet_zero (n i : ℕ) (hi : q < i) : jet q θ f n i = 0 := by
  induction n generalizing i with
  | zero => simp [jet, walk, cut, not_le.mpr hi]
  | succ n ih => rw [jet_step, ih _ hi, ih (i+1) (by omega), add_zero]

theorem Test.nonneg (t : Test q M θ f) (n : ℕ) : 0 ≤ jet q θ f n 0 := by
  rcases lt_or_ge n M with hl | hr
  · exact t.early n hl
  suffices ∀ i, 0 ≤ jet q θ f n i from this 0
  induction n, hr using Nat.le_induction with
  | base =>
    intro i
    rcases le_or_gt i q with hi | hi
    · exact t.tail i hi
    · rw [jet_zero M i hi]
  | succ n _ ih =>
    intro i
    rw [jet_step]
    exact add_nonneg (ih _) (ih _)

theorem jet_eq (n i : ℕ) :
    jet q θ f n i = ∑ j ∈ range (q+1), (n.choose j : ℝ) * (θ^(i+j) * cut q f (i+j)) := by
  let v := fun j => θ^j * cut q f j
  change jet q θ f n i = ∑ j ∈ range (q+1), (n.choose j : ℝ) * v (i+j)
  induction n generalizing i with
  | zero =>
    rw [sum_range_succ']
    simp [jet, walk, v]
  | succ n ih =>
    rw [jet_step, ih, ih, sum_range_succ', sum_range_succ
      (fun j => (n.choose j : ℝ) * v (i+1+j)), sum_range_succ'
      (fun j => ((n+1).choose j : ℝ) * v (i+j))]
    have last : v (i+(q+1)) = 0 := by simp [v, cut, show ¬i+(q+1) ≤ q by omega]
    have add (j : ℕ) : i+1+j = i+(j+1) := by omega
    simp only [last, mul_zero, add_zero, Nat.choose_succ_succ', Nat.cast_add, add_mul,
      sum_add_distrib, Nat.choose_zero_right, add]
    ring

theorem jet_sum (q n : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    jet q θ f n 0 = ∑ j ∈ range (q+1), (n.choose j : ℝ) * θ^j * f j := by
  rw [jet_eq]
  apply sum_congr rfl
  intro j hj
  simp only [zero_add, cut, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), mul_assoc]

theorem Test.newton (t : Test q M θ f) (n : ℕ) :
    0 ≤ ∑ j ∈ range (q+1), (n.choose j : ℝ) * θ^j * f j :=
  (t.nonneg n).trans_eq (jet_sum q n θ f)

theorem walk_step (a b c d : ℝ) (g : ℕ → ℝ) (n i : ℕ) :
    walk a b (fun j => c*g j + d*g (j+1)) n i =
      c*walk a b g n i + d*walk a b g n (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [walk, ih]; ring

theorem jet_scaled (q : ℕ) (θ : ℝ) (f : ℕ → ℝ) (n i : ℕ) :
    jet q θ f n i = θ^i * walk 1 θ (cut q f) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [jet_step, ih, ih, pow_succ, walk]
    ring

/-- A free site at smaller odds is a nonnegative mixture of a forced
deletion and a site at the tested odds. No interpolation of signs. -/
theorem thinning {d s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (h : s ≤ d*θ)
    (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ walk 1 θ g m 0) (n : ℕ) :
    0 ≤ walk d s g n 0 := by
  induction n generalizing g with
  | zero => exact hg 0
  | succ n ih =>
    rw [walk, ← walk_step]
    apply ih
    intro m
    rw [walk_step]
    have t := hg (m+1)
    rw [walk] at t
    apply nonneg_of_mul_nonneg_right _ hθ
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (hg m), mul_nonneg hs t]

theorem Test.odds (t : Test q M θ f) {r : ℝ} (hr : 0 < r) (h : r ≤ θ) (n : ℕ) :
    0 ≤ ∑ j ∈ range (q+1), (n.choose j : ℝ) * r^j * f j := by
  rw [← jet_sum, jet_scaled, pow_zero, one_mul]
  apply thinning (hr.trans_le h) hr.le (by simpa using h)
  intro m
  simpa only [jet_scaled, pow_zero, one_mul] using t.nonneg m

theorem Test.positive_gaps (t : Test q M θ f) (hf : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (h : r ≤ θ) (n : ℕ) :
    0 ≤ ∑ j ∈ range q, (n.choose (j+1) : ℝ) * r^(j+1) * f (j+1) := by
  simpa only [sum_range_succ' _ q, hf, mul_zero, add_zero] using t.odds hr h n

variable {p : Anchor}

theorem Test.binomial (t : Test q M θ f) (h : p.s/p.d ≤ θ) (n : ℕ) :
    0 ≤ walk p.d p.s (cut q f) n 0 := by
  apply thinning ((div_pos p.spos p.pos).trans_le h) p.spos.le
    (by rw [mul_comm]; exact (div_le_iff₀ p.pos).mp h)
  intro m
  simpa only [jet_scaled, pow_zero, one_mul] using t.nonneg m

def seek (b : Bool) (F : ℕ → Word → ℝ) : ℕ → Word → ℝ
  | _, [] => 0
  | i, a::y => if a = b then F i y else seek b F (i+1) y

def total (a b : Bool) (F : ℕ → Word → ℝ) (pad : Word) : Word → ℝ
  | [] => 0
  | c::y => (if c = a then seek b F 0 (y ++ pad) else 0) + total a b F pad y

def Positive (p : Anchor) (F : ℕ → Word → ℝ) : Prop :=
  ∀ x n, 0 ≤ mean p x (fun y => walk p.d p.s (fun i => F i y) n 0)

variable {F : ℕ → Word → ℝ}

theorem tested (h : p.s/p.d ≤ θ) (t : ∀ y, Test q M θ (fun j => F j y)) :
    Positive p (fun i y => cut q (fun j => F j y) i) := by
  intro x n
  exact (expect_const (traceLaw p x) (0:ℝ)).symm.trans_le
    (expect_mono _ fun y => (t y.val).binomial h n)

private theorem walk_zero (p : Anchor) (n i : ℕ) :
    walk p.d p.s (fun _ => 0) n i = 0 := by
  induction n generalizing i <;> simp [walk, *]

private theorem walk_shift (p : Anchor) (f : ℕ → ℝ) (n i : ℕ) :
    walk p.d p.s (fun j => f (j+1)) n i = walk p.d p.s f n (i+1) := by
  induction n generalizing i <;> simp only [walk, *]

theorem Positive.seek (h : Positive p F) (b : Bool) : Positive p (seek b F) := by
  intro x
  induction x with
  | nil =>
    intro n
    simp only [mean_nil, PhysicalGap.seek, walk_zero, le_refl]
  | cons a x ih =>
    intro n
    rw [mean_cons]
    by_cases e : a = b
    · simp only [PhysicalGap.seek, ite_eq_left e]
      exact add_nonneg (mul_nonneg p.pos.le (ih n)) (mul_nonneg p.spos.le (h x n))
    · have shift (y : Word) :
          walk p.d p.s (fun i => PhysicalGap.seek b F (i+1) y) n 0 =
            walk p.d p.s (fun i => PhysicalGap.seek b F i y) n (0+1) :=
        walk_shift p (fun i => PhysicalGap.seek b F i y) n 0
      simpa only [PhysicalGap.seek, ite_eq_right e, shift, mean, walk, expect_add, expect_mul]
        using ih (n+1)

theorem Positive.complete (h : Positive p F) (a b : Bool) (x : Word) :
    0 ≤ mean p x (total a b F []) := by
  induction x with
  | nil => simp [mean_nil, total]
  | cons c x ih =>
    rw [mean_cons]
    apply add_nonneg (mul_nonneg p.pos.le ih)
    apply mul_nonneg p.spos.le
    by_cases e : c = a
    · simp only [total, ite_eq_left e, List.append_nil, mean, expect_add]
      exact add_nonneg (h.seek b x 0) ih
    · simpa only [total, ite_eq_right e, zero_add] using ih

theorem complete_pairs (h : p.s/p.d ≤ θ) (t : ∀ y, Test q M θ (fun j => F j y))
    (a b : Bool) (x : Word) :
    0 ≤ mean p x (total a b (fun i y => cut q (fun j => F j y) i) []) :=
  (tested h t).complete a b x

private theorem seek_lower {K : ℝ} (hk : 0 ≤ K) (hf : ∀ i y, -K ≤ F i y)
    (b : Bool) (i : ℕ) (y : Word) : -K ≤ seek b F i y := by
  induction y generalizing i with
  | nil => simpa [seek] using hk
  | cons a y ih =>
    rw [seek]
    split
    · exact hf _ _
    · exact ih _

/-- When both anchors have the same colour, at most the last left anchor
can be completed by padding. The second invariant includes a pending hit. -/
theorem boundary {K : ℝ} (hk : 0 ≤ K) (hf : ∀ i y, -K ≤ F i y) (b : Bool)
    (z y : Word) :
    total b b (fun i u => F i (u ++ z)) [] y ≤ total b b F z y + K := by
  let G := fun i (u : Word) => F i (u ++ z)
  suffices total b b G [] y ≤ total b b F z y + K ∧
      ∀ i, seek b G i y + total b b G [] y ≤
        seek b F i (y ++ z) + total b b F z y + K from this.1
  induction y with
  | nil =>
    simp only [total, seek, List.nil_append, zero_add, add_zero]
    exact ⟨hk, fun i => by linarith only [seek_lower hk hf b i z]⟩
  | cons a y ih =>
    by_cases e : a = b
    · simp only [total, seek, ite_eq_left e, List.append_nil, List.cons_append, G] at *
      exact ⟨ih.2 0, fun i => by linarith only [ih.2 0]⟩
    · simp only [total, seek, ite_eq_right e, List.cons_append, zero_add]
      exact ⟨ih.1, fun i => ih.2 (i+1)⟩

theorem padded_pairs (h : p.s/p.d ≤ θ) (t : ∀ y, Test q M θ (fun j => F j y))
    {K : ℝ} (hk : 0 ≤ K) (hf : ∀ i ≤ q, ∀ y, -K ≤ F i y) (b : Bool) (z x : Word) :
    -K ≤ mean p x (total b b (fun i y => cut q (fun j => F j y) i) z) := by
  let G := fun i y => cut q (fun j => F j y) i
  have low : ∀ i y, -K ≤ G i y := by
    intro i y
    simp only [G, cut]
    split
    · exact hf _ (by assumption) _
    · exact neg_nonpos.mpr hk
  have a := complete_pairs (F := fun i y => F i (y ++ z)) h (fun y => t (y ++ z)) b b x
  have e := expect_mono (traceLaw p x) (fun y => boundary hk low b z y.val)
  rw [expect_add, expect_const] at e
  have t' : 0 ≤ mean p x (total b b G z) + K := a.trans e
  change -K ≤ mean p x (total b b G z)
  linarith only [t']

private theorem walk_seek (p : Anchor) (c : Bool) (G : ℕ → ℕ → Word → ℝ)
    (y : Word) (n j : ℕ) :
    walk p.d p.s (fun i => seek c (G i) j y) n 0 =
      seek c (fun k u => walk p.d p.s (fun i => G i k u) n 0) j y := by
  induction y generalizing j with
  | nil => simp only [seek, walk_zero]
  | cons a y ih =>
    by_cases e : a = c
    · simp only [seek, ite_eq_left e]
    · simp only [seek, ite_eq_right e, ih]

theorem complete_triples (G : ℕ → ℕ → Word → ℝ)
    (h : ∀ y n m, 0 ≤ walk p.d p.s
      (fun j => walk p.d p.s (fun i => G i j y) n 0) m 0)
    (a b c : Bool) (x : Word) :
    0 ≤ mean p x (total a b (fun i => seek c (G i) 0) []) := by
  apply Positive.complete
  intro u n
  have t : Positive p (fun j y => walk p.d p.s (fun i => G i j y) n 0) := by
    intro v m
    exact (expect_const (traceLaw p v) (0:ℝ)).symm.trans_le
      (expect_mono _ fun y => h y.val n m)
  simp only [walk_seek]
  exact t.seek c u 0

/-! The same finite test works on two axes. Rows at the cutoff are
tested against the complete other test, including its cutoff rows. -/

structure Test2 (q M r N : ℕ) (θ : ℝ) (g : ℕ → ℕ → ℝ) : Prop where
  early : ∀ m < N, Test q M θ (fun i => jet r θ (g i) m 0)
  tail : ∀ j ≤ r, Test q M θ (fun i => jet r θ (g i) N j)

def rect (q r : ℕ) (g : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i ≤ q ∧ j ≤ r then g i j else 0

private theorem jet_linear (r : ℕ) (θ a b : ℝ) (g h : ℕ → ℝ) (m j : ℕ) :
    jet r θ (fun k => a*g k + b*h k) m j =
      a*jet r θ g m j + b*jet r θ h m j := by
  induction m generalizing j with
  | zero =>
    by_cases e : j ≤ r <;> simp [jet,walk,cut,e]
    ring
  | succ m ih =>
    rw [jet_step,ih,ih,jet_step,jet_step]
    ring

private theorem exchange (r : ℕ) (θ : ℝ) (g : ℕ → ℕ → ℝ) (m j n i : ℕ) :
    jet r θ (fun k => walk p.d p.s (fun l => g l k) n i) m j =
      walk p.d p.s (fun l => jet r θ (g l) m j) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [walk,jet_linear,ih]

variable {r N : ℕ} {g : ℕ → ℕ → ℝ}

theorem Test2.binomial (t : Test2 q M r N θ g) (h : p.s/p.d ≤ θ) (n m : ℕ) :
    0 ≤ walk p.d p.s (fun j => walk p.d p.s (fun i => rect q r g i j) n 0) m 0 := by
  let f := fun j => walk p.d p.s (fun i => cut q (fun l => g l j) i) n 0
  have e (a b : ℕ) : jet r θ f a b =
      walk p.d p.s (cut q (fun i => jet r θ (g i) a b)) n 0 := by
    unfold f
    rw [exchange r θ (fun i j => cut q (fun l => g l j) i)]
    congr 1
    funext i
    by_cases hi : i ≤ q
    · simp only [cut,ite_eq_left hi]
    · simp only [cut,ite_eq_right hi]
      induction a generalizing b with
      | zero => simp [jet,walk,cut]
      | succ a ih => rw [jet_step,ih,ih,add_zero]
  have s : Test r N θ f := by
    constructor
    · intro a ha
      rw [e]
      exact (t.early a ha).binomial h n
    · intro b hb
      rw [e]
      exact (t.tail b hb).binomial h n
  have out : cut r f = fun j => walk p.d p.s (fun i => rect q r g i j) n 0 := by
    funext j
    by_cases hj : j ≤ r
    · simp [cut,f,rect,hj]
    · simp [cut,rect,hj,walk_zero]
  rw [← out]
  exact s.binomial h m

theorem tensor_triples (G : ℕ → ℕ → Word → ℝ) (h : p.s/p.d ≤ θ)
    (t : ∀ y, Test2 q M r N θ (fun i j => G i j y))
    (a b c : Bool) (x : Word) :
    0 ≤ mean p x (total a b (fun i => seek c
      (fun j y => rect q r (fun l k => G l k y) i j) 0) []) :=
  complete_triples (fun i j y => rect q r (fun l k => G l k y) i j)
    (fun y => (t y).binomial h) a b c x

/-! A credit is subtracted from the reversed word price, so its full
increment, not half its increment, multiplies the mark weight in log space. -/

variable {I W : Type*} {A : TailWindow I W} {m : ℕ} {L : ℝ} {v G : Word → ℝ}

def Local (m : ℕ) (G : Word → ℝ) : Prop :=
  ∀ b y, G (b::y) - G y = G (b::Pressure.state m y) - G (Pressure.state m y)

theorem local_pairs (a b : Bool) (F : ℕ → Word → ℝ) (hm : q+1+r ≤ m) :
    Local m (total a b (fun i y => cut q (fun j => F j (y.take r)) i)
      (List.replicate m false)) := by
  let C := fun i (y : Word) => cut q (fun j => F j (y.take r)) i
  have expired (y : Word) (i : ℕ) (hi : q < i) : seek b C i y = 0 := by
    induction y generalizing i with
    | nil => rfl
    | cons x y ih =>
      rw [seek]
      split
      · simp [C,cut,not_le.mpr hi]
      · exact ih _ (by omega)
  have short (y : Word) (i k : ℕ) (hk : q+1+r ≤ i+k) :
      seek b C i y = seek b C i (y.take k) := by
    induction k generalizing y i with
    | zero => rw [expired y i (by omega),List.take_zero,seek]
    | succ k ih =>
      cases y with
      | nil => rfl
      | cons x y =>
        rw [List.take_succ_cons,seek,seek]
        split
        · by_cases hi : i ≤ q
          · simp only [C,cut,ite_eq_left hi,List.take_take,min_eq_left (show r ≤ k by omega)]
          · simp [C,cut,hi]
        · exact ih y (i+1) (by omega)
  have e (y : Word) : seek b C 0 (y ++ List.replicate m false) =
      seek b C 0 (Pressure.state m y) := short _ 0 m (by omega)
  intro x y
  have len := Pressure.state_length m y
  have idem : Pressure.state m (Pressure.state m y) = Pressure.state m y := by
    change (Pressure.state m y ++ List.replicate m false).take m = _
    rw [List.take_append_of_le_length len.ge,List.take_of_length_le len.le]
  change total a b C _ (x::y) - total a b C _ y =
    total a b C _ (x::Pressure.state m y) - total a b C _ (Pressure.state m y)
  simp only [total,add_sub_cancel_right,e,idem]

def tilted (A : TailWindow I W) (m : ℕ) (v G : Word → ℝ) (u : Word) (b : Bool) :=
  Pressure.edge A m u b * v (Pressure.advance m b u) * Real.exp (G (b::u) - G u)

structure MarkTest (A : TailWindow I W) (m : ℕ) (L : ℝ) (v G : Word → ℝ) : Prop where
  window : Pressure.localCode A m
  scale : 0 < L
  pos : ∀ u : Word, u.length = m → 0 < v u
  empty : G [] = 0
  memory : Local m G
  rows : ∀ u : Word, u.length = m → tilted A m v G u false + tilted A m v G u true ≤ L*v u

theorem MarkTest.partition_bound (t : MarkTest A m L v G) (n : ℕ) :
    partition (weight (fun y => Pressure.price A m L v y - G y)) n ≤ n+1 := by
  let w := weight (fun y => Pressure.price A m L v y - G y)
  have hw (y) : w y = weight (Pressure.price A m L v) y * Real.exp (G y) := by
    simp only [w,weight,← Real.exp_add]
    congr 1
    ring
  apply Pressure.partition_of_rows w (by simp [hw,weight,Pressure.price_nil,t.empty]) _ n
  intro y
  have step (b : Bool) : w (b::y) = w y / (L*v (Pressure.state m y)) *
      tilted A m v G (Pressure.state m y) b := by
    have e : G (b::y) = G y + (G (b::Pressure.state m y) - G (Pressure.state m y)) := by
      linarith only [t.memory b y]
    rw [hw,hw,Pressure.step_of_local t.window t.scale t.pos,e,Real.exp_add,tilted]
    ring
  rw [step,step,← mul_add]
  have hp := mul_pos t.scale (t.pos _ (Pressure.state_length m y))
  apply (mul_le_mul_of_nonneg_left (t.rows _ (Pressure.state_length m y))
    (div_nonneg (Real.exp_pos _).le hp.le)).trans_eq
  exact div_mul_cancel₀ _ hp.ne'

theorem MarkTest.ambient (t : MarkTest A m L v G) {B K : ℝ}
    (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G) :
    ∃ D, AmbientEnvelope p (θ + p.s*Real.log L) D := by
  obtain ⟨C,h⟩ := Pressure.bounded_of_local t.window L v
  refine ⟨B+(C+K)/2, Reverse.ambient_of_mean p A rows radius _ t.partition_bound ?_⟩
  intro x
  have e := expect_mono (traceLaw p x) (fun y => h y.val)
  have f := credit x
  rw [expect_add,expect_const] at e
  simp only [mean,expect_sub,Pressure.cost] at e f ⊢
  linarith only [e,f]

theorem MarkTest.all_d (t : MarkTest A m L v G) {B K β : ℝ}
    (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G)
    (ht : θ ≤ p.s*β*Real.log 2) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper p.d (β + Real.log L / Real.log 2) d := by
  obtain ⟨_,env⟩ := t.ambient rows radius credit
  apply DeletionCapacity.Upper.all_d env _ d hd hd1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_add,add_mul,mul_assoc p.s (Real.log L / _),div_mul_cancel₀ _ h2.ne']
  exact add_le_add_left ht _

end
end DeletionCapacity.Upper.PhysicalGap
