import DeletionCapacity.Upper.Reverse
import DeletionCapacity.Upper.Routing

/-! Two-orientation pressure. Padding the mark word (not the raw input)
makes every edge use a full context. Both end effects are bounded on finite
sets and disappear in the operational converse. -/

namespace DeletionCapacity.Upper.Pressure
open BdcUpper BDCFormal Finset
noncomputable section

abbrev Word := List Bool

def advance (m : ℕ) (b : Bool) (u : Word) := (b::u).take m

def state (m : ℕ) (y : Word) := (y ++ List.replicate m false).take m

theorem state_length (m : ℕ) (y : Word) : (state m y).length = m := by
  simp [state]

private theorem take_cons (m : ℕ) (b : Bool) (y : Word) :
    (b::y).take m = advance m b (y.take m) := by
  cases m <;> simp [advance, List.take_take]

theorem state_cons (m : ℕ) (b : Bool) (y : Word) :
    state m (b::y) = advance m b (state m y) :=
  take_cons m b (y ++ List.replicate m false)

variable {I W : Type*} (A : TailWindow I W)

def cost := outputCost A.obs A.q

def localCode (m : ℕ) : Prop :=
  ∀ y : Word, A.q (A.obs.read y) = A.q (A.obs.read (y.take m))

def edge (m : ℕ) (u : Word) (b : Bool) :=
  Real.exp (-((A.q (A.obs.read u)).cost b + cost A (b::u).reverse -
    cost A (advance m b u).reverse) / 2)

theorem edge_eq (m : ℕ) (u z : Word) (b c : Bool) (h : b::u = z ++ [c])
    (hz : z.length = m) :
    edge A m u b = Real.sqrt ((A.q (A.obs.read u)).prob b *
      (A.q (A.obs.read z.reverse)).prob c) := by
  have he : advance m b u = z := by
    rw [advance,h,← hz,List.take_append_of_le_length le_rfl,List.take_length]
  have hp := (A.q (A.obs.read u)).pos b
  have hq := (A.q (A.obs.read z.reverse)).pos c
  rw [edge, he, h, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, cost, outputCost, BinaryCode.cost]
  apply Real.log_injOn_pos (Real.exp_pos _) (Real.sqrt_pos.2 (mul_pos hp hq))
  rw [Real.log_exp, Real.log_sqrt (mul_nonneg hp.le hq.le), Real.log_mul hp.ne' hq.ne']
  ring

structure Test (m : ℕ) (L : ℝ) (v : Word → ℝ) : Prop where
  window : localCode A m
  scale : 0 < L
  pos : ∀ u : Word, u.length = m → 0 < v u
  rows : ∀ u : Word, u.length = m →
    edge A m u false * v (advance m false u) + edge A m u true * v (advance m true u) ≤ L*v u

variable {A} {m : ℕ} {L : ℝ} {v : Word → ℝ}

private theorem pad (A : TailWindow I W) (m : ℕ) (y : Word) :
    A.obs.read (y ++ List.replicate m false) = A.obs.read y := by
  induction y with
  | nil =>
    rw [List.nil_append]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change A.obs.put false (A.obs.read (List.replicate m false)) = _
      rw [ih]
      exact A.obs.pad_zero
  | cons b y ih => rw [List.cons_append, Observer.read, ih, Observer.read]

private theorem same (h : localCode A m) (x y : Word) (e : x.take m = y.take m) :
    A.q (A.obs.read x) = A.q (A.obs.read y) := (h x).trans ((congrArg
      (fun w => A.q (A.obs.read w)) e).trans (h y).symm)

private theorem back_change (h : localCode A m) (b : Bool) (y : Word) :
    cost A (b::y).reverse - cost A y.reverse =
      cost A (b::y.take m).reverse - cost A (y.take m).reverse := by
  induction y using List.reverseRecOn with
  | nil => simp only [List.take_nil]
  | append_singleton x a ih =>
    by_cases hm : m ≤ x.length
    · have he := same h (x.reverse ++ [b]) x.reverse
        (List.take_append_of_le_length (by simpa using hm))
      rw [List.take_append_of_le_length hm, ← List.cons_append, List.reverse_append,
        List.reverse_append, List.reverse_singleton]
      simp only [List.singleton_append, List.reverse_cons, cost, outputCost, he]
      simp only [List.reverse_cons, cost] at ih
      linarith
    · rw [List.take_of_length_le (show (x ++ [a]).length ≤ m by simp; omega)]

private theorem front_change (h : localCode A m) (x y : Word) :
    cost A (x ++ y) - cost A y = cost A (x ++ y.take m) - cost A (y.take m) := by
  induction x with
  | nil => simp
  | cons b x ih =>
    have he := same h (x ++ y) (x ++ y.take m) (by
      rw [List.take_append, List.take_append, List.take_take, min_eq_left (Nat.sub_le _ _)])
    simp only [List.cons_append, cost, outputCost, he] at ih ⊢
    linarith

def price (A : TailWindow I W) (m : ℕ) (L : ℝ) (v : Word → ℝ) (y : Word) :=
  (cost A y + cost A (y ++ List.replicate m false).reverse - cost A (state m y).reverse)/2 +
    (y.length : ℝ)*Real.log L + Real.log (v (state m [])) - Real.log (v (state m y))

theorem price_nil (A : TailWindow I W) (m : ℕ) (L : ℝ) (v : Word → ℝ) :
    price A m L v [] = 0 := by
  simp [price, state, cost, outputCost]

theorem step_of_local (window : localCode A m) (scale : 0 < L)
    (pos : ∀ u : Word, u.length = m → 0 < v u) (b : Bool) (y : Word) :
    weight (price A m L v) (b::y) =
      weight (price A m L v) y / (L*v (state m y)) *
        (edge A m (state m y) b * v (advance m b (state m y))) := by
  have hf : A.q (A.obs.read y) = A.q (A.obs.read (state m y)) := by
    exact (congrArg A.q (pad A m y)).symm.trans (window _)
  have hc : cost A (b::y) = (A.q (A.obs.read (state m y))).cost b + cost A y := by
    rw [cost, outputCost, hf]
  have hb := back_change window b (y ++ List.replicate m false)
  have hv := pos _ (state_length m y)
  have hw := pos _ (state_length m (b::y))
  rw [state_cons] at hw
  rw [weight, weight, edge, ← Real.exp_log (mul_pos scale hv), ← Real.exp_sub,
    ← Real.exp_log hw, ← Real.exp_add, ← Real.exp_add, Real.log_mul scale.ne' hv.ne']
  apply congrArg Real.exp
  rw [price, price, hc, state_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.cons_append]
  unfold state
  linarith only [hb]

theorem step (t : Test A m L v) (b : Bool) (y : Word) :
    weight (price A m L v) (b::y) =
      weight (price A m L v) y / (L*v (state m y)) *
        (edge A m (state m y) b * v (advance m b (state m y))) :=
  step_of_local t.window t.scale t.pos b y

theorem partition_of_rows (w : Word → ℝ) (hw : w [] = 1)
    (row : ∀ y, w (false::y) + w (true::y) ≤ w y) (n : ℕ) :
    partition w n ≤ n+1 := by
  induction n with
  | zero => simp [partition_zero, hw]
  | succ n ih =>
    rw [partition_succ]
    have e : (∑ y : Output n, (w (false::y.val) + w (true::y.val))) ≤ partition w n :=
      sum_le_sum fun y _ => row y.val
    rw [hw, Nat.cast_succ]
    linarith only [e.trans ih]

theorem partition_bound (t : Test A m L v) (n : ℕ) :
    partition (weight (price A m L v)) n ≤ n+1 := by
  let w := weight (price A m L v)
  have row (y : Word) : w (false::y) + w (true::y) ≤ w y := by
    dsimp only [w]
    rw [step t, step t, ← mul_add]
    have hp := mul_pos t.scale (t.pos _ (state_length m y))
    apply (mul_le_mul_of_nonneg_left (t.rows _ (state_length m y))
      (div_nonneg (Real.exp_pos _).le hp.le)).trans_eq
    exact div_mul_cancel₀ _ hp.ne'
  exact partition_of_rows w (by simp [w, weight, price_nil]) row n

private theorem finite_bound (m : ℕ) (f : Word → ℝ) :
    ∃ a, ∀ y : Word, y.length ≤ m → f y ≤ a := by
  have h : (univ : Finset (Output m)).Nonempty := ⟨Output.empty m, mem_univ _⟩
  obtain ⟨x,_,hx⟩ := univ.exists_max_image (fun z : Output m => f z.val) h
  exact ⟨f x.val, fun y hy => hx ⟨y,hy⟩ (mem_univ _)⟩

theorem bounded_of_local (window : localCode A m) (L : ℝ) (v : Word → ℝ) : ∃ K : ℝ, ∀ y : Word,
    price A m L v y ≤ Reverse.symmetric (cost A) (Real.log L) y + K := by
  let z := (List.replicate m false).reverse
  obtain ⟨a,ha⟩ := finite_bound m (fun x => cost A (z ++ x) - cost A x)
  obtain ⟨c,hc⟩ := finite_bound m (fun u => -cost A u.reverse/2 - Real.log (v u))
  refine ⟨a/2 + c + Real.log (v (state m [])), fun y => ?_⟩
  have h := (front_change window z y.reverse).trans_le
    (ha _ (List.length_take_le _ _))
  have g := hc _ (state_length m y).le
  rw [price, Reverse.symmetric, List.reverse_append]
  dsimp only [z] at h
  linarith only [h,g]

theorem bounded (t : Test A m L v) : ∃ K : ℝ, ∀ y : Word,
    price A m L v y ≤ Reverse.symmetric (cost A) (Real.log L) y + K :=
  bounded_of_local t.window L v

theorem ambient (t : Test A m L v) {p : Anchor} {θ B : ℝ}
    (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B) :
    ∃ D, AmbientEnvelope p (θ + p.s*Real.log L) D := by
  obtain ⟨K,h⟩ := bounded t
  exact ⟨B + K/2, Reverse.ambient p A rows radius _ (partition_bound t) h⟩

theorem capacity (t : Test A m L v) {p : Anchor} {θ B β : ℝ}
    (rows : A.rows p θ) (radius : ∀ w i, |A.v w i| ≤ B)
    (ht : θ ≤ p.s*β*Real.log 2) {d : ℝ} (hd : p.d ≤ d) (hd1 : d < 1) :
    operationalCapacity d (p.pos.le.trans hd) hd1.le ≤
      (1-d)*(β + Real.log L / Real.log 2) := by
  obtain ⟨_,env⟩ := ambient t rows radius
  apply normalized_bound env _ hd hd1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_add, add_mul, mul_assoc p.s (Real.log L / _), div_mul_cancel₀ _ h2.ne']
  exact add_le_add_left ht _

end
end DeletionCapacity.Upper.Pressure
