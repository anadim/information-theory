import BdcUpper.Main

/-! Adaptive predictive-law certificates. Codes carry their log proofs once.
All repeated filter and Bellman checks below use signed integers only. -/

namespace BdcUpper
open BDCFormal

structure LogTick (scale : ℕ) where
  prob : ℚ
  lo : ℤ
  hi : ℤ
  pos : 0 < prob
  lower : (lo : ℝ) ≤ scale * Real.log (prob : ℝ)
  upper : scale * Real.log (prob : ℝ) ≤ (hi : ℝ)

def LogTick.ofEntry (scale : ℕ) (e : Entry) (he : e.good) (l u : ℤ)
    (hl : (l : ℚ) ≤ scale * e.lo) (hu : scale * e.hi ≤ (u : ℚ)) : LogTick scale where
  prob := e.prob
  lo := l
  hi := u
  pos := he.1
  lower := (show (l : ℝ) ≤ scale * (e.lo : ℝ) by exact_mod_cast hl).trans
    (mul_le_mul_of_nonneg_left (e.sound he).1 (Nat.cast_nonneg _))
  upper := (mul_le_mul_of_nonneg_left (e.sound he).2 (Nat.cast_nonneg scale)).trans
    (by exact_mod_cast hu)

structure TickPair (scale : ℕ) where
  zero : LogTick scale
  one : LogTick scale
  kraft : zero.prob + one.prob ≤ 1

def TickPair.get {S : ℕ} (p : TickPair S) (b : Bool) := if b then p.one else p.zero

noncomputable def TickPair.code {S : ℕ} (p : TickPair S) : BinaryCode where
  prob b := (p.get b).prob
  pos b := by exact_mod_cast (p.get b).pos
  kraft := by change (p.zero.prob : ℝ) + (p.one.prob : ℝ) ≤ 1; exact_mod_cast p.kraft

theorem TickPair.cost_bound {S : ℕ} (p : TickPair S) (b : Bool) :
    (S : ℝ) * p.code.cost b ≤ -((p.get b).lo : ℝ) := by
  simpa [BinaryCode.cost, TickPair.code] using neg_le_neg ((p.get b).lower)

structure Grid (S : ℕ) where
  drop : ℕ
  keep : ℕ
  drop_pos : 0 < drop
  keep_pos : 0 < keep
  d : LogTick S
  s : LogTick S
  deq : d.prob = (drop : ℚ) / (drop + keep : ℕ)
  seq : s.prob = (keep : ℚ) / (drop + keep : ℕ)

abbrev Grid.den {S : ℕ} (g : Grid S) := g.drop + g.keep

theorem Grid.den_pos {S : ℕ} (g : Grid S) : 0 < g.den := by
  have := g.drop_pos; dsimp [Grid.den]; omega

noncomputable def Grid.anchor {S : ℕ} (g : Grid S) : Anchor where
  d := g.d.prob
  pos := by exact_mod_cast g.d.pos
  lt_one := by
    have h : g.d.prob < 1 := by
      rw [g.deq]
      apply (div_lt_one (Nat.cast_pos.mpr g.den_pos)).mpr
      exact_mod_cast Nat.lt_add_of_pos_right g.keep_pos
    exact_mod_cast h

theorem Grid.sd {S : ℕ} (g : Grid S) : g.anchor.s = (g.s.prob : ℝ) := by
  have nz : (g.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.den_pos.ne'
  have h : 1 - g.d.prob = g.s.prob := by
    rw [g.deq, g.seq]
    field_simp [nz]
    push_cast
    ring
  change 1-(g.d.prob : ℝ) = (g.s.prob : ℝ)
  exact_mod_cast h

theorem Grid.weights {S : ℕ} (g : Grid S) :
    (g.den : ℝ) * g.anchor.d = g.drop ∧ (g.den : ℝ) * g.anchor.s = g.keep := by
  have nz : (g.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.den_pos.ne'
  have cancel (n : ℕ) : (g.den : ℚ) * ((n : ℚ) / g.den) = n := by
    field_simp [nz]
  have dz : (g.den : ℚ) * g.d.prob = g.drop := by rw [g.deq]; exact cancel _
  have sz : (g.den : ℚ) * g.s.prob = g.keep := by rw [g.seq]; exact cancel _
  rw [g.sd]
  change (g.den : ℝ) * (g.d.prob : ℝ) = _ ∧ _
  exact ⟨by exact_mod_cast dz, by exact_mod_cast sz⟩

def Tree.every (t : Tree) (P : List Bool → Prop) : Prop :=
  match t with
  | .leaf => P []
  | .fork l r => l.every (fun s => P (false :: s)) ∧ r.every (fun s => P (true :: s))

theorem Tree.of_every (t : Tree) (P : List Bool → Prop) (h : t.every P)
    (s : List Bool) (hs : s ∈ t.words) : P s := by
  induction t generalizing P s with
  | leaf =>
    have : s = [] := by simpa [Tree.words] using hs
    subst s; exact h
  | fork l r il ir =>
    simp only [Tree.words, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact il _ h.1 _ hw
    · exact ir _ h.2 _ hw

/-- Maximum compatible successor potential. On reaching an internal prefix,
visit both branches; on reaching a leaf, ignore the rest of the prefix. -/
def Tree.ceiling (t : Tree) (v : List Bool → ℤ) (key : List Bool) : ℤ :=
  match t with
  | .leaf => v []
  | .fork l r =>
    match key with
    | [] => max (l.ceiling (fun s => v (false :: s)) []) (r.ceiling (fun s => v (true :: s)) [])
    | false :: k => l.ceiling (fun s => v (false :: s)) k
    | true :: k => r.ceiling (fun s => v (true :: s)) k

theorem Tree.le_ceiling (t : Tree) (v : List Bool → ℤ) (key s : List Bool)
    (hs : s ∈ t.words) (hc : Compatible key s) : v s ≤ t.ceiling v key := by
  induction t generalizing v key s with
  | leaf =>
    have : s = [] := by simpa [Tree.words] using hs
    subst s; rfl
  | fork l r il ir =>
    simp only [Tree.words, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
    · cases key with
      | nil => exact (il _ [] w hw trivial).trans (le_max_left _ _)
      | cons a k => obtain ⟨rfl,hk⟩ := hc; exact il _ k w hw hk
    · cases key with
      | nil => exact (ir _ [] w hw trivial).trans (le_max_right _ _)
      | cons a k => obtain ⟨rfl,hk⟩ := hc; exact ir _ k w hw hk

inductive LeafIndex where
  | leaf (id : ℕ)
  | fork (zero one : LeafIndex)

def LeafIndex.shape : LeafIndex → Tree
  | .leaf _ => .leaf
  | .fork l r => .fork l.shape r.shape

def LeafIndex.lookup : LeafIndex → List Bool → ℕ
  | .leaf i, _ => i
  | .fork l r, w => if w.headD false then r.lookup w.tail else l.lookup w.tail

structure WindowData (N S : ℕ) where
  scale_pos : 0 < S
  grid : Grid S
  tree : Tree
  obs : Observer (Fin N)
  output : Fin N → TickPair S
  posterior : List Bool → Bool → Fin N → TickPair S
  v : List Bool → ℤ
  target : ℤ

namespace WindowData
variable {N S : ℕ} (D : WindowData N S)

private theorem vector_get {α : Type*} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

noncomputable def model : Adaptive (Fin N) where
  tree := D.tree
  obs := D.obs
  q i := (D.output i).code
  r w b i := (D.posterior w b i).code
  v w := (D.v w : ℝ) / S

def coeff (w : List Bool) (b : Bool) (i : Fin N) : ℤ :=
  let g := D.grid
  (g.drop : ℤ) * (g.d.hi - (D.posterior w b i).zero.lo) +
  (g.keep : ℤ) * (g.s.hi - (D.posterior w b (D.obs.put b i)).one.lo - ((D.output i).get b).lo)

def step (b : Bool) (v : Vector ℤ N) : Vector ℤ N :=
  Vector.ofFn fun i => (D.grid.drop : ℤ) * v.get i + (D.grid.keep : ℤ) * v.get (D.obs.put b i)

def run (D : WindowData N S) : List Bool → Vector ℤ N → Vector ℤ N
  | [], v => v
  | a :: w, v => run D w (D.step a v)

theorem coeff_sound (w : List Bool) (b : Bool) (i : Fin N) :
    (D.grid.den : ℝ) * S * localCost D.grid.anchor D.obs D.model.q (D.model.r w b) b i ≤
      (D.coeff w b i : ℝ) := by
  let g := D.grid
  have h₀ := g.d.upper
  have h₁ := g.s.upper
  have hr₀ := (D.posterior w b i).cost_bound false
  have hr₁ := (D.posterior w b (D.obs.put b i)).cost_bound true
  have hq := (D.output i).cost_bound b
  change _ ≤ -((D.posterior w b i).zero.lo : ℝ) at hr₀
  change _ ≤ -((D.posterior w b (D.obs.put b i)).one.lo : ℝ) at hr₁
  have ez := g.weights
  unfold localCost coeff
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  change (g.den : ℝ) * S * (g.anchor.d * _ + g.anchor.s * _) ≤ _
  rw [mul_add]
  rw [show (g.den : ℝ) * S * (g.anchor.d * (Real.log g.anchor.d +
      (D.model.r w b i).cost false)) = g.drop * (S * (Real.log g.anchor.d +
      (D.model.r w b i).cost false)) by rw [← ez.1]; ring]
  rw [show (g.den : ℝ) * S * (g.anchor.s * (Real.log g.anchor.s +
      (D.model.r w b (D.obs.put b i)).cost true + (D.model.q i).cost b)) =
      g.keep * (S * (Real.log g.anchor.s + (D.model.r w b (D.obs.put b i)).cost true +
      (D.model.q i).cost b)) by rw [← ez.2]; ring]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g.drop)
    change (S : ℝ) * (Real.log (g.d.prob : ℝ) + (D.posterior w b i).code.cost false) ≤ _
    rw [mul_add]; linarith only [h₀,hr₀]
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g.keep)
    rw [g.sd]
    change (S : ℝ) * (Real.log (g.s.prob : ℝ) + (D.posterior w b (D.obs.put b i)).code.cost true +
      (D.output i).code.cost b) ≤ _
    simp only [mul_add]; linarith only [h₁,hr₁,hq]

theorem run_sound (w : List Bool) (f : Fin N → ℝ) (v : Vector ℤ N) (L : ℝ)
    (hf : ∀ i, L * f i ≤ (v.get i : ℝ)) (i : Fin N) :
    (D.grid.den : ℝ)^w.length * L * adj D.grid.anchor D.obs w f i ≤ ((D.run w v).get i : ℝ) := by
  induction w generalizing f v L with
  | nil => simpa [adj, run] using hf i
  | cons a w ih =>
    have hs (j : Fin N) : ((D.grid.den : ℝ) * L) * operator D.grid.anchor D.obs a f j ≤
        ((D.step a v).get j : ℝ) := by
      have e := D.grid.weights
      simp only [step, vector_get, Int.cast_add, Int.cast_mul, Int.cast_natCast, operator]
      calc
        _ = (D.grid.drop : ℝ) * (L * f j) + D.grid.keep * (L * f (D.obs.put a j)) := by
          rw [← e.1, ← e.2]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf _) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (hf _) (Nat.cast_nonneg _))
    simpa only [run, adj, List.length_cons, pow_succ, mul_assoc] using
      ih (operator D.grid.anchor D.obs a f) (D.step a v) _ hs

def debit (w : List Bool) (b : Bool) : ℤ :=
  D.tree.ceiling D.v (b :: w) - D.v w - D.target

def row (w : List Bool) (b : Bool) : Prop :=
  let V := D.run w (Vector.ofFn (D.coeff w b))
  ∀ i : Fin N, V.get i + (D.grid.den : ℤ)^(w.length+1) * D.debit w b ≤ 0

instance (w : List Bool) (b : Bool) : Decidable (D.row w b) := by
  unfold row; infer_instance

theorem run_mirror (flip : Fin N → Fin N)
    (put : ∀ a i, D.obs.put (!a) (flip i) = flip (D.obs.put a i)) (w : List Bool)
    (v v' : Vector ℤ N) (eqv : ∀ i, v'.get (flip i) = v.get i) (i : Fin N) :
    (D.run (w.map Bool.not) v').get (flip i) = (D.run w v).get i := by
  induction w generalizing v v' with
  | nil => exact eqv i
  | cons a w ih =>
    apply ih
    intro j
    simp only [step, vector_get, put, eqv]

/-- Folding is only an algebraic identity of local inequalities. The proof
never changes the padding word or assumes it is complement invariant. -/
theorem row_of_mirror (w : List Bool) (b : Bool) (flip : Fin N → Fin N)
    (put : ∀ a i, D.obs.put (!a) (flip i) = flip (D.obs.put a i))
    (coeffs : ∀ i, D.coeff (w.map Bool.not) (!b) (flip i) = D.coeff w b i)
    (debits : D.debit (w.map Bool.not) (!b) = D.debit w b)
    (half : D.row (w.map Bool.not) (!b)) : D.row w b := by
  intro i
  have hv := D.run_mirror flip put w (Vector.ofFn (D.coeff w b))
    (Vector.ofFn (D.coeff (w.map Bool.not) (!b))) (fun j => by
      simpa only [vector_get] using coeffs j) i
  have hh := half (flip i)
  simpa only [List.length_map, hv, debits] using hh

theorem rows_of_ticks (checks : D.tree.every (fun w => D.row w false ∧ D.row w true)) :
    D.model.rows D.grid.anchor ((D.target : ℝ) / S) := by
  intro w hw b t ht hc i
  have both := D.tree.of_every _ checks w hw
  have hrow : D.row w b := by cases b <;> first | exact both.1 | exact both.2
  let V := D.run w (Vector.ofFn (D.coeff w b))
  let f := localCost D.grid.anchor D.obs D.model.q (D.model.r w b) b
  have hh := D.run_sound w f (Vector.ofFn (D.coeff w b)) ((D.grid.den : ℝ) * S)
    (fun j => by simpa only [vector_get, f] using D.coeff_sound w b j) i
  let P := (D.grid.den : ℝ)^(w.length+1)
  have hP : 0 < P := pow_pos (Nat.cast_pos.mpr D.grid.den_pos) _
  have hh' : P * ((S : ℝ) * adj D.grid.anchor D.obs w f i) ≤ (V.get i : ℝ) := by
    simpa only [P, pow_succ, mul_assoc] using hh
  have hr : (V.get i : ℝ) + P *
      ((D.tree.ceiling D.v (b :: w) : ℝ) - (D.v w : ℝ) - (D.target : ℝ)) ≤ 0 := by
    have hri := hrow i
    change V.get i + (D.grid.den : ℤ)^(w.length+1) *
      (D.tree.ceiling D.v (b::w) - D.v w - D.target) ≤ 0 at hri
    dsimp only [P]; exact_mod_cast hri
  have hm : (D.v t : ℝ) ≤ D.tree.ceiling D.v (b :: w) := by
    exact_mod_cast D.tree.le_ceiling D.v (b::w) t ht hc
  have hb : (S : ℝ) * adj D.grid.anchor D.obs w f i + D.v t - D.v w ≤ D.target := by
    apply (mul_le_mul_iff_right₀ hP).mp
    linarith only [hh', hr, mul_le_mul_of_nonneg_left hm hP.le]
  change adj D.grid.anchor D.obs w f i + (D.v t : ℝ)/S - (D.v w : ℝ)/S ≤ (D.target : ℝ)/S
  have hS : 0 < (S : ℝ) := Nat.cast_pos.mpr D.scale_pos
  apply (mul_le_mul_iff_left₀ hS).mp
  simpa only [sub_mul, add_mul, div_mul_cancel₀ _ hS.ne',
    mul_comm (adj D.grid.anchor D.obs w f i) (S : ℝ)] using hb

theorem capacity (checks : D.tree.every (fun w => D.row w false ∧ D.row w true))
    (beta : ℚ) (hb : 0 ≤ beta)
    (target : (D.target : ℚ) ≤ S * (D.grid.s.prob * beta * logTwoLower))
    {d : ℝ} (hd : (D.grid.d.prob : ℝ) ≤ d) (hd1 : d < 1) :
    operationalCapacity d (D.grid.anchor.pos.le.trans hd) hd1.le ≤ (1-d)*(beta : ℝ) := by
  let B := D.tree.words.toFinset.sum (fun w => |D.model.v w|)
  have hv (w : List Bool) (hw : w ∈ D.tree.words) : |D.model.v w| ≤ B :=
    Finset.single_le_sum (fun x _ => abs_nonneg (D.model.v x)) (List.mem_toFinset.mpr hw)
  apply normalized_bound (D.model.ambient D.grid.anchor (D.rows_of_ticks checks) hv) _ hd hd1
  rw [D.grid.sd]
  apply (div_le_iff₀ (Nat.cast_pos.mpr D.scale_pos : (0 : ℝ) < S)).mpr
  have h₁ : (D.target : ℝ) ≤ (S : ℝ) * ((D.grid.s.prob : ℝ) * (beta : ℝ) * (logTwoLower : ℝ)) := by
    exact_mod_cast target
  rw [mul_comm _ (S : ℝ)]
  exact h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_two_enclosure.1
    (mul_nonneg (by exact_mod_cast D.grid.s.pos.le) (by exact_mod_cast hb))) (Nat.cast_nonneg _))

end WindowData
end BdcUpper
