module

public import NetworkCoding.DiamondRelay
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# One message on a discrete memoryless network

The source has no feedback. Each other terminal can transmit using only its
own past observations. The joint output law need not factor across terminals.
In the diamond specialization the destination input is trivial, and its
output is the pair of *current* relay inputs, not two block indices.
Projection preserves error at each length. In the opposite direction a
pipeline incurs one final block of delay but no asymptotic rate loss.
The reduction prints the full joint table, without a promise oracle.
-/

namespace Row11

open NetworkCoding Real Finset

structure Network where
  r : ℕ
  a : ℕ
  X : Fin r → ℕ
  Y : Fin r → ℕ
  u : ℕ
  d : ℕ
  a_pos : 0 < a
  X_pos : ∀ i, 0 < X i
  Y_pos : ∀ i, 0 < Y i
  u_pos : 0 < u
  d_pos : 0 < d
  W : Fin a → ((i : Fin r) → Fin (X i)) → Fin u →
    ((i : Fin r) → Fin (Y i)) → Fin d → ℚ
  nonneg : ∀ x s v y w, 0 ≤ W x s v y w
  row : ∀ x s v, ∑ y, ∑ w, W x s v y w = 1

namespace Network

abbrev Node (G : Network) := Fin G.r ⊕ Bool
def source (G : Network) : G.Node := .inr false
def destination (G : Network) : G.Node := .inr true
abbrev Sample (G : Network) := ((i : Fin G.r) → Fin (G.Y i)) × Fin G.d

structure Code (G : Network) (n M : ℕ) where
  enc : Fin M → Fin n → Fin G.a
  relay : (i : Fin G.r) → (t : Fin n) → (Fin t.val → Fin (G.Y i)) → Fin (G.X i)
  listen : (t : Fin n) → (Fin t.val → Fin G.d) → Fin G.u
  dec : (Fin n → Fin G.d) → Fin M

variable {G : Network} {n M : ℕ}

def past {α : Type} (w : Fin n → α) (t : Fin n) : Fin t.val → α :=
  fun s => w (s.castLT (s.isLt.trans t.isLt))

namespace Code

def blockProb (C : G.Code n M) (m : Fin M) (w : Fin n → G.Sample) : ℝ :=
  ∏ t, (G.W (C.enc m t)
    (fun i => C.relay i t (past (fun j => (w j).1 i) t))
    (C.listen t (past (fun j => (w j).2) t)) (w t).1 (w t).2 : ℝ)

theorem blockProb_nonneg (C : G.Code n M) (m w) : 0 ≤ C.blockProb m w :=
  prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (G.nonneg ..)

theorem sum_blockProb (C : G.Code n M) (m) : ∑ w, C.blockProb m w = 1 := by
  induction n with
  | zero => simp [blockProb]
  | succ n ih =>
    let D : G.Code n M :=
      ⟨fun i t => C.enc i t.castSucc, fun j t => C.relay j t.castSucc,
        fun t => C.listen t.castSucc, fun _ => m⟩
    have step (w : Fin n → G.Sample) (z : G.Sample) :
        C.blockProb m (Fin.snoc w z) = D.blockProb m w *
          (G.W (C.enc m (Fin.last n)) (fun i => C.relay i (Fin.last n) (fun j => (w j).1 i))
            (C.listen (Fin.last n) (fun j => (w j).2)) z.1 z.2 : ℝ) := by
      rw [blockProb, Fin.prod_univ_castSucc]
      have h (t : Fin n) (s : Fin t.val) :
          Fin.snoc (α := fun _ => G.Sample) w z (s.castLT (s.isLt.trans t.castSucc.isLt)) =
            w (s.castLT (s.isLt.trans t.isLt)) :=
        Fin.snoc_castSucc (α := fun _ => G.Sample) z w (s.castLT (s.isLt.trans t.isLt))
      have h' (s : Fin n) :
          Fin.snoc (α := fun _ => G.Sample) w z (s.castLT (s.isLt.trans (Fin.last n).isLt)) =
            w s := Fin.snoc_castSucc (α := fun _ => G.Sample) z w s
      unfold past
      simp only [h, h', Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => G.Sample)), Fintype.sum_prod_type, sum_comm]
    change (∑ w : Fin n → G.Sample, ∑ z : G.Sample, C.blockProb m (Fin.snoc w z)) = 1
    simp_rw [step, ← mul_sum, Fintype.sum_prod_type, ← Rat.cast_sum, G.row, Rat.cast_one, mul_one]
    exact ih D

def successProb (C : G.Code n M) (m : Fin M) : ℝ :=
  ∑ w, if C.dec (fun t => (w t).2) = m then C.blockProb m w else 0

noncomputable def avgError (C : G.Code n M) : ℝ :=
  1 - (M : ℝ)⁻¹ * ∑ m, C.successProb m

/-- At most `d^n` messages occur in the image of the destination decoder. -/
theorem logb_le_of_avgError (C : G.Code n M) (hm : 0 < M) (he : C.avgError ≤ 1 / 2) :
    logb 2 (M : ℝ) ≤ 1 + n * logb 2 (G.d : ℝ) := by
  let S := univ.image C.dec
  have hs : ∑ m ∈ S, C.successProb m = ∑ m, C.successProb m := by
    refine sum_subset (subset_univ _) fun m _ h => ?_
    have hd (w) : C.dec w ≠ m := fun e => h (mem_image.mpr ⟨w,mem_univ _,e⟩)
    simp [successProb, hd]
  have hvol : ∑ m, C.successProb m ≤ (G.d : ℝ)^n := by
    have hc : S.card ≤ G.d^n := card_image_le.trans (by simp)
    rw [← hs]
    calc
      _ ≤ ∑ _m ∈ S, (1 : ℝ) := by
        refine sum_le_sum fun m _ => le_trans ?_ (C.sum_blockProb m).le
        refine sum_le_sum fun w _ => ?_
        split
        · exact le_rfl
        · exact C.blockProb_nonneg m w
      _ = (S.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hm' : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  rw [avgError, inv_mul_eq_div, sub_le_comm, le_div_iff₀ hm'] at he
  have h : (M : ℝ) ≤ 2 * (G.d : ℝ)^n := by linarith only [he, hvol]
  have hd := G.d_pos
  have ht : (1 : ℝ) < 2 := by norm_num
  simpa only [logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (G.d : ℝ)^n ≠ 0),
    logb_self_eq_one ht, logb_pow] using logb_le_logb_of_le ht hm' h

end Code

def Achievable (G : Network) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ (M : ℕ) (C : G.Code n M), 0 < M ∧ R - ε ≤ logb 2 (M : ℝ) / n ∧ C.avgError ≤ ε

noncomputable def capacity (G : Network) : ℝ := sSup {R | G.Achievable R}

theorem zero_achievable (G : Network) : G.Achievable 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : G.Code n 1 := ⟨fun _ _ => ⟨0,G.a_pos⟩, fun i _ _ => ⟨0,G.X_pos i⟩,
    fun _ _ => ⟨0,G.u_pos⟩, fun _ => 0⟩
  refine ⟨1,C,one_pos,by simp [hε.le],?_⟩
  have hd (w) : C.dec w = 0 := Subsingleton.elim _ _
  simp [Code.avgError, Code.successProb, hd, C.sum_blockProb, hε.le]

theorem Achievable.le_output {R : ℝ} (h : G.Achievable R) : R ≤ logb 2 (G.d : ℝ) := by
  by_contra! hgt
  let δ := (R - logb 2 (G.d : ℝ)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgt)
  obtain ⟨N,hN⟩ := h.2 (min δ (1 / 2)) (lt_min hδ (by norm_num))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (1 / δ))
  obtain ⟨hn',hl⟩ := max_lt_iff.mp hn
  have hNn : N < n := by exact_mod_cast hn'
  have hn0 := Nat.zero_lt_of_lt hNn
  obtain ⟨M,C,hm,hr,he⟩ := hN n hNn.le hn0
  have hlog := C.logb_le_of_avgError hm (he.trans (min_le_right _ _))
  have hrate := (le_div_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp
    ((sub_le_sub_left (min_le_left _ _) R).trans hr)
  rw [div_lt_iff₀ hδ] at hl
  dsimp [δ] at hl hrate
  linarith only [hl, hrate, hlog]

theorem capacity_spec (G : Network) : IsGreatest {R | G.Achievable R} G.capacity := by
  have hu : ∀ R, G.Achievable R → R ≤ G.capacity :=
    fun _ h => le_csSup (s := {R | G.Achievable R})
      ⟨logb 2 (G.d : ℝ), fun _ hr => Achievable.le_output hr⟩ h
  refine ⟨⟨hu _ G.zero_achievable, fun ε hε => ?_⟩, fun _ h => hu _ h⟩
  obtain ⟨R,hR,hr⟩ := exists_lt_of_lt_csSup (s := {R | G.Achievable R})
    ⟨0, G.zero_achievable⟩ (show G.capacity - ε / 2 < G.capacity from sub_lt_self _ (half_pos hε))
  obtain ⟨N,hN⟩ := hR.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨M,C,hm,hrate,he⟩ := hN n hn hn'
  exact ⟨M,C,hm,by linarith only [hr,hrate],he.trans (half_lt_self hε).le⟩

end Network

open Network

variable {D : PrimitiveDiamondNet} {p q n M A B : ℕ}

/-- A separate noiseless `p`-bit and `q`-bit link, in parallel with the
original first hop. A zero-bit pipe has one symbol. -/
abbrev embed (D : PrimitiveDiamondNet) (p q : ℕ) : Network where
  r := 2
  a := D.a
  X := ![2^p, 2^q]
  Y := ![D.b, D.c]
  u := 1
  d := 2^p * 2^q
  a_pos := D.a_pos
  X_pos := Fin.forall_fin_two.mpr ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  Y_pos := Fin.forall_fin_two.mpr ⟨D.b_pos, D.c_pos⟩
  u_pos := one_pos
  d_pos := by positivity
  W x s _ y w := if w = finProdFinEquiv (m := 2^p) (n := 2^q) (s 0, s 1)
    then D.W x (y 0) (y 1) else 0
  nonneg x _ _ y _ := ite_nonneg (D.W_nonneg x (y 0) (y 1)) le_rfl
  row x s v := by
    rw [← Equiv.sum_comp (piFinTwoEquiv (fun i => Fin (![D.b, D.c] i))).symm,
      Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    exact D.W_sum_one x

theorem four_nodes (D : PrimitiveDiamondNet) (p q : ℕ) :
    Fintype.card (embed D p q).Node = 4 := by simp [Node, embed]

/-- The joint law is the given first hop times two independent identity channels. -/
theorem embed_components (x v y) (a i : Fin (2^p)) (b j : Fin (2^q)) :
    (embed D p q).W x ((piFinTwoEquiv _).symm (a,b)) v y (finProdFinEquiv (i,j)) =
      D.W x (y 0) (y 1) * (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
  change (if finProdFinEquiv (i,j) = finProdFinEquiv (a,b)
    then D.W x (y 0) (y 1) else 0) = _
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi,hj]

namespace DiamondLink

def traceEquiv (D : PrimitiveDiamondNet) (p q n : ℕ) :
    (Fin n → Fin D.b) × (Fin n → Fin D.c) × (Fin n → Fin (2^p * 2^q)) ≃
      (Fin n → (embed D p q).Sample) where
  toFun w t := ((piFinTwoEquiv _).symm (w.1 t, w.2.1 t), w.2.2 t)
  invFun w := (fun t => (w t).1 0, fun t => (w t).1 1, fun t => (w t).2)
  left_inv _ := rfl
  right_inv w := funext fun t => Prod.ext ((piFinTwoEquiv _).symm_apply_apply (w t).1) rfl

variable (C : (embed D p q).Code n M)

def received (y : Fin n → Fin D.b) (z : Fin n → Fin D.c) (t : Fin n) : Fin (2^p * 2^q) :=
  finProdFinEquiv (C.relay 0 t (past y t), C.relay 1 t (past z t))

theorem trace_prob (m y z v) :
    C.blockProb m (traceEquiv D p q n (y,z,v)) =
      if v = received C y z then D.blockProb (C.enc m) y z else 0 := by
  change (∏ t, ((if v t = received C y z t then D.W (C.enc m t) (y t) (z t) else 0 : ℚ) : ℝ)) = _
  simp only [apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_zero, Fintype.prod_ite_zero,
    ← funext_iff, PrimitiveDiamondNet.blockProb]

/-- Eliminate the deterministic part of the network law. -/
theorem simulate_error (P : DiamondCode D n M A B) (hx : C.enc = P.enc)
    (hd : ∀ y z, C.dec (received C y z) = P.dec (P.relay1 y) (P.relay2 z)) :
    C.avgError = P.avgError := by
  unfold Code.avgError DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine sum_congr rfl fun m _ => ?_
  rw [Code.successProb, ← Equiv.sum_comp (traceEquiv D p q n), Fintype.sum_prod_type,
    DiamondCode.successProb]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  change (∑ v, if C.dec v = m then C.blockProb m (traceEquiv D p q n (y,z,v)) else 0) = _
  rw [sum_eq_single (received C y z)]
  · simp only [trace_prob, ↓reduceIte, hx, hd]
  · intro v _ hv
    simp only [trace_prob, ite_eq_right hv, ite_self]
  · simp

/-- A strictly causal relay's entire transmitted word is a function of
its observation word alone. Use that word as its primitive block index. -/
def project : DiamondCode D n M ((2^p)^n) ((2^q)^n) where
  enc := C.enc
  relay1 y := finFunctionFinEquiv (m := 2^p) (fun t => C.relay 0 t (past y t))
  relay2 z := finFunctionFinEquiv (m := 2^q) (fun t => C.relay 1 t (past z t))
  dec i j := C.dec (fun t => finProdFinEquiv
    (finFunctionFinEquiv.symm i t, finFunctionFinEquiv.symm j t))

theorem project_error : (project C).avgError = C.avgError := by
  symm
  apply simulate_error C _ rfl
  intro y z
  apply congrArg C.dec
  funext t
  let u : Fin n → Fin (2^p) := fun i => C.relay 0 i (past y i)
  let v : Fin n → Fin (2^q) := fun i => C.relay 1 i (past z i)
  exact congrArg finProdFinEquiv (Prod.ext
    (congrFun (finFunctionFinEquiv.symm_apply_apply u) t).symm
    (congrFun (finFunctionFinEquiv.symm_apply_apply v) t).symm)

lemma pipe_bits (n p : ℕ) : logb 2 (↑((2^p)^n : ℕ) : ℝ) = n * (p : ℝ) := by
  simp only [Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

theorem converse {R : ℝ} (hp : D.c1 = p) (hq : D.c2 = q)
    (h : (embed D p q).Achievable R) : DiamondAchievable D R := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h.2 ε hε
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨M,C,hm,hr,he⟩ := hN n hn hn'
  exact ⟨M,_,_,project C,hm,by positivity,by positivity,
    by rw [pipe_bits, hp, Rat.cast_natCast], by rw [pipe_bits, hq, Rat.cast_natCast],
    hr, (project_error C).le.trans he⟩

end DiamondLink

namespace Pipeline

variable {k l : ℕ} {α : Type}

/-- `k` data blocks of length `n` followed by `l` unused first-hop symbols. -/
def frame (k n l : ℕ) (α : Type) :
    (Fin k → Fin n → α) × (Fin l → α) ≃ (Fin (k*n+l) → α) :=
  let flat := (Equiv.curry (Fin k) (Fin n) α).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl α))
  (flat.prodCongr (Equiv.refl _)).trans (Fin.appendEquiv _ _)

def data (w : Fin (k*n+l) → α) (j : Fin k) (i : Fin n) :=
  w (Fin.castAdd l (finProdFinEquiv (j,i)))

lemma data_frame (w : (Fin k → Fin n → α) × (Fin l → α)) :
    data (frame k n l α w) = w.1 :=
  congrArg Prod.fst ((frame k n l α).symm_apply_apply w)

lemma prob_frame (x : (Fin k → Fin n → Fin D.a) × (Fin l → Fin D.a))
    (y : (Fin k → Fin n → Fin D.b) × (Fin l → Fin D.b))
    (z : (Fin k → Fin n → Fin D.c) × (Fin l → Fin D.c)) :
    D.blockProb (frame k n l _ x) (frame k n l _ y) (frame k n l _ z) =
      (∏ j, D.blockProb (x.1 j) (y.1 j) (z.1 j)) * D.blockProb x.2 y.2 z.2 := by
  unfold PrimitiveDiamondNet.blockProb
  rw [Fin.prod_univ_add, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp [frame, -Fin.natAdd_eq_addNat]

variable (P : DiamondCode D n M A B)

def train (k l : ℕ) : DiamondCode D (k*n+l) (M^k) (A^k) (B^k) where
  enc m := frame k n l _ (fun j => P.enc (finFunctionFinEquiv.symm m j), fun _ => ⟨0,D.a_pos⟩)
  relay1 y := finFunctionFinEquiv (fun j => P.relay1 (data y j))
  relay2 z := finFunctionFinEquiv (fun j => P.relay2 (data z j))
  dec i j := finFunctionFinEquiv (fun t =>
    P.dec (finFunctionFinEquiv.symm i t) (finFunctionFinEquiv.symm j t))

lemma train_mass (m : Fin k → Fin M)
    (y : (Fin k → Fin n → Fin D.b) × (Fin l → Fin D.b))
    (z : (Fin k → Fin n → Fin D.c) × (Fin l → Fin D.c)) :
    (if (train P k l).dec ((train P k l).relay1 (frame k n l _ y))
        ((train P k l).relay2 (frame k n l _ z)) = finFunctionFinEquiv m then
      D.blockProb ((train P k l).enc (finFunctionFinEquiv m)) (frame k n l _ y) (frame k n l _ z)
    else 0) =
      (∏ j, if P.dec (P.relay1 (y.1 j)) (P.relay2 (z.1 j)) = m j then
        D.blockProb (P.enc (m j)) (y.1 j) (z.1 j) else 0) *
          D.blockProb (fun _ => ⟨0,D.a_pos⟩) y.2 z.2 := by
  simp only [train, data_frame, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, prob_frame,
    Fintype.prod_ite_zero, ← funext_iff, ite_mul, zero_mul]

lemma train_success (l : ℕ) (m : Fin k → Fin M) :
    (train P k l).successProb (finFunctionFinEquiv m) = ∏ j, P.successProb (m j) := by
  rw [DiamondCode.successProb, ← Equiv.sum_comp (frame k n l (Fin D.b)), Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (frame k n l (Fin D.c)), Fintype.sum_prod_type, train_mass]
  simp only [← mul_sum, ← sum_mul, D.sum_blockProb, mul_one]
  unfold DiamondCode.successProb
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum]

theorem train_avgSuccess (k l : ℕ) : (train P k l).avgSuccess = P.avgSuccess ^ k := by
  rw [DiamondCode.avgSuccess, ← Equiv.sum_comp finFunctionFinEquiv]
  simp_rw [train_success, ← Fintype.prod_sum]
  simp [DiamondCode.avgSuccess, mul_pow]

theorem train_error (k l : ℕ) : (train P k l).avgError ≤ k * P.avgError := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ P.avgSuccess by linarith [P.avgSuccess_nonneg]) k
  rw [DiamondCode.avgError, train_avgSuccess, DiamondCode.avgError]
  linarith

variable {b s : ℕ}

def send (h : A ≤ s^n) (a : Fin A) : Fin n → Fin s :=
  finFunctionFinEquiv.symm (a.castLE h)

def read (ha : 0 < A) (w : Fin n → Fin s) : Fin A :=
  ⟨(finFunctionFinEquiv w).val % A, Nat.mod_lt _ ha⟩

lemma read_send (ha : 0 < A) (h : A ≤ s^n) (a : Fin A) : read ha (send h a) = a := by
  apply Fin.ext
  simp [read, send, Nat.mod_eq_of_lt a.isLt]

/-- The `i`th digit of index `j` goes out exactly one block later. -/
def slot (hl : n ≤ l) (a : Fin k × Fin n) : Fin (k*n+l) :=
  ⟨(finProdFinEquiv a).val + n, Nat.add_lt_add_of_lt_of_le (finProdFinEquiv a).isLt hl⟩

lemma slot_injective (hl : n ≤ l) : Function.Injective (slot (k := k) hl) := by
  intro a b h
  exact finProdFinEquiv.injective (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))

lemma before_slot (hl : n ≤ l) (j : Fin k) (i t : Fin n) :
    (finProdFinEquiv (j,i)).val < (slot hl (j,t)).val := by
  change i.val + n * j.val < t.val + n * j.val + n
  omega

/-- Outside forwarding slots the relay sends a fixed symbol. At a slot
every coordinate read by the block compressor belongs to the strict past. -/
noncomputable def forward (hl : n ≤ l) (hb : 0 < b) (hs : 0 < s) (h : A ≤ s^n)
    (f : (Fin n → Fin b) → Fin A) (t : Fin (k*n+l)) (w : Fin t.val → Fin b) : Fin s :=
  Function.extend (slot (k := k) hl)
    (fun a => send h (f fun i =>
      if hi : (finProdFinEquiv (a.1,i)).val < t.val then
        w ⟨(finProdFinEquiv (a.1,i)).val,hi⟩ else ⟨0,hb⟩) a.2)
    (fun _ => ⟨0,hs⟩) t

lemma forward_slot (hl : n ≤ l) (hb : 0 < b) (hs : 0 < s) (h : A ≤ s^n)
    (f : (Fin n → Fin b) → Fin A) (w : Fin (k*n+l) → Fin b) (j : Fin k) (i : Fin n) :
    forward hl hb hs h f (slot hl (j,i)) (past w (slot hl (j,i))) =
      send h (f (data w j)) i := by
  rw [forward, (slot_injective hl).extend_apply]
  simp only [before_slot, ↓reduceDIte]
  rfl

variable (hl : n ≤ l) (ha : 0 < A) (hb : 0 < B) (hA : A ≤ (2^p)^n) (hB : B ≤ (2^q)^n)

noncomputable def run (k : ℕ) : (embed D p q).Code (k*n+l) (M^k) where
  enc := (train P k l).enc
  relay := (piFinTwoEquiv (fun i => (t : Fin (k*n+l)) →
    (Fin t.val → Fin ((embed D p q).Y i)) → Fin ((embed D p q).X i))).symm
    (forward hl D.b_pos (Nat.two_pow_pos p) hA P.relay1,
     forward hl D.c_pos (Nat.two_pow_pos q) hB P.relay2)
  listen _ _ := 0
  dec w := finFunctionFinEquiv fun j => P.dec
    (read ha (fun i => (finProdFinEquiv.symm (w (slot hl (j,i)))).1))
    (read hb (fun i => (finProdFinEquiv.symm (w (slot hl (j,i)))).2))

theorem run_error (k : ℕ) : (run P hl ha hb hA hB k).avgError = (train P k l).avgError := by
  apply DiamondLink.simulate_error _ _ rfl
  intro y z
  have step (j : Fin k) (i : Fin n) :
      DiamondLink.received (run P hl ha hb hA hB k) y z (slot hl (j,i)) =
        finProdFinEquiv (send hA (P.relay1 (data y j)) i, send hB (P.relay2 (data z j)) i) :=
    congrArg finProdFinEquiv (Prod.ext
      (forward_slot hl D.b_pos (Nat.two_pow_pos p) hA P.relay1 y j i)
      (forward_slot hl D.c_pos (Nat.two_pow_pos q) hB P.relay2 z j i))
  change finFunctionFinEquiv (fun j => P.dec
    (read ha (fun i => (finProdFinEquiv.symm
      (DiamondLink.received (run P hl ha hb hA hB k) y z (slot hl (j,i)))).1))
    (read hb (fun i => (finProdFinEquiv.symm
      (DiamondLink.received (run P hl ha hb hA hB k) y z (slot hl (j,i)))).2))) = _
  simp only [step, Equiv.symm_apply_apply, read_send, train]

lemma fits (ha : 0 < A) (h : logb 2 (A : ℝ) ≤ n * (p : ℝ)) : A ≤ (2^p)^n := by
  have ht : (1 : ℝ) < 2 := by norm_num
  rw [← Nat.cast_le (α := ℝ), ← logb_le_logb ht (by positivity) (by positivity),
    DiamondLink.pipe_bits]
  exact h

lemma lengths {N t : ℕ} (ht : max N (k+1) * (k+1) ≤ t) :
    ∃ n l, N ≤ n ∧ 0 < n ∧ n ≤ l ∧ (l : ℝ) ≤ 2*n ∧ t = k*n+l := by
  have hk : 0 < k+1 := Nat.succ_pos k
  have hn := (Nat.le_div_iff_mul_le hk).mpr ht
  have he := Nat.mod_add_div t (k+1)
  rw [Nat.succ_mul] at he
  have hr := Nat.mod_lt t hk
  have hs : t/(k+1) + t%(k+1) ≤ 2 * (t/(k+1)) := by omega
  exact ⟨t/(k+1), t/(k+1) + t%(k+1), by omega, by omega, by omega, by exact_mod_cast hs, by omega⟩

lemma rate {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hk : 0 < k) (hn : 0 < n)
    (hcost : 4 * R ≤ k * ε) (hl' : (l : ℝ) ≤ 2*n)
    (h : R - ε / 2 ≤ logb 2 (M : ℝ) / n) :
    R - ε ≤ logb 2 (↑(M^k) : ℝ) / ↑(k*n+l) := by
  rw [le_div_iff₀ (by positivity)] at h ⊢
  rw [Nat.cast_pow, logb_pow, Nat.cast_add, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left hl' hR, mul_nonneg hε.le (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- Fix the number of data blocks before invoking achievability. The
remainder after division is absorbed into the final flushing block. -/
theorem direct {R : ℝ} (hp : D.c1 = p) (hq : D.c2 = q)
    (h : DiamondAchievable D R) : (embed D p q).Achievable R := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (4 * R / ε)
  have hkr : (0 : ℝ) < k := (div_nonneg (mul_nonneg (by norm_num) h.1) hε.le).trans_lt hk
  obtain ⟨N,hN⟩ := h.2 (min (ε / 2) (ε / k)) (lt_min (half_pos hε) (div_pos hε hkr))
  refine ⟨max N (k+1) * (k+1), fun t ht _ => ?_⟩
  obtain ⟨n,l,hNn,hn,hl,hl',rfl⟩ := lengths ht
  obtain ⟨M,A,B,P,hm,ha,hb,hA,hB,hr,he⟩ := hN n hNn hn
  rw [hp, Rat.cast_natCast] at hA
  rw [hq, Rat.cast_natCast] at hB
  refine ⟨M^k, run P hl ha hb (fits ha hA) (fits hb hB) k, pow_pos hm _,
    rate h.1 hε (Nat.cast_pos.mp hkr) hn ((div_lt_iff₀ hε).mp hk).le hl'
      ((sub_le_sub_left (min_le_left _ _) R).trans hr), ?_⟩
  rw [run_error]
  exact (train_error P k l).trans ((le_div_iff₀' hkr).mp (he.trans (min_le_right _ _)))

end Pipeline

/-- No loss in either direction, for an arbitrary (possibly correlated)
rational first hop and any two integer bit budgets. -/
theorem achievable_embed_iff (hp : D.c1 = p) (hq : D.c2 = q) (R : ℝ) :
    (embed D p q).Achievable R ↔ DiamondAchievable D R :=
  ⟨DiamondLink.converse hp hq, Pipeline.direct hp hq⟩

theorem capacity_embed (hp : D.c1 = p) (hq : D.c2 = q) :
    (embed D p q).capacity = DiamondCapacity D :=
  congrArg sSup (Set.ext (achievable_embed_iff hp hq))

/-! ## An effective reduction on explicit joint tables -/

/-- Source, destination input and output sizes, the two lists of relay
alphabet sizes, and all entries of the joint law as reduced fractions. -/
abbrev RawNetwork := ℕ × ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ)

namespace Network

def tableSize (G : Network) :=
  (G.a * G.u) * ((∏ i, G.Y i) * ((∏ i, G.X i) * G.d))

def index (G : Network) :
    (Fin G.a × Fin G.u) × ((i : Fin G.r) → Fin (G.Y i)) ×
      ((i : Fin G.r) → Fin (G.X i)) × Fin G.d ≃ Fin G.tableSize :=
  let sw := (finPiFinEquiv (n := G.X)).prodCongr (Equiv.refl (Fin G.d))
  let ysw := (finPiFinEquiv (n := G.Y)).prodCongr (sw.trans finProdFinEquiv)
  (finProdFinEquiv.prodCongr (ysw.trans finProdFinEquiv)).trans finProdFinEquiv

def toRaw (G : Network) : RawNetwork :=
  (G.a, G.u, G.d, List.ofFn G.X, List.ofFn G.Y,
    List.ofFn fun k =>
      let e := G.index.symm k
      nonnegRatPair (G.W e.1.1 e.2.2.1 e.1.2 e.2.1 e.2.2.2))

theorem toRaw_entry (G : Network) (x s v y w) :
    G.toRaw.2.2.2.2.2[(G.index ((x,v),y,s,w)).val]? = some (nonnegRatPair (G.W x s v y w)) := by
  simp only [toRaw, List.getElem?_ofFn, dite_eq_left (G.index ((x,v),y,s,w)).isLt,
    Fin.eta, Equiv.symm_apply_apply]

theorem toRaw_injective : Function.Injective toRaw := by
  rintro ⟨r,a,X,Y,u,d,ha,hX,hY,hu,hd,W,hw,hs⟩
    ⟨r',a',X',Y',u',d',ha',hX',hY',hu',hd',W',hw',hs'⟩ h
  simp only [toRaw, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,hx,hy,ht⟩ := h
  have hr : r = r' := by simpa using congrArg List.length hx
  subst r'
  obtain rfl := List.ofFn_injective hx
  obtain rfl := List.ofFn_injective hy
  let G : Network := ⟨r,a,X,Y,u,d,ha,hX,hY,hu,hd,W,hw,hs⟩
  let H : Network := ⟨r,a,X,Y,u,d,ha,hX,hY,hu,hd,W',hw',hs'⟩
  congr 1
  funext x s v y w
  have he := congrArg (fun l : List (ℕ × ℕ) => l[(G.index ((x,v),y,s,w)).val]?) ht
  have eq := Option.some.inj ((G.toRaw_entry x s v y w).symm.trans
    (he.trans (H.toRaw_entry x s v y w)))
  exact (nonnegRatPair_div (hw x s v y w)).symm.trans
    ((congrArg (fun z : ℕ × ℕ => (z.1 : ℚ) / z.2) eq).trans (nonnegRatPair_div (hw' x s v y w)))

end Network

namespace Compiler

/-- Mixed radix numbers start with the least significant coordinate.
The destination instead uses `finProdFinEquiv`, as does the original first hop. -/
def entry (r : RawDiamond) (a b x y s w : ℕ) : ℕ × ℕ :=
  let c := r.1.2.1
  let d := r.1.2.2.1
  if w = s / a % b + b * (s % a) then
    r.1.2.2.2.getD (y / c % d + d * (y % c) + c*d*x) (0,1)
  else (0,1)

def cell (r : RawDiamond) (a b ny nx k : ℕ) : ℕ × ℕ :=
  let d := a*b
  let stride := ny * (nx*d)
  let i := k % stride
  let j := i % (nx*d)
  entry r a b (k / stride / 1) (i / (nx*d)) (j / d) (j % d)

def compile (r : RawDiamond) : RawNetwork :=
  let a := 2^r.2.1.1
  let b := 2^r.2.2.1
  let c := r.1.2.1
  let d := r.1.2.2.1
  (r.1.1, 1, a*b, [a,b], [c,d],
    (List.range ((r.1.1 * 1) * (c*d * (a*b * (a*b))))).map (cell r a b (c*d) (a*b)))

lemma digits (a b : ℕ) (i : Fin (∏ j, ![a,b] j)) :
    let v := (finPiFinEquiv (n := ![a,b])).symm i
    (v 0).val = i.val % a ∧ (v 1).val = i.val / a % b := by
  change i.val / (∏ j : Fin 0, ![a,b] (j.castLE (by decide))) % a = _ ∧
    i.val / (∏ j : Fin 1, ![a,b] (j.castLE (by decide))) % b = _
  simp

lemma entry_spec (D : PrimitiveDiamondNet) (a b : ℕ) (x : Fin D.a)
    (y : Fin (∏ j, ![D.b,D.c] j)) (s : Fin (∏ j, ![a,b] j)) (w : Fin (a*b)) :
    let t := (finPiFinEquiv (n := ![a,b])).symm s
    let z := (finPiFinEquiv (n := ![D.b,D.c])).symm y
    entry D.toRaw a b x.val y.val s.val w.val = nonnegRatPair
      (if w = finProdFinEquiv (m := a) (n := b) (t 0,t 1) then D.W x (z 0) (z 1) else 0) := by
  intro t z
  have hs : (finProdFinEquiv (m := a) (n := b) (t 0,t 1)).val =
      s.val / a % b + b * (s.val % a) := by
    exact congrArg₂ (· + ·) (digits a b s).2 (congrArg (b * ·) (digits a b s).1)
  have hy : (finProdFinEquiv (x, finProdFinEquiv (m := D.b) (n := D.c) (z 0,z 1))).val =
      y.val / D.b % D.c + D.c * (y.val % D.b) + D.b*D.c*x.val := by
    exact congrArg (· + D.b*D.c*x.val) (congrArg₂ (· + ·) (digits D.b D.c y).2
      (congrArg (D.c * ·) (digits D.b D.c y).1))
  unfold entry
  change (if w.val = _ then D.toRaw.1.2.2.2.getD
    (y.val / D.b % D.c + D.c * (y.val % D.b) + D.b*D.c*x.val) (0,1) else (0,1)) = _
  simp only [Fin.ext_iff, hs]
  rw [← hy, List.getD_eq_getElem?_getD, D.toRaw_prob x (z 0) (z 1)]
  split <;> rfl

theorem compile_spec (hp : D.c1 = p) (hq : D.c2 = q) :
    compile D.toRaw = (embed D p q).toRaw := by
  have ha : D.toRaw.2.1.1 = p := by simp [PrimitiveDiamondNet.toRaw, nonnegRatPair, hp]
  have hb : D.toRaw.2.2.1 = q := by simp [PrimitiveDiamondNet.toRaw, nonnegRatPair, hq]
  simp only [compile, ha, hb, Network.toRaw]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simp [List.ofFn_succ]
  · simp [List.ofFn_succ, PrimitiveDiamondNet.toRaw]
  have hX : 2^p * 2^q = ∏ i, (embed D p q).X i := (Fin.prod_univ_two (embed D p q).X).symm
  have hY : D.b * D.c = ∏ i, (embed D p q).Y i := (Fin.prod_univ_two (embed D p q).Y).symm
  apply List.ext_getElem (by simp [tableSize, embed, PrimitiveDiamondNet.toRaw, Fin.prod_univ_two])
  intro k _ hk
  rw [List.length_ofFn] at hk
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  change cell D.toRaw (2^p) (2^q) (D.b * D.c) (2^p * 2^q) k = _
  refine (congrArg₂ (fun u v => cell D.toRaw (2^p) (2^q) u v k) hY hX).trans ?_
  let i := (⟨k,hk⟩ : Fin (embed D p q).tableSize)
  let xy := finProdFinEquiv.symm i
  let ys := finProdFinEquiv.symm xy.2
  let sw := finProdFinEquiv.symm ys.2
  exact entry_spec D (2^p) (2^q) (finProdFinEquiv.symm xy.1).1 ys.1 sw.1 sw.2

open Primrec in
theorem primrec_compile : Primrec compile := by
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hm : Primrec (fun r : RawDiamond => r.1.1) := fst.comp fst
  have ha : Primrec (fun r : RawDiamond => 2^r.2.1.1) :=
    hp.comp (const 2) (fst.comp (fst.comp snd))
  have hb : Primrec (fun r : RawDiamond => 2^r.2.2.1) :=
    hp.comp (const 2) (fst.comp (snd.comp snd))
  have hc : Primrec (fun r : RawDiamond => r.1.2.1) := fst.comp (snd.comp fst)
  have hd : Primrec (fun r : RawDiamond => r.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have ht : Primrec (fun r : RawDiamond => r.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have hx := nat_mul.comp ha hb
  have hy := nat_mul.comp hc hd
  have hw := nat_mul.comp hx hx
  have hl := nat_mul.comp hy hw
  have he : Primrec₂ (fun r => cell r (2^r.2.1.1) (2^r.2.2.1)
      (r.1.2.1 * r.1.2.2.1) (2^r.2.1.1 * 2^r.2.2.1)) := by
    have h1 : Primrec (fun v : RawDiamond × ℕ => v.1) := fst
    have hi := nat_mod.comp snd (hl.comp h1)
    have hj := nat_mod.comp hi (hw.comp h1)
    have hs := nat_div.comp hj (hx.comp h1)
    have hv := nat_mod.comp hj (hx.comp h1)
    have hrow := nat_div.comp (nat_div.comp snd (hl.comp h1)) (const 1)
    have hcol := nat_div.comp hi (hw.comp h1)
    have perm {a b j : RawDiamond × ℕ → ℕ} (u : Primrec a) (v : Primrec b) (w : Primrec j) :=
      nat_add.comp (nat_mod.comp (nat_div.comp w u) v) (nat_mul.comp v (nat_mod.comp w u))
    have hget := (list_getD (0,1)).comp (ht.comp h1)
      (nat_add.comp (perm (hc.comp h1) (hd.comp h1) hcol) (nat_mul.comp (hy.comp h1) hrow))
    exact (Primrec.ite (Primrec.eq.comp hv (perm (ha.comp h1) (hb.comp h1) hs))
      hget (const (0,1))).to₂
  exact hm.pair ((const 1).pair (hx.pair ((list_cons.comp ha (list_cons.comp hb (const []))).pair
    ((list_cons.comp hc (list_cons.comp hd (const []))).pair
      (list_map (list_range.comp (nat_mul.comp (nat_mul.comp hm (const 1)) hl)) he)))))

end Compiler

open NetworkCoding.Diamond

/-- A machine may diverge except on the embedded diamonds with strictly
positive dyadic product first hops and equal pipes of at least three bits.
Smaller equal pipes have capacity at most four, so answering zero there
would still give a fixed-error algorithm for the source problem. -/
theorem noisy_network_fixed_error_uncomputable_on_diamonds (ε : ℝ) :
    ¬ ∃ f : RawNetwork →. RawEstimate, Partrec f ∧ ∀ W, PositiveDyadic W → ∀ c, 3 ≤ c →
      let G := embed (natDiamond W (c,c)) c c
      ∃ q ∈ f G.toRaw, |estimateValue q - G.capacity| ≤ ε := by
  rintro ⟨f,hf,h⟩
  let large := fun r : RawDiamond => decide (3 ≤ r.2.1.1)
  have hl : Computable large := Primrec.nat_le.decide.to_comp.comp (Computable.const 3)
    (Computable.fst.comp (Computable.fst.comp Computable.snd))
  refine diamond_fixed_error_uncomputable_on_positive_dyadic (max ε 4)
    ⟨_, Partrec.cond hl (hf.comp Compiler.primrec_compile.to_comp)
      (Computable.const (false,0,0)).partrec, fun W hw c _ => ?_⟩
  have hp : (natDiamond W (c,c)).c1 = (c : ℚ) := rfl
  have hq : (natDiamond W (c,c)).c2 = (c : ℚ) := rfl
  have ht : large (natDiamond W (c,c)).toRaw = decide (3 ≤ c) := by
    simp [large,PrimitiveDiamondNet.toRaw,nonnegRatPair,hp]
  change ∃ q ∈ cond (large (natDiamond W (c,c)).toRaw)
      (f (Compiler.compile (natDiamond W (c,c)).toRaw)) (Part.some (false,0,0)),
    |estimateValue q - DiamondCapacity (natDiamond W (c,c))| ≤ max ε 4
  rw [ht]
  by_cases hc : 3 ≤ c
  · rw [decide_eq_true hc,Bool.cond_true,Compiler.compile_spec hp hq,← capacity_embed hp hq]
    obtain ⟨q,hq',he⟩ := h W hw c hc
    exact ⟨q,hq',he.trans (le_max_left _ _)⟩
  · rw [decide_eq_false hc,Bool.cond_false]
    refine ⟨_,Part.mem_some _,le_trans ?_ (le_max_right _ _)⟩
    have hu := diamond_capacity_le_sum (natDiamond W (c,c))
    rw [hp,hq,Rat.cast_natCast] at hu
    have hb : (c : ℝ) ≤ 2 := by exact_mod_cast (show c ≤ 2 by omega)
    rw [show estimateValue (false,0,0) = 0 by simp [estimateValue],
      zero_sub,abs_neg,abs_of_nonneg (diamondCapacity_nonneg _)]
    linarith only [hu,hb]

theorem noisy_network_capacity_not_partrec (ε : ℝ) :
    ¬ ∃ f : RawNetwork →. RawEstimate, Partrec f ∧ ∀ G : Network, Fintype.card G.Node = 4 →
      ∃ q ∈ f G.toRaw, |estimateValue q - G.capacity| ≤ ε := by
  rintro ⟨f,hf,h⟩
  exact noisy_network_fixed_error_uncomputable_on_diamonds ε
    ⟨f,hf,fun W _ c _ => h _ (four_nodes (natDiamond W (c,c)) c c)⟩

/-- Row 11: no uniform fixed-additive-error estimator of the single-message
operational capacity of finite rational discrete memoryless networks. -/
theorem noisy_network_capacity_uncomputable (ε : ℝ) :
    ¬ ∃ f : RawNetwork → RawEstimate, Computable f ∧ ∀ G : Network,
      |estimateValue (f G.toRaw) - G.capacity| ≤ ε := by
  rintro ⟨f,hf,h⟩
  exact noisy_network_capacity_not_partrec ε
    ⟨_,hf.partrec,fun G _ => ⟨_,Part.mem_some _,h G⟩⟩

#print axioms Network.Code.blockProb_nonneg
#print axioms Network.Code.sum_blockProb
#print axioms Network.Code.logb_le_of_avgError
#print axioms Network.zero_achievable
#print axioms Network.Achievable.le_output
#print axioms Network.capacity_spec
#print axioms four_nodes
#print axioms embed_components
#print axioms DiamondLink.trace_prob
#print axioms DiamondLink.simulate_error
#print axioms DiamondLink.project_error
#print axioms DiamondLink.pipe_bits
#print axioms DiamondLink.converse
#print axioms Pipeline.data_frame
#print axioms Pipeline.prob_frame
#print axioms Pipeline.train_mass
#print axioms Pipeline.train_success
#print axioms Pipeline.train_avgSuccess
#print axioms Pipeline.train_error
#print axioms Pipeline.read_send
#print axioms Pipeline.slot_injective
#print axioms Pipeline.before_slot
#print axioms Pipeline.forward_slot
#print axioms Pipeline.run_error
#print axioms Pipeline.fits
#print axioms Pipeline.lengths
#print axioms Pipeline.rate
#print axioms Pipeline.direct
#print axioms achievable_embed_iff
#print axioms capacity_embed
#print axioms Network.toRaw_entry
#print axioms Network.toRaw_injective
#print axioms Compiler.digits
#print axioms Compiler.entry_spec
#print axioms Compiler.compile_spec
#print axioms Compiler.primrec_compile
#print axioms noisy_network_fixed_error_uncomputable_on_diamonds
#print axioms noisy_network_capacity_not_partrec
#print axioms noisy_network_capacity_uncomputable

end Row11

end
