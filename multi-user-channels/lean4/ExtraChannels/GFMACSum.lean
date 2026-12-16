module

public import ExtraChannels.GFMAC
public import ExtraChannels.FeedbackBCConverse

@[expose] public section

/-!
# The ordinary sum for two senders with private generalized feedback

The senders both see the past fresh tables; only the first sees the queries.
They propose a table for the negative read. Agreement is tested once for
an entire vector of parallel uses, with a fixed substitute on disagreement.
The receiver sees only the second output of the feedback broadcast channel.

For the converse, simulate both encoders at a broadcast encoder, putting
the *pair* of messages at receiver two. Receiver one carries a fresh
independent message. Its uncertainty costs at most two bits per vector:
given either sender's private data and the shared tape, one bit determines
the effective table. This loss does not scale with the vector width.
-/

noncomputable section

namespace ExtraChannels.GFMAC2

open Finset Relay FeedbackBC SubgroupTestValue
open scoped BigOperators

def sumCapacity (V : GFMAC2) (z : Bool) : ℝ :=
  sSup ((fun R => R.1 + R.2) '' Region V z)

theorem sum_max (V : GFMAC2) (z : Bool) :
    IsGreatest ((fun R => R.1 + R.2) '' Region V z) (sumCapacity V z) := by
  simpa only [tilted, one_mul, sumCapacity] using tilted_max V z 1

namespace Agreement

/-- A fresh uniform draw, recoverable from the packed pair of feedback
symbols. Neither encoder has access to the packed pair itself. -/
structure Draw (E : Type) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  radix : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  signal : E → Fin c
  seed : Fin c → E
  recover : Function.LeftInverse seed signal
  out : Fin a → Fin b → E → Fin d

namespace Draw

variable {E : Type} [Fintype E] [Nonempty E] (S : Draw E)

abbrev row (s : Fin S.a) (v : Fin S.b) : VisibleSpec E where
  a := 1
  b := S.c
  c := S.d
  a_pos := one_pos
  b_pos := S.hc
  c_pos := S.hd
  out _ e := (S.signal e, S.out s v e)
  seed p := S.seed p.1
  recover _ := S.recover

abbrev channel : GFMAC2 := ({
  a := S.a
  b := S.b
  c := S.c
  d := S.d
  a_pos := S.ha
  b_pos := S.hb
  c_pos := S.hc
  d_pos := S.hd
  W s v := (S.row s v).channel.W 0
  W_nonneg s v := (S.row s v).channel.W_nonneg 0
  W_sum_one s v := (S.row s v).channel.W_sum_one 0 }, S.radix)

def left (e : E) : Fin (S.radix + 1) := obs₁ S.channel (S.signal e)
def right (e : E) : Fin S.c := obs₂ S.channel (S.signal e)

variable {n M N : ℕ} (C : Code S.channel n M N)

def play (i : Fin M) (j : Fin N) (e : Fin n → E) (t : Fin n) : Fin S.d :=
  S.out (C.enc₁ i t (fun k => S.left (FeedbackBCCode.past e t k)))
    (C.enc₂ j t (fun k => S.right (FeedbackBCCode.past e t k))) (e t)

theorem mass (i j r y) :
    C.blockProb i j r y =
      if r = S.signal ∘ (S.seed ∘ r) ∧ y = S.play C i j (S.seed ∘ r)
      then ((Fintype.card E : ℝ)^n)⁻¹ else 0 := by
  let f (t : Fin n) :=
    S.out (C.enc₁ i t (fun k => obs₁ S.channel (FeedbackBCCode.past r t k)))
      (C.enc₂ j t (fun k => obs₂ S.channel (FeedbackBCCode.past r t k))) (S.seed (r t))
  change (∏ t, ((if (r t, y t) = (S.signal (S.seed (r t)), f t) then
    1 / (Fintype.card E : ℚ) else 0 : ℚ) : ℝ)) = _
  simp only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, Prod.mk.injEq,
    Fintype.prod_ite_zero, forall_and, prod_const, card_univ, Fintype.card_fin]
  simp only [← funext_iff]
  by_cases h : r = S.signal ∘ (S.seed ∘ r)
  · have hy : f = S.play C i j (S.seed ∘ r) := by
      funext t
      unfold f play
      have hp : FeedbackBCCode.past r t =
          S.signal ∘ FeedbackBCCode.past (S.seed ∘ r) t :=
        funext fun k => congrFun h (k.castLT (k.isLt.trans t.isLt))
      rw [hp]
      rfl
    simp [hy, one_div, Function.comp_def]
  · simp only [Function.comp_def] at h ⊢
    simp only [h, false_and, ↓reduceIte]

theorem zeroError_iff : C.ZeroError ↔ ∀ i j e, C.dec (S.play C i j e) = (i,j) := by
  constructor
  · intro hz i j e
    have h : S.seed ∘ (S.signal ∘ e) = e := funext fun _ => S.recover _
    apply hz i j (S.signal ∘ e)
    rw [S.mass, h, ite_eq_left ⟨rfl,rfl⟩]
    positivity
  · intro h i j r y hp
    rw [S.mass] at hp
    split at hp
    · rename_i he
      rw [he.2, h]
    · exact (lt_irrefl _ hp).elim

theorem error_eq :
    C.avgJointError = 𝔼 p : (Fin M × Fin N) × (Fin n → E),
      if C.dec (S.play C p.1.1 p.1.2 p.2) = p.1 then (0 : ℝ) else 1 := by
  let w i j (p : (Fin n → Fin S.c) × (Fin n → Fin S.d)) :=
    if C.dec p.2 = (i,j) then (0 : ℝ) else C.blockProb i j p.1 p.2
  have hw (i j) : ∑ r, ∑ y, w i j (r,y) = ∑ e,
      (if C.dec (S.play C i j e) = (i,j) then (0 : ℝ) else 1) / (Fintype.card E : ℝ)^n := by
    rw [← Fintype.sum_prod_type (w i j)]
    let f := fun e => (S.signal ∘ e, S.play C i j e)
    have h (e) : S.seed ∘ (f e).1 = e := funext fun _ => S.recover _
    symm
    have hi : Function.LeftInverse (fun p => S.seed ∘ p.1) f := h
    refine Fintype.sum_of_injective f hi.injective _ _ ?_ ?_
    · rintro ⟨r,y⟩ hn
      have he : ¬ (r = S.signal ∘ (S.seed ∘ r) ∧ y = S.play C i j (S.seed ∘ r)) :=
        fun a => hn ⟨_, Prod.ext a.1.symm a.2.symm⟩
      simp only [w, S.mass, ite_eq_right he, ite_self]
    · intro e
      simp only [w, S.mass, h]
      change _ = if C.dec (S.play C i j e) = (i,j) then _ else _
      split <;> simp [f, one_div]
  change (∑ j, (∑ i, ∑ r, ∑ y, w i j (r,y)) / M) / N = _
  simp_rw [hw, ← sum_div]
  rw [sum_comm, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Fintype.sum_prod_type]
  ring

def pad {l : ℕ} (h : n ≤ l) : Code S.channel l M N where
  enc₁ i t u := if ht : t.val < n then C.enc₁ i ⟨t,ht⟩ u else ⟨0,S.ha⟩
  enc₂ j t u := if ht : t.val < n then C.enc₂ j ⟨t,ht⟩ u else ⟨0,S.hb⟩
  dec y := C.dec (fun t => y (t.castLE h))

theorem zero_pad (hz : C.ZeroError) {l : ℕ} (h : n ≤ l) : (S.pad C h).ZeroError := by
  refine (S.zeroError_iff _).mpr fun i j e => ?_
  have he : (fun t => S.play (S.pad C h) i j e (t.castLE h)) =
      S.play C i j (fun t => e (t.castLE h)) := by
    funext t
    simp only [play, pad, Fin.val_castLE, dite_eq_left t.isLt]
    rfl
  exact (congrArg C.dec he).trans ((S.zeroError_iff C).mp hz i j _)

end Draw

#print axioms Draw.mass
#print axioms Draw.zeroError_iff
#print axioms Draw.error_eq
#print axioms Draw.zero_pad

/-! ## The agreement channel -/

set_option synthInstance.maxSize 4096

variable {T : SubgroupTestData} {t n M N : ℕ}

def pack {A : Type} {a : ℕ} (e : A ≃ Fin a) (t : ℕ) : (Fin t → A) ≃ Fin (a ^ t) :=
  ((Equiv.refl _).arrowCongr e).trans finFunctionFinEquiv

def noiseIndex (T : SubgroupTestData) : Noise T ≃ Fin (noiseSize T) :=
  pairFin (pairFin (xEquiv T) finTwoEquiv.symm) (qEquiv T)

abbrev Bundle (T : SubgroupTestData) (t : ℕ) := Fin t → Noise T
abbrev Proposal (T : SubgroupTestData) (t : ℕ) := Fin (xSize T ^ t)
abbrev Control (T : SubgroupTestData) (t : ℕ) := Fin (aSize T ^ t)
abbrev Letter (T : SubgroupTestData) (t : ℕ) := Fin (aSize T ^ t * xSize T ^ t)
abbrev Feedback (T : SubgroupTestData) (t : ℕ) := Fin (xSize T ^ t * noiseSize T ^ t)

theorem noise_pos (T : SubgroupTestData) : 0 < noiseSize T :=
  (card_noise T) ▸ Fintype.card_pos (α := Noise T)

def signal (e : Bundle T t) : Feedback T t :=
  finProdFinEquiv (pack (xEquiv T) t (fun k => (e k).1.1), pack (noiseIndex T) t e)

def seed (r : Feedback T t) : Bundle T t :=
  (pack (noiseIndex T) t).symm (finProdFinEquiv.symm r).2

theorem seed_signal (e : Bundle T t) : seed (signal e) = e := by
  simp only [seed, signal, Equiv.symm_apply_apply]

def offer (s : Letter T t) : Proposal T t := (finProdFinEquiv.symm s).2

def proposal (s : Letter T t) (v : Proposal T t) : Proposal T t :=
  if offer s = v then v else ⟨0, pow_pos (Nat.two_pow_pos _) _⟩

def control (s : Letter T t) : Fin t → In T :=
  (pack (inEquiv T) t).symm (finProdFinEquiv.symm s).1

def inject (a : In T) (d m : X T) : In T :=
  (a.1, a.2.1, a.2.2.1, d, m, a.2.2.2.2.2)

def reply (s : Letter T t) (v : Proposal T t) (e : Bundle T t) : Fin (cSize T ^ t) :=
  pack (out2Equiv T) t fun k =>
    (respond T (inject (control s k) ((pack (xEquiv T) t).symm (proposal s v) k)
      (control s k).2.2.2.2.1) (e k)).2

abbrev draw (T : SubgroupTestData) (t : ℕ) : Draw (Bundle T t) where
  a := aSize T ^ t * xSize T ^ t
  b := xSize T ^ t
  c := xSize T ^ t * noiseSize T ^ t
  d := cSize T ^ t
  radix := noiseSize T ^ t - 1
  ha := Nat.mul_pos (pow_pos (spec T).a_pos _) (pow_pos (Nat.two_pow_pos _) _)
  hb := pow_pos (Nat.two_pow_pos _) _
  hc := Nat.mul_pos (pow_pos (Nat.two_pow_pos _) _) (pow_pos (noise_pos T) _)
  hd := pow_pos (spec T).c_pos _
  signal := signal
  seed := seed
  recover := seed_signal
  out := reply

abbrev mac (T : SubgroupTestData) (t : ℕ) := (draw T t).channel

def fromLeft (r : Fin ((draw T t).radix + 1)) : Bundle T t :=
  (pack (noiseIndex T) t).symm (finCongr (Nat.sub_add_cancel (pow_pos (noise_pos T) t)) r)

def fromRight (r : Feedback T t) : Fin t → X T :=
  (pack (xEquiv T) t).symm ⟨r.val % (xSize T ^ t), Nat.mod_lt _ (draw T t).hb⟩

theorem left_eq (e : Bundle T t) :
    ((draw T t).left e).val = (pack (noiseIndex T) t e).val := by
  change (signal e).val % (noiseSize T ^ t - 1 + 1) = _
  rw [Nat.sub_add_cancel (pow_pos (noise_pos T) t)]
  exact congrArg (fun p : Proposal T t × Fin (noiseSize T ^ t) => p.2.val)
    (finProdFinEquiv.symm_apply_apply (_, pack (noiseIndex T) t e))

theorem right_eq (e : Bundle T t) :
    ((draw T t).right e).val = (pack (xEquiv T) t (fun k => (e k).1.1)).val := by
  have h (V : GFMAC2) (r : Fin V.1.c) : (obs₂ V r).val = r.val / (V.2 + 1) := by
    rcases V with ⟨_,_|k⟩
    · exact (Nat.div_one _).symm
    · rfl
  rw [Draw.right, h]
  change (signal e).val / (noiseSize T ^ t - 1 + 1) = _
  rw [Nat.sub_add_cancel (pow_pos (noise_pos T) t)]
  exact congrArg (fun p : Proposal T t × Fin (noiseSize T ^ t) => p.1.val)
    (finProdFinEquiv.symm_apply_apply (_, pack (noiseIndex T) t e))

theorem fromLeft_left (e : Bundle T t) : fromLeft (T := T) (t := t) ((draw T t).left e) = e :=
  (pack (noiseIndex T) t).symm_apply_eq.mpr (Fin.ext (left_eq e))

theorem fromRight_right (e : Bundle T t) :
    fromRight (T := T) (t := t) ((draw T t).right e) = fun k => (e k).1.1 := by
  apply (pack (xEquiv T) t).symm_apply_eq.mpr
  apply Fin.ext
  change ((draw T t).right e).val % (xSize T ^ t) = _
  rw [right_eq, Nat.mod_eq_of_lt (Fin.isLt _)]

#print axioms seed_signal
#print axioms noise_pos
#print axioms left_eq
#print axioms right_eq
#print axioms fromLeft_left
#print axioms fromRight_right

/-! ## The clocked YES strategy -/

section Completeness

variable {d : ℕ} (D : Schedule T n d)

def extend {A : Type} [Nonempty A] (i : Fin n) (p : Fin i.val → A) (j : Fin n) : A :=
  if h : j < i then p ⟨j,h⟩ else Classical.arbitrary A

def send (a : Fin t → In T) : Letter T t :=
  finProdFinEquiv (pack (inEquiv T) t a, pack (xEquiv T) t (fun k => (a k).2.2.2.1))

theorem reply_send (a : Fin t → In T) (e : Bundle T t) :
    reply (send a) (pack (xEquiv T) t fun k => (a k).2.2.2.1) e =
      pack (out2Equiv T) t (fun k => (respond T (a k) (e k)).2) := by
  simp only [reply, proposal, offer, control, send, Equiv.symm_apply_apply, ↓reduceIte]
  rfl

def routed (m : Fin t → Fin d → U T) (e : Fin n → Bundle T t) (i : Fin n) (k : Fin t) :=
  D.symbol (fun _ _ => false) (m k) (fun j => (e j k).1.1) (fun j => (e j k).2) i

def strategy (t : ℕ) : Code (mac T t) n ((uSize T ^ d)^t) 1 where
  enc₁ a i r := send (routed D ((pack (Schedule.msg2 T d) t).symm a)
    (extend i (fun j => fromLeft (T := T) (t := t) (r j))) i)
  enc₂ _ i r := pack (xEquiv T) t fun k =>
    D.copyX (fun j => extend i (fun l => fromRight (T := T) (t := t) (r l)) j k) i
  dec y := (pack (Schedule.msg2 T d) t fun k =>
    D.decode2 (fun i => (pack (out2Equiv T) t).symm (y i) k), 0)

/-- Both proposals are the same delayed copy. Only the first encoder
uses the extra feedback carrying the query and selector. -/
theorem strategy_play (m : Fin t → Fin d → U T) (e : Fin n → Bundle T t) (i : Fin n) :
    (draw T t).play (strategy D t) (pack (Schedule.msg2 T d) t m) 0 e i =
      pack (out2Equiv T) t (fun k => (respond T (routed D m e i k) (e i k)).2) := by
  let p := FeedbackBCCode.past e i
  have hl : routed D m (extend i p) i = routed D m e i := by
    funext k
    apply D.symbol_congr <;> intro j hj <;> simp only [extend, dite_eq_left hj, p,
      FeedbackBCCode.past] <;> rfl
  have hr : (fun k => D.copyX (fun j => extend i (fun l k => (p l k).1.1) j k) i) =
      fun k => (routed D m e i k).2.2.2.1 := by
    funext k a
    change D.copyX _ i a = D.copyX (fun j => (e j k).1.1) i a
    unfold Schedule.copyX
    dsimp only
    split
    · rename_i hj
      simp only [extend, dite_eq_left hj, p, FeedbackBCCode.past]
      rfl
    · rfl
  simp only [Draw.play, strategy, Equiv.symm_apply_apply, fromLeft_left, fromRight_right]
  change reply (send (routed D m (extend i p) i))
    (pack (xEquiv T) t (fun k =>
      D.copyX (fun j => extend i (fun l k => (p l k).1.1) j k) i)) (e i) = _
  rw [hl, hr, reply_send]

theorem strategy_zero (t : ℕ) : (strategy D t).ZeroError := by
  refine ((draw T t).zeroError_iff _).mpr fun a j e => ?_
  obtain ⟨m,rfl⟩ := (pack (Schedule.msg2 T d) t).surjective a
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  refine Prod.ext (congrArg (pack (Schedule.msg2 T d) t) (funext fun k => ?_)) rfl
  let o (i : Fin n) := respond T (routed D m e i k) (e i k)
  have ok := D.correct (fun _ _ => false) (m k) (fun i => (o i).1) (fun i => (o i).2)
    (fun _ => rfl)
  simp only [strategy_play, Equiv.symm_apply_apply]
  exact ok.2

private lemma fit {s : ℕ} (hs : 0 < s) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ l ≥ L, ∃ k : ℕ,
      (k+1) * ((k+1) * s) ≤ l ∧
      (B : ℝ) - δ ≤ ((k * (k * s) : ℕ) : ℝ) * B / l := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4 * (B : ℝ) / δ)
  let f := fun k : ℕ => (k+1) * ((k+1) * s)
  have hf (k) : k+1 ≤ f k := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hs)
  refine ⟨f K, (Nat.succ_pos _).trans_le (hf K), fun l hl => ?_⟩
  have hex : ∃ m : ℕ, l < f (K+m+1) := ⟨l, lt_of_lt_of_le (by omega) (hf _)⟩
  let k := K + Nat.find hex
  have hlo : f k ≤ l := by
    unfold k
    cases h : Nat.find hex with
    | zero => exact hl
    | succ m => exact le_of_not_gt (Nat.find_min hex (show m < Nat.find hex by omega))
  have hhi : l < f (k+1) := Nat.find_spec hex
  have hp := (Nat.succ_pos k).trans_le ((hf k).trans hlo)
  have h1 : 4 * (B : ℝ) ≤ (k + 1 : ℕ) * δ :=
    ((div_lt_iff₀ hδ).mp hK).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold k; omega)) hδ.le)
  have h2 : l ≤ k * (k*s) + 4 * ((k+1)*s) := by
    refine hhi.le.trans (le_of_eq ?_)
    unfold f
    ring
  have h3 : (l : ℝ) ≤ ↑(k * (k*s)) + 4 * ↑((k+1)*s) := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg ((k+1)*s) : (0 : ℝ) ≤ _)
  have h5 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo : (f k : ℝ) ≤ l) hδ.le
  rw [show (f k : ℝ) = ((k+1 : ℕ) : ℝ) * ↑((k+1)*s) from Nat.cast_mul ..] at h5
  refine ⟨k,hlo,(le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr ?_⟩
  linarith only [h4,h5,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg B : (0 : ℝ) ≤ _)]

def bench (T : SubgroupTestData) (t : ℕ) : ℕ := t * (u T * h T)

theorem yes (hy : ∃ σ, K2.FA.Perfect T σ) (t : ℕ) (z : Bool) :
    (bench T t : ℝ) ≤ sumCapacity (mac T t) z := by
  obtain ⟨σ,hσ⟩ := hy
  suffices hR : ((bench T t : ℝ),0) ∈ Region (mac T t) z from
    (sum_max _ _).2 ⟨_,hR,add_zero _⟩
  refine ⟨Nat.cast_nonneg _,le_rfl,fun δ hδ => ?_⟩
  obtain ⟨L,hL,hl⟩ := fit σ.N_pos (bench T t) hδ
  have hcode (l : ℕ) (hl' : L ≤ l) (e : ℝ) (he : 0 ≤ e) :
      Block (mac T t) (bench T t,0) δ e l := by
    obtain ⟨k,hn,hr⟩ := hl l hl'
    obtain ⟨D⟩ := schedule_exists hσ k
    let C := (draw T t).pad (strategy D t) hn
    have hz : C.ZeroError := (draw T t).zero_pad _ (strategy_zero D t) hn
    refine ⟨_,1,C,pow_pos (pow_pos (Nat.two_pow_pos _) _) _,one_pos,hr.trans_eq ?_,
      by simpa using hδ.le,(C.zeroError_iff_le_zero.mp hz).trans he⟩
    simp only [bench, uSize, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul]
    ring
  cases z
  · exact ⟨L,fun l hl' _ => hcode l hl' δ hδ.le⟩
  · exact ⟨L,hL,hcode L le_rfl 0 le_rfl⟩

end Completeness

#print axioms reply_send
#print axioms strategy_play
#print axioms strategy_zero
#print axioms fit
#print axioms yes

/-! ## Cost of disclosing the agreed table -/

open Relay.Budget (H condH H_le_of_factors H_le_log_card condH_le_H)

section Bits

variable {Ω A I J E D B Y : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
private theorem factor (d : Ω → D) (f : Ω → B) (y : Ω → Y)
    (h : ∀ p q, f p = f q → y p = y q → d p = d q) : condH d y ≤ condH f y := by
  unfold condH
  exact sub_le_sub (H_le_of_factors _ _ fun p q e =>
    Prod.ext (h p q (Prod.mk.inj e).1 (Prod.mk.inj e).2) (Prod.mk.inj e).2) le_rfl

/-- The second message is uniform and independent of all remaining data.
Given the common observation, either private view plus the agreement
flags specifies the same effective table. -/
theorem agreement_bits [Fintype A] [Fintype I] [Fintype J] [Fintype E] [Fintype D]
    [Nonempty A] [Nonempty I] [Nonempty J] [Nonempty E]
    (r : Ω ≃ A × (I × J) × E) (c : Ω → B) (d : Ω → D) (f : Ω → Fin n → Bool)
    (hc : ∀ p q, (r p).2.2 = (r q).2.2 → c p = c q)
    (hl : ∀ p q, f p = f q → (r p).2.1.1 = (r q).2.1.1 → (r p).2.2 = (r q).2.2 → d p = d q)
    (hr : ∀ p q, f p = f q → (r p).2.1.2 = (r q).2.1.2 → c p = c q → d p = d q) :
    condH d c ≤ 2 * n := by
  let x := fun p => (r p).2.1.2
  let b := fun p => ((r p).1,(r p).2.1.1,(r p).2.2)
  have hx : bits J ≤ condH x b := by
    have hi : Function.Injective fun p => (x p,b p) := by
      intro p q h
      simp only [x,b,Prod.mk.injEq] at h
      exact r.injective (Prod.ext h.2.1 (Prod.ext (Prod.ext h.2.2.1 h.1) h.2.2.2))
    have hb : H b ≤ bits (A × I × E) := H_le_log_card _
    rw [condH,H_injective _ hi,bits_congr r]
    simp only [bits_prod] at hb ⊢
    linarith only [hb]
  have hf : H f ≤ n := by
    refine (H_le_log_card _).trans_eq ?_
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_pow, mul_div_cancel_right₀ _ Relay.Budget.logTwo_pos.ne']
  have h₁ : condH d b ≤ n :=
    (factor _ f _ fun p q h e => hl p q h (Prod.mk.inj (Prod.mk.inj e).2).1
      (Prod.mk.inj (Prod.mk.inj e).2).2).trans ((condH_le_H _ _).trans hf)
  have h₂ : condH d (fun p => (x p,c p)) ≤ n :=
    (factor _ f _ fun p q h e => hr p q h (Prod.mk.inj e).1 (Prod.mk.inj e).2).trans
      ((condH_le_H _ _).trans hf)
  have h₃ : condH x (fun p => (d p,b p)) ≤ condH x (fun p => (d p,c p)) :=
    condH_refine _ _ _ fun p q e => Prod.ext (Prod.mk.inj e).1
      (hc p q (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2)
  have h₄ : condH x c ≤ bits J := (condH_le_H _ _).trans (H_le_log_card _)
  have h₅ := hx.trans (condH_disclose x d b)
  linarith only [h₁,h₂,h₃,h₄,h₅,condH_swap d x c]

end Bits

#print axioms factor
#print axioms agreement_bits

/-! ## Strictly causal broadcast simulation -/

abbrev size (T : SubgroupTestData) (n t : ℕ) := xSize T ^ (n * t)

def grouped {E : Type} (n t : ℕ) : (Fin (n*t) → E) ≃ (Fin n → Fin t → E) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl E)).trans (Equiv.curry _ _ _)

abbrev Trial (T : SubgroupTestData) (n t M N : ℕ) :=
  Adaptive.Sample T (n*t) (size T n t) (M*N)

def sample (T : SubgroupTestData) (n t M N : ℕ) :
    Trial T n t M N ≃ Fin (size T n t) × (Fin M × Fin N) × (Fin n → Bundle T t) :=
  (Adaptive.draws ..).trans
    ((Equiv.refl _).prodCongr (finProdFinEquiv.symm.prodCongr (grouped n t)))

variable (C : Code (mac T t) n M N)

def actions (b : Fin (M*N)) (i : Fin n) (e : Fin i.val → Bundle T t) :
    Letter T t × Proposal T t :=
  (C.enc₁ (finProdFinEquiv.symm b).1 i ((draw T t).left ∘ e),
   C.enc₂ (finProdFinEquiv.symm b).2 i ((draw T t).right ∘ e))

def input (a : Fin (size T n t)) (b : Fin (M*N)) (s : Fin (n*t))
    (e : Fin (finProdFinEquiv.symm s).1.val → Bundle T t) : In T :=
  let ik := finProdFinEquiv.symm s
  let v := actions C b ik.1 e
  inject (control v.1 ik.2) ((pack (xEquiv T) t).symm (proposal v.1 v.2) ik.2)
    ((pack (xEquiv T) (n*t)).symm a s)

def earlier (s : Fin (n*t)) (j : Fin (finProdFinEquiv.symm s).1.val)
    (k : Fin t) : Fin s.val :=
  let i := j.castLT (j.isLt.trans (finProdFinEquiv.symm s).1.isLt)
  ⟨(finProdFinEquiv (i,k)).val, FeedbackBCCode.earlier_group s i j.isLt k⟩

/-- Receiver one is used only through its mutual information. For receiver
two the actual decoder is the MAC decoder with its pair of indices packed. -/
def broadcast : FeedbackBCCode (channelOfFA T) (n*t) (size T n t) (M*N) where
  enc s a b y z := inEquiv T (input C a b s fun j k =>
    (spec T).seed (y (earlier s j k), z (earlier s j k)))
  dec1 _ := ⟨0,pow_pos (Nat.two_pow_pos _) _⟩
  dec2 y := finProdFinEquiv (C.dec fun i => finFunctionFinEquiv (grouped n t y i))

def moves (p : Trial T n t M N) (i : Fin n) :=
  actions C p.2.1 i (FeedbackBCCode.past ((sample T n t M N p).2.2) i)

def agreed (p : Trial T n t M N) (i : Fin n) :=
  proposal (moves C p i).1 (moves C p i).2

def flag (p : Trial T n t M N) (i : Fin n) :=
  decide (offer (moves C p i).1 = (moves C p i).2)

def shared (p : Trial T n t M N) := (draw T t).right ∘ (sample T n t M N p).2.2

theorem replay (p : Trial T n t M N) (i : Fin n) (k : Fin t) :
    Adaptive.letter (broadcast C) p (finProdFinEquiv (i,k)) =
      inject (control (moves C p i).1 k) ((pack (xEquiv T) t).symm (agreed C p i) k)
        ((pack (xEquiv T) (n*t)).symm p.1.1.1 (finProdFinEquiv (i,k))) := by
  let a := p.1.1.1
  let b := p.2.1
  let e := Adaptive.noise p
  let s := finProdFinEquiv (i,k)
  have hp : (fun j l => (spec T).seed
      (FeedbackBCCode.past ((spec T).first (broadcast C) a b e) s (earlier s j l),
       FeedbackBCCode.past ((spec T).second (broadcast C) a b e) s (earlier s j l))) =
      FeedbackBCCode.past (grouped n t e) (finProdFinEquiv.symm s).1 := by
    funext j l
    exact (spec T).seed_run (broadcast C) a b e ((earlier s j l).castLT
      ((earlier s j l).isLt.trans s.isLt))
  change (inEquiv T).symm (inEquiv T (input C a b s _)) = _
  rw [Equiv.symm_apply_apply,hp]
  have he (j : Fin n) (hj : j = i) :
      actions C b j (FeedbackBCCode.past (grouped n t e) j) = moves C p i := by
    subst j
    rfl
  simp only [input,s,Equiv.symm_apply_apply]
  rw [he _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,k)))]
  rfl

theorem first_view (p : Trial T n t M N) (i : Fin n) (k : Fin t) :
    (out1Equiv T).symm (Adaptive.firstWord (broadcast C) p (finProdFinEquiv (i,k))) =
      let e := (sample T n t M N p).2.2 i k
      (e.1,mask e.1.2 ((pack (xEquiv T) (n*t)).symm p.1.1.1 (finProdFinEquiv (i,k)))
        ((pack (xEquiv T) t).symm (agreed C p i) k)) := by
  rw [Adaptive.firstWord,Adaptive.first_eq,Equiv.symm_apply_apply,Adaptive.masked,
    Adaptive.table,replay]
  rfl

theorem second_view (p : Trial T n t M N) :
    (broadcast C).dec2 (Adaptive.secondWord (broadcast C) p) =
      let r := sample T n t M N p
      finProdFinEquiv (C.dec ((draw T t).play C r.2.1.1 r.2.1.2 r.2.2)) := by
  apply congrArg finProdFinEquiv
  apply congrArg C.dec
  funext i
  change finFunctionFinEquiv (fun k => Adaptive.secondWord (broadcast C) p
    (finProdFinEquiv (i,k))) = finFunctionFinEquiv _
  apply congrArg finFunctionFinEquiv
  funext k
  rw [Adaptive.secondWord,Adaptive.second_eq,Adaptive.D,Adaptive.V,
    Adaptive.labelAt,Adaptive.table,Adaptive.claim,Adaptive.registry,replay]
  rfl

#print axioms replay
#print axioms first_view
#print axioms second_view

local instance size_ne (T : SubgroupTestData) (n t : ℕ) : NeZero (size T n t) :=
  ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩

theorem second_error :
    (𝔼 p : Trial T n t M N, if (broadcast C).dec2 (Adaptive.secondWord (broadcast C) p) =
      p.2.1 then (0 : ℝ) else 1) = C.avgJointError := by
  let f (w : (Fin M × Fin N) × (Fin n → Bundle T t)) :=
    if C.dec ((draw T t).play C w.1.1 w.1.2 w.2) = w.1 then (0 : ℝ) else 1
  rw [(draw T t).error_eq C]
  refine (Fintype.expect_equiv (sample T n t M N) _ (fun r => f r.2) ?_).trans ?_
  · intro p
    rw [second_view]
    simp only [← Equiv.eq_symm_apply]
    rfl
  · rw [← univ_product_univ,expect_product]
    exact Fintype.expect_const (ι := Fin (size T n t)) (𝔼 w, f w)

theorem table_budget [NeZero M] [NeZero N] : condH (agreed C) shared ≤ 2 * n := by
  let r := sample T n t M N
  refine agreement_bits r shared (agreed C) (flag C) ?_ ?_ ?_
  · intro p q he
    exact congrArg (fun e => (draw T t).right ∘ e) he
  · intro p q hf hm he
    have hl (p : Trial T n t M N) (i : Fin n) : agreed C p i =
        if flag C p i then offer (moves C p i).1 else ⟨0,(draw T t).hb⟩ := by
      simp only [agreed,proposal,flag,decide_eq_true_eq]
      split <;> simp_all only
    funext i
    have hm' : (moves C p i).1 = (moves C q i).1 := by
      change C.enc₁ (r p).2.1.1 i ((draw T t).left ∘ FeedbackBCCode.past (r p).2.2 i) =
        C.enc₁ (r q).2.1.1 i ((draw T t).left ∘ FeedbackBCCode.past (r q).2.2 i)
      rw [hm,he]
    rw [hl,hl,hf,hm']
  · intro p q hf hm he
    have hr (p : Trial T n t M N) (i : Fin n) : agreed C p i =
        if flag C p i then (moves C p i).2 else ⟨0,(draw T t).hb⟩ := by
      simp only [agreed,proposal,flag,decide_eq_true_eq]
    funext i
    have hm' : (moves C p i).2 = (moves C q i).2 := by
      change C.enc₂ (r p).2.1.2 i (FeedbackBCCode.past (shared p) i) =
        C.enc₂ (r q).2.1.2 i (FeedbackBCCode.past (shared q) i)
      rw [hm,he]
    rw [hr,hr,hf,hm']

theorem first_budget [NeZero M] [NeZero N] :
    condH (fun p => p.1.1.1) (Adaptive.firstWord (broadcast C)) ≤ 2 * n := by
  refine (factor _ (agreed C) _ ?_).trans ((condH_refine _ _ shared ?_).trans (table_budget C))
  · intro p q hd hy
    apply (pack (xEquiv T) (n*t)).symm.injective
    funext s
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective s
    have h := congrArg (out1Equiv T).symm (congrFun hy (finProdFinEquiv (i,k)))
    rw [first_view,first_view,hd] at h
    have hh := congrArg (fun y : Out1 T =>
      mask y.1.2 y.2 ((pack (xEquiv T) t).symm (agreed C q i) k)) h
    simpa only [unmask] using hh
  · intro p q hy
    funext i
    apply Fin.ext
    change ((draw T t).right _).val = ((draw T t).right _).val
    rw [right_eq,right_eq]
    apply congrArg (fun x => (pack (xEquiv T) t x).val)
    funext k
    have h := congrArg (out1Equiv T).symm (congrFun hy (finProdFinEquiv (i,k)))
    rw [first_view,first_view] at h
    exact congrArg (fun y : Out1 T => y.1.1) h

theorem finite [NeZero M] [NeZero N] (hw : 0 < T.totalWeight)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) (hn : 0 < n) (ht : 0 < t) :
    (1 - C.avgJointError) * Real.logb 2 ((M : ℝ) * N) ≤
      (n : ℝ) * ((bench T t : ℝ) - t * (1 / epsDen T) + 2) + 1 := by
  have hu := Adaptive.receiver_converse (broadcast C) hw (Nat.mul_pos hn ht) hno
  have h₂ := Fano (fun p => p.2.1) (Adaptive.secondWord (broadcast C)) (broadcast C).dec2
    (second_error C).le
  have h₁ := first_budget C
  have hx : Real.logb 2 (size T n t : ℝ) = ((n*t : ℕ) : ℝ) * ↑(u T * F T) := by
    simp only [size,xSize,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one]
  rw [Adaptive.receiverInformation,Real.logb_mul
    (Nat.cast_ne_zero.mpr (broadcast C).M1_pos.ne')
    (Nat.cast_ne_zero.mpr (broadcast C).M2_pos.ne'),hx] at hu
  simp only [benchB,bench,Nat.cast_mul,Nat.cast_add] at hu h₂ ⊢
  linarith only [hu,h₁,h₂]

theorem no (hw : 0 < T.totalWeight) (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (ht : 0 < t) (z : Bool) :
    sumCapacity (mac T t) z ≤ (bench T t : ℝ) - t * (1 / epsDen T) + 3 := by
  obtain ⟨R,hR,hr⟩ := (sum_max (mac T t) z).1
  rw [← hr]
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hpos : 0 < R.1 + R.2 + 2 :=
    add_pos_of_nonneg_of_pos (add_nonneg hR.1 hR.2.1) (by norm_num)
  let δ := min 1 (ε / (R.1 + R.2 + 2))
  have hd : 0 < δ := lt_min one_pos (div_pos he hpos)
  have hδ : δ * (R.1 + R.2 + 2) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right ..)
  have hex : ∃ n, 0 < n ∧ Block (mac T t) R δ δ n := by
    have h := hR.2.2 δ hd
    split at h
    · obtain ⟨n,hn,M,N,D,hm,hN,r₁,r₂,herr⟩ := h
      exact ⟨n,hn,M,N,D,hm,hN,r₁,r₂,herr.trans hd.le⟩
    · obtain ⟨k,hk⟩ := h
      exact ⟨k+1,Nat.succ_pos _,hk _ (Nat.le_succ _) (Nat.succ_pos _)⟩
  obtain ⟨n,hn,M,N,D,hm,hN,r₁,r₂,herr⟩ := hex
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero N := ⟨hN.ne'⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl := add_le_add r₁ r₂
  rw [← add_div, ← Real.logb_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hN.ne'),
    le_div_iff₀ hn'] at hl
  have hlog : 0 ≤ Real.logb 2 ((M : ℝ)*N) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.mul_pos hm hN)
  have hu := (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (show δ ≤ 1 from min_le_left ..))).trans
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left herr 1) hlog).trans (finite D hw hno hn ht))
  apply le_of_mul_le_mul_right _ hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hu,hn1,mul_le_mul_of_nonneg_right hδ hn'.le,
    mul_nonneg (sq_nonneg δ) hn'.le]

#print axioms second_error
#print axioms table_budget
#print axioms first_budget
#print axioms finite
#print axioms no

/-! ## Printing the joint law, including both feedback coordinates -/

namespace Table

open Primrec
open IC (digitNat vecPack primrec_digitNat primrec_vecPack)
open IC.Probe (primrec_nat_pow)
open FeedbackBC.Printer (left right primrec_xSize primrec_uSize primrec_aSize
  primrec_cSize primrec_noiseSize primrec_qSize rawBody rawBody_eq primrec_rawBody)

variable {A : Type} [Primcodable A]

theorem digit {B : Type} {d : ℕ} (g : B ≃ Fin d) (w : Fin t → B) (i : Fin t) :
    digitNat d (pack g t w).val i.val = (g (w i)).val :=
  congrArg (fun v : Fin t → Fin d => (v i).val)
    (finFunctionFinEquiv.symm_apply_apply (fun j => g (w j)))

theorem digits {B : Type} {d : ℕ} (hd : 0 < d) (g : B ≃ Fin d) (w : Fin t → B)
    (f : ℕ → ℕ) (hf : ∀ i : Fin t, f i.val = (g (w i)).val) :
    vecPack d t f = (pack g t w).val := by
  refine Eq.trans ?_ (IC.vecToNat_natToVec hd (pack g t w).isLt)
  refine IC.vecPack_congr fun i hi => ?_
  rw [dite_eq_left hi]
  exact (hf ⟨i,hi⟩).trans (digit g w ⟨i,hi⟩).symm

/-- Replace just the negative-read field of a broadcast input. -/
def splice (T : SubgroupTestData) (a d : ℕ) : ℕ :=
  let d₄ := xSize T * uSize T
  let d₃ := xSize T * d₄
  let d₂ := 4 ^ u T * d₃
  let d₁ := IC.Registry.cardR (clockTest T) (b T) * d₂
  a % d₁ % d₂ % d₃ % d₄ + d₄ * d + d₃ * (a % d₁ % d₂ / d₃) +
    d₂ * (a % d₁ / d₂) + d₁ * (a / d₁)

theorem splice_eq (a : In T) (d : X T) :
    splice T (inEquiv T a).val (xEquiv T d).val =
      (inEquiv T (inject a d a.2.2.2.2.1)).val := by
  rcases a with ⟨z,r,R,x,m,v⟩
  simp only [splice,inEquiv,left,right]
  rfl

theorem pr_splice {g : A → SubgroupTestData} {a d : A → ℕ}
    (hg : Primrec g) (ha : Primrec a) (hd : Primrec d) :
    Primrec fun x => splice (g x) (a x) (d x) := by
  have hx := primrec_xSize.comp hg
  have d₄ := nat_mul.comp hx (primrec_uSize.comp hg)
  have d₃ := nat_mul.comp hx d₄
  have d₂ := nat_mul.comp (primrec_nat_pow.comp (const 4) (primrec_u.comp hg)) d₃
  have d₁ := nat_mul.comp (IC.Registry.primrec_cardR.comp
    (primrec_clockTest.comp hg) (primrec_b.comp hg)) d₂
  have a₁ := nat_mod.comp ha d₁
  have a₂ := nat_mod.comp a₁ d₂
  have a₃ := nat_mod.comp a₂ d₃
  have r := nat_add.comp (nat_mod.comp a₃ d₄) (nat_mul.comp d₄ hd)
  have s := nat_add.comp r (nat_mul.comp d₃ (nat_div.comp a₂ d₃))
  exact nat_add.comp (nat_add.comp s (nat_mul.comp d₂ (nat_div.comp a₁ d₂)))
    (nat_mul.comp d₁ (nat_div.comp ha d₁))

def coord (T : SubgroupTestData) (a d e : ℕ) : ℕ × ℕ :=
  let p := e / qSize T
  let q := e % qSize T
  let z := rawBody T (splice T a d) (p / 2) (p % 2) (q / 4 ^ u T) (q % 4 ^ u T)
  (p / 2,z.2 + uSize T * uSize T * q)

theorem coord_eq (a : In T) (d : X T) (e : Noise T) :
    coord T (inEquiv T a).val (xEquiv T d).val (noiseIndex T e).val =
      ((xEquiv T e.1.1).val,
        (out2Equiv T (respond T (inject a d a.2.2.2.2.1) e).2).val) := by
  rcases e with ⟨⟨x,k⟩,fresh,S⟩
  have hp : (noiseIndex T ((x,k),fresh,S)).val / qSize T =
      (pairFin (xEquiv T) finTwoEquiv.symm (x,k)).val :=
    left _ (qEquiv T) (x,k) (fresh,S)
  have hq : (noiseIndex T ((x,k),fresh,S)).val % qSize T = (qEquiv T (fresh,S)).val :=
    right (pairFin (xEquiv T) finTwoEquiv.symm) (qEquiv T) (x,k) (fresh,S)
  simp only [coord,hp,hq,qEquiv,left,right,Equiv.refl_apply,splice_eq,rawBody_eq]
  rfl

theorem pr_coord {g : A → SubgroupTestData} {a d e : A → ℕ}
    (hg : Primrec g) (ha : Primrec a) (hd : Primrec d) (he : Primrec e) :
    Primrec fun x => coord (g x) (a x) (d x) (e x) := by
  have hp := nat_div.comp he (primrec_qSize.comp hg)
  have hq := nat_mod.comp he (primrec_qSize.comp hg)
  have h4 := primrec_nat_pow.comp (const 4) (primrec_u.comp hg)
  have hx := nat_div.comp hp (const 2)
  have hz := primrec_rawBody hg (pr_splice hg ha hd) hx (nat_mod.comp hp (const 2))
    (nat_div.comp hq h4) (nat_mod.comp hq h4)
  have hu := primrec_uSize.comp hg
  exact hx.pair (nat_add.comp (snd.comp hz) (nat_mul.comp (nat_mul.comp hu hu) hq))

def output (T : SubgroupTestData) (t s v e : ℕ) : ℕ × ℕ :=
  let a := s / xSize T ^ t
  let d := if s % xSize T ^ t = v then v else 0
  let f := fun k => coord T (digitNat (aSize T) a k) (digitNat (xSize T) d k)
    (digitNat (noiseSize T) e k)
  (vecPack (xSize T) t fun k => (f k).1, vecPack (cSize T) t fun k => (f k).2)

theorem output_eq (s : Letter T t) (v : Proposal T t) (e : Bundle T t) :
    output T t s.val v.val (pack (noiseIndex T) t e).val =
      ((pack (xEquiv T) t (fun k => (e k).1.1)).val,(reply s v e).val) := by
  let a := control s
  let d := (pack (xEquiv T) t).symm (proposal s v)
  have ha : s.val / xSize T ^ t = (pack (inEquiv T) t a).val := by
    simp only [a,control,Equiv.apply_symm_apply]
    rfl
  have hd : (if s.val % xSize T ^ t = v.val then v.val else 0) =
      (pack (xEquiv T) t d).val := by
    change (if (offer s).val = v.val then v.val else 0) = _
    simp only [Fin.val_inj,d,Equiv.apply_symm_apply,proposal,apply_ite Fin.val]
  have hx : 0 < xSize T := Nat.two_pow_pos _
  have hc : 0 < cSize T := (spec T).c_pos
  simp only [output,ha,hd,reply]
  refine Prod.ext (digits hx (xEquiv T) _ _ ?_) (digits hc (out2Equiv T) _ _ ?_)
  · intro i
    simp only [digit,coord_eq]
  · intro i
    simp only [digit,coord_eq]
    rfl

theorem pr_output {g : A → SubgroupTestData} {t s v e : A → ℕ}
    (hg : Primrec g) (ht : Primrec t) (hs : Primrec s) (hv : Primrec v) (he : Primrec e) :
    Primrec fun x => output (g x) (t x) (s x) (v x) (e x) := by
  have hx := primrec_nat_pow.comp (primrec_xSize.comp hg) ht
  have ha := nat_div.comp hs hx
  have hd := Primrec.ite (Primrec.eq.comp (nat_mod.comp hs hx) hv) hv (const 0)
  have hT : Primrec fun p : A × ℕ => g p.1 := hg.comp fst
  have hf := pr_coord hT (primrec_digitNat (primrec_aSize.comp hT) (ha.comp fst) snd)
    (primrec_digitNat (primrec_xSize.comp hT) (hd.comp fst) snd)
    (primrec_digitNat (primrec_noiseSize.comp hT) (he.comp fst) snd)
  exact (primrec_vecPack (primrec_xSize.comp hg) ht (fst.comp hf).to₂).pair
    (primrec_vecPack (primrec_cSize.comp hg) ht (snd.comp hf).to₂)

def entry (g : SubgroupTestData × ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let h := noiseSize g.1 ^ g.2
  let r := p.2.2.1
  let y := p.2.2.2
  (if (r / h, y) = output g.1 g.2 p.1 p.2.1 (r % h) then 1 else 0, h)

theorem pr_entry : Primrec₂ entry := by
  have hg : Primrec fun p : (SubgroupTestData × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.1 := fst.comp fst
  have ht : Primrec fun p : (SubgroupTestData × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2 := snd.comp fst
  have hu := snd (α := SubgroupTestData × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have hv := snd.comp hu
  have hw := snd.comp hv
  have hh := primrec_nat_pow.comp (primrec_noiseSize.comp hg) ht
  have hr := fst.comp hw
  have ho := pr_output hg ht (fst.comp hu) (fst.comp hv) (nat_mod.comp hr hh)
  exact ((Primrec.ite (Primrec.eq.comp ((nat_div.comp hr hh).pair (snd.comp hw)) ho)
    (const 1) (const 0)).pair hh).to₂

private theorem weight {d : ℕ} (P : Prop) [Decidable P] :
    RationalRelayChannel.pairToRat (if P then 1 else 0,d) =
      if P then 1 / (d : ℚ) else 0 := by
  split <;> simp [RationalRelayChannel.pairToRat]

theorem entry_eq (s : Letter T t) (v : Proposal T t) (r : Feedback T t)
    (y : Fin (cSize T ^ t)) :
    RationalRelayChannel.pairToRat (entry (T,t) (s.val,v.val,r.val,y.val)) =
      (mac T t).1.W s v r y := by
  change _ = if (r,y) = (signal (seed (T := T) (t := t) r),reply s v (seed r)) then
    1 / (Fintype.card (Bundle T t) : ℚ) else 0
  have hc : Fintype.card (Bundle T t) = noiseSize T ^ t := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (pack (noiseIndex T) t)
  obtain ⟨⟨x,z⟩,rfl⟩ :=
    (finProdFinEquiv (m := xSize T ^ t) (n := noiseSize T ^ t)).surjective r
  obtain ⟨e,rfl⟩ := (pack (noiseIndex T) t).surjective z
  have h₁ : (finProdFinEquiv (x,pack (noiseIndex T) t e)).val / noiseSize T ^ t = x.val :=
    left (Equiv.refl _) (pack (noiseIndex T) t) x e
  have h₂ : (finProdFinEquiv (x,pack (noiseIndex T) t e)).val % noiseSize T ^ t =
      (pack (noiseIndex T) t e).val := right (Equiv.refl _) (pack (noiseIndex T) t) x e
  simp only [entry,h₁,h₂,output_eq,seed,signal,Equiv.symm_apply_apply,
    Prod.mk.injEq,Fin.val_inj,Equiv.apply_eq_iff_eq,and_true,hc,weight]

theorem computable_mac : Computable₂ mac := by
  have hg := fst (α := SubgroupTestData) (β := ℕ)
  have ht := snd (α := SubgroupTestData) (β := ℕ)
  have hx := primrec_nat_pow.comp (primrec_xSize.comp hg) ht
  have hn := primrec_nat_pow.comp (primrec_noiseSize.comp hg) ht
  have ha := primrec_nat_pow.comp (primrec_aSize.comp hg) ht
  have hd := primrec_nat_pow.comp (primrec_cSize.comp hg) ht
  have hw : Computable fun g : SubgroupTestData × ℕ => (mac g.1 g.2).1 := by
    refine (RationalRelayChannel.computable_iff_table _).mpr
      ⟨((nat_mul.comp ha hx).pair (hx.pair ((nat_mul.comp hx hn).pair hd))).to_comp,
        entry,pr_entry.to_comp,fun g s v r y => ?_⟩
    exact ⟨pow_pos (noise_pos g.1) _,entry_eq s v r y⟩
  exact hw.pair (nat_sub.comp hn (const 1)).to_comp

end Table

#print axioms Table.digit
#print axioms Table.digits
#print axioms Table.splice_eq
#print axioms Table.pr_splice
#print axioms Table.coord_eq
#print axioms Table.pr_coord
#print axioms Table.output_eq
#print axioms Table.pr_output
#print axioms Table.pr_entry
#print axioms Table.weight
#print axioms Table.entry_eq
#print axioms Table.computable_mac

end Agreement

/-! ## Effective gap for the ordinary two-sender sum -/

open Agreement

/-- The vector width absorbs the two agreement bits and the finite-block
Fano bit. Neither it nor the threshold depends on a perfect action. -/
theorem sum_halting_gap (k : ℕ) :
    ∃ f : Nat.Partrec.Code → GFMAC2 × ℕ, Computable f ∧
      ∀ c z, ((c.eval 0).Dom → ((f c).2 : ℝ) ≤ sumCapacity (f c).1 z) ∧
        (¬ (c.eval 0).Dom → sumCapacity (f c).1 z ≤ ((f c).2 : ℝ) - k) := by
  obtain ⟨test,hc,hs⟩ := K2.FA.halting_reduction
  let t := fun c => (k+3) * epsDen (test c)
  have ht : Computable t :=
    Primrec.nat_mul.to_comp.comp (.const (k+3)) (computable_epsDen.comp hc)
  refine ⟨fun c => (mac (test c) (t c),bench (test c) (t c)), ?_, fun c z => ?_⟩
  · exact (Table.computable_mac.comp hc ht).pair
      (Primrec.nat_mul.to_comp.comp ht (Primrec.nat_mul.to_comp.comp
        (primrec_u.to_comp.comp hc) (primrec_h.to_comp.comp hc)))
  obtain ⟨_,hw,hy,hn⟩ := hs c
  refine ⟨fun hh => yes (hy hh) _ _, fun hh => ?_⟩
  have hp : 0 < t c := Nat.mul_pos (by omega) (epsDen_pos _)
  have he : (t c : ℝ) * (1 / epsDen (test c) : ℝ) = k + 3 := by
    unfold t
    rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (epsDen_pos _).ne'),mul_one]
    norm_num
  refine (Agreement.no hw (hn hh) hp z).trans_eq ?_
  rw [he]
  dsimp only
  ring

def SumHard (z : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : GFMAC2 → RatRep, Computable f ∧
    ∀ V : GFMAC2, |(f V).toReal - sumCapacity V z| ≤ ε

/-- Fixed additive error is impossible for the unweighted sum of two
independent message rates, for either operational error convention. -/
theorem sum_capacity_uncomputable (z : Bool) : SumHard z := by
  rintro ε _ ⟨f,hf,herr⟩
  let a := Nat.ceil ε
  have ha : ε ≤ (a : ℝ) := Nat.le_ceil _
  obtain ⟨g,hg,hs⟩ := sum_halting_gap (2 * a + 1)
  let q := fun c => K2.RatRep.equivTriple.symm (RatRep.equivTriple (f (g c).1))
  have hq : Computable q := K2.RatRep.primrec_mk.to_comp.comp
    ((Primrec.of_equiv (e := RatRep.equivTriple)).to_comp.comp (hf.comp (Computable.fst.comp hg)))
  let dec := fun c => ((q c).add (K2.RatRep.ofNat a)).geNatSubHalf (g c).2
  have hd : Computable dec := K2.RatRep.primrec₂_geNatSubHalf.to_comp.comp
    (K2.RatRep.primrec₂_add.to_comp.comp hq (.const _)) (Computable.snd.comp hg)
  have he (c : Nat.Partrec.Code) : dec c = true ↔ (c.eval 0).Dom := by
    obtain ⟨hy,hn⟩ := hs c z
    have h : |(q c).toReal - sumCapacity (g c).1 z| ≤ ε := herr _
    obtain ⟨hl,hu⟩ := abs_le.mp h
    simp only [dec,K2.RatRep.geNatSubHalf_eq_true_iff,K2.RatRep.toReal_add,
      K2.RatRep.toReal_ofNat]
    constructor
    · intro hge
      by_contra hh
      have bound := hn hh
      push_cast at bound
      linarith only [bound,hu,hge,ha]
    · intro hh
      linarith only [hy hh,hl,ha]
  exact ComputablePred.halting_problem 0
    ((Computable.computablePred (p := fun c => dec c = true)
      (hd.of_eq fun c => by cases dec c <;> rfl)).of_eq he)

theorem sum_capacity_no_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ V : GFMAC2, ∃ q : RatRep,
      Encodable.encode q ∈ c.eval (Encodable.encode (V.1.toRaw,V.2)) ∧
      |q.toReal - sumCapacity V z| ≤ ε := by
  intro h
  choose f hf he using h
  exact sum_capacity_uncomputable z ε hε ⟨f,(computable_iff_program f).mpr ⟨c,hf⟩,he⟩

theorem sum_capacity_no_rat_program (z : Bool) {ε : ℝ} (hε : 0 < ε) (c : Nat.Partrec.Code) :
    ¬ ∀ V : GFMAC2, ∃ q : ℚ,
      Encodable.encode q ∈ c.eval (Encodable.encode (V.1.toRaw,V.2)) ∧
      |(q : ℝ) - sumCapacity V z| ≤ ε := by
  intro h
  choose f hf he using h
  have hc : Computable fun V => Encodable.encode (f V) :=
    (computable_iff_program _).mpr ⟨c,hf⟩
  refine sum_capacity_uncomputable z ε hε ⟨_,(RatRep.computable_ofRat_iff f).mpr hc,fun V => ?_⟩
  simpa only [RatRep.toReal,RatRep.toRat_ofRat] using he V

#print axioms sum_max
#print axioms sum_halting_gap
#print axioms sum_capacity_uncomputable
#print axioms sum_capacity_no_program
#print axioms sum_capacity_no_rat_program

end ExtraChannels.GFMAC2

end
end
