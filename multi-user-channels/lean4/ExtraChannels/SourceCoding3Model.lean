module

public import ExtraChannels.SourceCoding3Defs

/-!
# The binary-distortion source and its exact code

The table, mask, challenge and selectors are fresh at each position. Only the
third terminal observes the query. A reproduction includes the decoder's own
registry and negative selector; no fixed strategy is built into the loss.
-/

@[expose] public section
noncomputable section
namespace ExtraChannels.SC3

open Relay.Budget Finset
open IC.Registry (Challenge)
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096

structure Gadget where
  u : ℕ
  z : ℕ
  r : ℕ
  m : ℕ
  w : ℕ
  J : ℕ
  u_pos : 0 < u
  r_pos : 0 < r
  small : z + r ≤ u
  label : Challenge z → Fin r → Bool → Fin u → ℕ

namespace Gadget

variable (G : Gadget)

abbrev X := Tape G.u G.m G.w G.J
abbrev Q := Query G.u (Challenge G.z)
abbrev Read := Readout G.u G.m G.w G.J
abbrev Ticket := Sample G.u G.m G.w G.J (Challenge G.z)
abbrev Payload := G.X × G.Read × G.Read
abbrev Output := G.Q × Fin G.r × Word G.u × G.Payload

def answer (x y w : G.X) (q : G.Q) (a : Fin G.r) (r : Word G.u) : G.Payload :=
  (mask y w, Relay.Budget.read (G.label q.2 a false) q.1 x,
    Relay.Budget.read (G.label q.2 a true) r w)

def valid (u : G.Ticket) (o : G.Output) : Prop :=
  o.1 = u.2 ∧ o.2.2.2 = G.answer u.1.1 u.1.2.1 u.1.2.2 u.2 o.2.1 o.2.2.1

def source : DistSource3 where
  Ω := G.Ticket
  S₁ := G.X × G.X
  S₂ := G.X × G.X
  S₃ := G.X × G.Q
  Out := G.Output
  obs₁ u := (u.1.1, u.1.2.1)
  obs₂ u := (u.1.1, u.1.2.2)
  obs₃ u := (u.1.2.2, u.2)
  d a b c o := if G.valid ((a.1, a.2, b.2), c.2) o then 0 else 1
  nonneg := by intros; split <;> norm_num

theorem loss_eq (u : G.Ticket) (o : G.Output) :
    G.source.loss u o = if G.valid u o then 0 else 1 := by
  rfl

theorem feasible (u : G.source.Ω) : ∃ o, G.source.loss u o = 0 := by
  change G.Ticket at u
  let a : Fin G.r := ⟨0,G.r_pos⟩
  let r : Word G.u := fun _ => 0
  exact ⟨(u.2,a,r,G.answer u.1.1 u.1.2.1 u.1.2.2 u.2 a r),
    (G.loss_eq ..).trans (ite_eq_left ⟨rfl,rfl⟩)⟩

def F := G.J * (4 * G.m + 2 * G.w)
def h := G.J * (G.m + G.w)
def bench := G.u * (2 * G.F + G.h + 2) + G.z
def repairBits := G.u * (G.F + 2 * G.h)

theorem card_payload : Fintype.card G.Payload = 2 ^ G.repairBits := by
  have hx : Fintype.card G.X = 2 ^ (G.u * G.F) := by
    simp only [X, Tape, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin, card_pos_type, F]
  simp only [Payload, Read, Fintype.card_prod, hx, card_readout, ← pow_add]
  congr 1
  unfold repairBits h
  ring

variable (n : ℕ)
abbrev ports := n * G.u
abbrev TX := Tape (G.ports n) G.m G.w G.J
abbrev TZ := Fin n → Challenge G.z
abbrev TR := Fin n → Fin G.r
abbrev TQ := Query (G.ports n) (G.TZ n)
abbrev TD := Readout (G.ports n) G.m G.w G.J
abbrev TS := Sample (G.ports n) G.m G.w G.J (G.TZ n)
abbrev TB := G.TZ n × G.TR n

variable {G n}
def cat {n u : ℕ} {A : Type} (f : Fin n → Fin u → A) (i : Fin (n * u)) :=
  let p := finProdFinEquiv.symm i
  f p.1 p.2

def cut {n u : ℕ} {A : Type} (f : Fin (n * u) → A) (t : Fin n) (k : Fin u) :=
  f (finProdFinEquiv (t,k))

@[simp] theorem cut_cat {n u : ℕ} {A : Type} (f : Fin n → Fin u → A) :
    cut (cat f) = f := by funext t k; simp [cut, cat]
@[simp] theorem cat_cut {n u : ℕ} {A : Type} (f : Fin (n * u) → A) :
    cat (cut f) = f := by
  funext k
  exact congrArg f (finProdFinEquiv.apply_symm_apply k)

def joinX (x : Fin n → G.X) : G.TX n :=
  fun p => cat (fun t k => x t (k, p.2)) p.1

def cutX (x : G.TX n) (t : Fin n) : G.X := fun p => x (finProdFinEquiv (t,p.1),p.2)

@[simp] theorem cut_joinX (x : Fin n → G.X) : cutX (G := G) (joinX (G := G) x) = x := by
  funext t p; simp [cutX, joinX, cat]

@[simp] theorem join_cutX (x : G.TX n) : joinX (G := G) (cutX (G := G) x) = x := by
  funext p
  exact congrArg (fun i => x (i,p.2)) (finProdFinEquiv.apply_symm_apply p.1)

def joinQ (q : Fin n → G.Q) : G.TQ n := (cat fun t => (q t).1, fun t => (q t).2)
def cutQ (q : G.TQ n) (t : Fin n) : G.Q := (cut q.1 t, q.2 t)

@[simp] theorem join_cutQ (q : G.TQ n) : joinQ (G := G) (cutQ (G := G) q) = q := by
  simp [joinQ, cutQ]

variable (G n)

def block : G.TS n ≃ (Fin n → G.Ticket) where
  toFun u t := ((cutX (G := G) u.1.1 t, cutX (G := G) u.1.2.1 t, cutX (G := G) u.1.2.2 t),
    cutQ (G := G) u.2 t)
  invFun v := ((joinX (G := G) fun t => (v t).1.1, joinX (G := G) fun t => (v t).1.2.1,
    joinX (G := G) fun t => (v t).1.2.2), joinQ (G := G) fun t => (v t).2)
  left_inv u := by simp
  right_inv v := by funext t; simp [joinQ, cutQ]

def lab (b : Bool) (l : G.TB n) : Fin (G.ports n) → ℕ :=
  cat fun t => G.label (l.1 t) (l.2 t) b

def Matches (π : Equiv.Perm (Fin (G.ports n))) (a : G.TZ n → G.TR n) : Prop :=
  ∀ z i, G.lab n false (z,a z) i = G.lab n true (z,a z) (π i)

theorem size_eq : Size (G.ports n) G.m G.w G.J = G.ports n * G.F := by
  simp only [Size, Addr, Fintype.card_prod, Fintype.card_fin, card_pos_type, F]

theorem width_TX : width (G.TX n) = (G.ports n : ℝ) * G.F := by
  rw [width_tape, G.size_eq, Nat.cast_mul]

theorem width_TZ : width (G.TZ n) = (n : ℝ) * G.z := by
  have he : Fintype.card (G.TZ n) = 2 ^ (n * G.z) := by
    simp only [TZ, Challenge, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm G.z n]
  rw [← Nat.cast_mul]
  exact log_card_pow he

theorem width_TQ : width (G.TQ n) = 2 * (G.ports n : ℝ) + (n : ℝ) * G.z := by
  rw [width_prod, width_word, G.width_TZ]

theorem width_TD : width (G.TD n) = (G.ports n : ℝ) * G.h := by
  rw [← Nat.cast_mul]
  exact log_card_pow (card_readout ..)

theorem budget_eq :
    width (G.TX n) + width (G.TX n) + width (G.TQ n × G.TD n) = (n : ℝ) * G.bench := by
  rw [width_prod, G.width_TX, G.width_TQ, G.width_TD, bench, ports]
  push_cast
  ring

theorem query_small : width (G.TQ n) ≤ 3 * (G.ports n : ℝ) := by
  have h : n * G.z ≤ G.ports n := Nat.mul_le_mul_left n ((Nat.le_add_right ..).trans G.small)
  rw [G.width_TQ]
  have ha := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul] at ha
  linarith

theorem width_TB : width (G.TB n) ≤ (n : ℝ) * (G.z + (G.r : ℝ)) := by
  let _ : Nonempty (Fin G.r) := ⟨⟨0,G.r_pos⟩⟩
  have hr : Fintype.card (G.TR n) ≤ 2 ^ (n * G.r) := by
    simp only [TR, Fintype.card_fun, Fintype.card_fin, mul_comm n G.r, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have ht := H_le_bits (@id (G.TR n)) hr
  rw [H_id, Nat.cast_mul] at ht
  rw [width_prod, G.width_TZ, mul_add]
  exact add_le_add le_rfl ht

theorem ctrl_small : width (G.TB n × Word (G.ports n)) ≤ 3 * (G.ports n : ℝ) := by
  let _ : Nonempty (Fin G.r) := ⟨⟨0,G.r_pos⟩⟩
  rw [width_prod, width_word]
  have hx : n * (G.z + G.r) ≤ G.ports n := Nat.mul_le_mul_left n G.small
  have hr := Nat.cast_le (α := ℝ) |>.mpr hx
  rw [Nat.cast_mul,Nat.cast_add] at hr
  linarith only [hr,G.width_TB n]

section Perfect
variable (π : Equiv.Perm (Fin (G.ports n))) (a : G.TZ n → G.TR n)

def shifted (x : G.TX n) : G.TX n := fun p => x (π.symm p.1, p.2)
def rsel (q : G.TQ n) : Word (G.ports n) := q.1 ∘ π.symm

def send (w : G.TX n) (q : G.TQ n) : G.TD n :=
  Relay.Budget.read (G.lab n true (q.2, a q.2)) (G.rsel n π q) w

def recover (k : G.TX n) (q : G.TQ n) (d : G.TD n) : G.TD n :=
  fun i j => xor (k (π i, position (G.lab n false (q.2, a q.2) i) (q.1 i) j)) (d (π i) j)

theorem recovered (hm : G.Matches n π a) (x w : G.TX n) (q : G.TQ n) :
    G.recover n π a (mask w (G.shifted n π x)) q (G.send n π a w q) =
      Relay.Budget.read (G.lab n false (q.2,a q.2)) q.1 x := by
  funext i j
  have he (a b : Bool) : xor (xor a b) a = b := by cases a <;> cases b <;> rfl
  simp only [recover, send, rsel, Relay.Budget.read, probe, mask, shifted, Function.comp_apply,
    Equiv.symm_apply_apply, ← hm q.2 i, he]

def exactCode : G.source.Code n (G.TX n) (G.TX n) (G.TQ n × G.TD n) where
  enc₁ v := mask (joinX (G := G) fun t => (v t).2)
    (G.shifted n π (joinX (G := G) fun t => (v t).1))
  enc₂ v := mask (joinX (G := G) fun t => (v t).2)
    (G.shifted n π (joinX (G := G) fun t => (v t).1))
  enc₃ v :=
    let q := joinQ (G := G) fun t => (v t).2
    (q, G.send n π a (joinX (G := G) fun t => (v t).1) q)
  dec j k u t :=
    (cutQ (G := G) u.1 t, a u.1.2 t, cut (G.rsel n π u.1) t,
     cutX (G := G) (mask j k) t, cut (G.recover n π a k u.1 u.2) t, cut u.2 t)

theorem exactCode_zero (hm : G.Matches n π a) : (G.exactCode n π a).ZeroDistortion := by
  intro v t
  obtain ⟨u, rfl⟩ := (G.block n).surjective v
  let x := u.1.1
  let y := u.1.2.1
  let w := u.1.2.2
  let q := u.2
  let j := mask y (G.shifted n π x)
  let k := mask w (G.shifted n π x)
  let d := G.send n π a w q
  have ho : (G.exactCode n π a).reconstruct (G.block n u) t =
      (cutQ (G := G) q t, a q.2 t, cut (G.rsel n π q) t,
       cutX (G := G) (mask j k) t, cut (G.recover n π a k q d) t, cut d t) := by
    simp only [DistSource3.Code.reconstruct, exactCode, Function.comp_apply, source,
      block, Equiv.coe_fn_mk, join_cutQ, join_cutX]
    rfl
  have hp : mask j k = mask y w := by
    funext i
    change xor (xor (y i) (G.shifted n π x i)) (xor (w i) (G.shifted n π x i)) = xor (y i) (w i)
    cases y i <;> cases w i <;> cases G.shifted n π x i <;> rfl
  have ha : G.recover n π a k q d = Relay.Budget.read (G.lab n false (q.2,a q.2)) q.1 x :=
    G.recovered n π a hm x w q
  rw [ho, G.loss_eq, hp, ha]
  apply ite_eq_left
  refine ⟨rfl, Prod.ext rfl (Prod.ext ?_ ?_)⟩
  · funext i s
    simp [Relay.Budget.read, probe, lab, cut, cat, cutX, cutQ, block, answer, q, x]
  · funext i s
    simp [d, send, Relay.Budget.read, probe, lab, cut, cat, cutX, cutQ, block, answer, q, w]

end Perfect

section Converse
variable {I K L : Type} (C : G.source.Code n I K L)

def out (u : G.TS n) : Fin n → G.Output := C.reconstruct (G.block n u)

def trueAnswer (u : G.TS n) (t : Fin n) : G.Payload :=
  let x := G.block n u t
  let o := G.out n C u t
  G.answer x.1.1 x.1.2.1 x.1.2.2 x.2 o.2.1 o.2.2.1

/-- Analytical side information only: mark failures and correct the XOR and
the two reads for the decoder's actual controls, not the whole source ticket. -/
def correction (u : G.TS n) (t : Fin n) : Option G.Payload :=
  if G.valid (G.block n u t) (G.out n C u t) then none else some (G.trueAnswer n C u t)

def expmt : Experiment (G.ports n) G.m G.w G.J (G.TZ n) I K L (G.TB n)
    (Fin n → Option G.Payload) where
  first x y := C.enc₁ fun t => (cutX (G := G) x t, cutX (G := G) y t)
  second x w := C.enc₂ fun t => (cutX (G := G) x t, cutX (G := G) w t)
  helper w q := C.enc₃ fun t => (cutX (G := G) w t, cutQ (G := G) q t)
  labels u := (u.2.2, fun t => (G.out n C u t).2.1)
  sel u := cat fun t => (G.out n C u t).2.2.1
  pos := G.lab n false
  neg := G.lab n true
  repair := G.correction n C

theorem answer_eq (u v : G.TS n) (ho : G.out n C u = G.out n C v)
    (he : G.correction n C u = G.correction n C v) (t : Fin n) :
    G.trueAnswer n C u t = G.trueAnswer n C v t := by
  have h := congrFun he t
  dsimp only [correction] at h
  split at h <;> rename_i hu <;> split at h <;> rename_i hv
  · exact hu.2.symm.trans ((congrArg (fun a => (a t).2.2.2) ho).trans hv.2)
  · contradiction
  · contradiction
  · exact Option.some.inj h

theorem correct : (G.expmt n C).Correct := by
  intro u v hs he
  have ho : G.out n C u = G.out n C v :=
    congrArg₂ (fun (p : I × K) l => C.dec p.1 p.2 l) (Prod.mk.inj hs).1 (Prod.mk.inj he).1
  have hq : u.2 = v.2 := (Prod.mk.inj hs).2
  have ha := G.answer_eq n C u v ho (Prod.mk.inj he).2
  constructor
  · change ((u.2.2, fun t => (G.out n C u t).2.1), cat fun t => (G.out n C u t).2.2.1) = _
    rw [hq, ho]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    rcases p with ⟨i,k⟩
    obtain ⟨⟨t,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := G.u)).surjective i
    exact congrFun (Prod.mk.inj (ha t)).1 (j,k)
  · funext i k
    obtain ⟨⟨t,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := G.u)).surjective i
    have hx := congrFun (congrFun (Prod.mk.inj (Prod.mk.inj (ha t)).2).1 j) k
    simpa only [Experiment.PAD, Experiment.A, expmt, lab, cat, Equiv.symm_apply_apply, block, Equiv.coe_fn_mk,
      trueAnswer, answer, Relay.Budget.read, probe, cutX, cutQ, cut] using hx
  · funext i k
    obtain ⟨⟨t,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := G.u)).surjective i
    have hx := congrFun (congrFun (Prod.mk.inj (Prod.mk.inj (ha t)).2).2 j) k
    simpa only [Experiment.PAD, Experiment.D, expmt, lab, cat, Equiv.symm_apply_apply, block, Equiv.coe_fn_mk,
      trueAnswer, answer, Relay.Budget.read, probe, cutX, cutQ, cut] using hx

def δ := (G.repairBits : ℝ)⁻¹

theorem repairBits_pos (hj : 0 < G.J) (hm : 0 < G.m) : 0 < G.repairBits := by
  have := G.u_pos
  unfold repairBits F h
  positivity

theorem δ_pos (hj : 0 < G.J) (hm : 0 < G.m) : 0 < G.δ :=
  inv_pos.mpr (Nat.cast_pos.mpr (G.repairBits_pos hj hm))

theorem H_correction_bound (hn : 0 < n) :
    H (G.correction n C) ≤ n + C.distortion * n * G.repairBits := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let S (u : G.TS n) := univ.filter fun t => ¬ G.valid (G.block n u t) (G.out n C u t)
  have hcount (u : G.TS n) : ((S u).card : ℝ) =
      (𝔼 t, (G.source.loss (G.block n u t) (G.out n C u t) : ℝ)) * n := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
    simp only [S, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      loss_eq, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one, ite_not]
  have herr : (𝔼 u, ((S u).card : ℝ)) = C.distortion * n := by
    simp only [hcount, ← expect_mul]
    exact congrArg (· * (n : ℝ)) (Fintype.expect_equiv (G.block n) _
      (fun x => 𝔼 t, (G.source.loss (x t) (C.reconstruct x t) : ℝ)) fun _ => rfl)
  have hb := add_support (G.correction n C) S
    (fun u => (S u).card * G.repairBits) (by
      intro i
      refine ⟨S i → G.Payload, inferInstance, fun u t => G.trueAnswer n C u t, ?_, ?_⟩
      · rw [Fintype.card_fun, Fintype.card_coe, G.card_payload, ← pow_mul, Nat.mul_comm]
      intro j l hj hl he
      funext t
      have ht (u : G.TS n) : t ∈ S u ↔ ¬ G.valid (G.block n u t) (G.out n C u t) :=
        (mem_filter.trans (and_iff_right (mem_univ _)))
      by_cases h : t ∈ S i
      · have hj' := (ht j).mp (hj.symm ▸ h)
        have hl' := (ht l).mp (hl.symm ▸ h)
        simp only [correction, ite_eq_right hj', ite_eq_right hl']
        exact congrArg some (congrFun he ⟨t,h⟩)
      · have hj' : G.valid (G.block n j t) (G.out n C j t) :=
          by_contra fun hh => h (hj ▸ (ht j).mpr hh)
        have hl' : G.valid (G.block n l t) (G.out n C l t) :=
          by_contra fun hh => h (hl ▸ (ht l).mpr hh)
        simp [correction, hj', hl'])
  have h₁ := (H_le_of_factors (G.correction n C) (pair (G.correction n C) S)
    fun _ _ h => (Prod.mk.inj h).1).trans hb
  have h₂ : H S ≤ (n : ℝ) := H_le_bits S (by simp)
  simp only [Nat.cast_mul, ← expect_mul, herr] at h₁
  exact h₁.trans ((add_le_add le_rfl h₂).trans_eq (add_comm ..))

theorem H_correction (hn : 0 < n) (hd : C.distortion ≤ G.δ) :
    H (G.correction n C) ≤ 2 * (n : ℝ) := by
  have h : C.distortion * n * G.repairBits ≤ (n : ℝ) := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans inv_mul_le_one)
  rw [two_mul]
  exact (G.H_correction_bound n C hn).trans (add_le_add le_rfl h)

end Converse

#print axioms exactCode_zero
#print axioms correct
#print axioms card_payload
#print axioms H_correction_bound
#print axioms H_correction

end Gadget
end ExtraChannels.SC3
end
