import BdcUpper.Main

/-! A packet records two subtraces and a routing bit for each survivor.
Identity routing only needs the divergence of the first marginal. For two
noisy anchors we condition on raw routing before adding the divergences. -/

namespace DeletionCapacity.Upper.Routing
open BdcUpper BDCFormal Filter
open Finset (sum_neg_distrib sum_add_distrib sum_mul)
open scoped Topology

noncomputable section

abbrev Packet (n : ℕ) := Output n × Output n × Output n

def merge : List Bool → List Bool → List Bool → List Bool
  | [], _, _ => []
  | true :: l, x, y => x.headD false :: merge l x.tail y
  | false :: l, x, y => y.headD false :: merge l x y.tail

theorem merge_length (l x y : List Bool) : (merge l x y).length = l.length := by
  induction l generalizing x y with
  | nil => rfl
  | cons b l ih => cases b <;> simp [merge,ih]

variable {n : ℕ}

def decode (z : Packet n) : Output n :=
  ⟨merge z.2.2.val z.1.val z.2.1.val, (merge_length ..).trans_le z.2.2.property⟩

theorem decode_onto : Function.Surjective (decode (n := n)) := by
  have h (x : List Bool) : merge (List.replicate x.length true) x [] = x := by
    induction x with
    | nil => rfl
    | cons a x ih => simp [List.replicate_succ,merge,ih]
  intro y
  refine ⟨(y,Output.empty n,⟨List.replicate y.val.length true, by simpa using y.property⟩), ?_⟩
  exact Subtype.ext (h y.val)

def skip (z : Packet n) : Packet (n+1) :=
  (z.1.embed,z.2.1.embed,z.2.2.embed)

def first (b : Bool) (z : Packet n) : Packet (n+1) :=
  (z.1.prepend b,z.2.1.embed,z.2.2.prepend true)

def second (b : Bool) (z : Packet n) : Packet (n+1) :=
  (z.1.embed,z.2.1.prepend b,z.2.2.prepend false)

def coin (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : BinaryCode where
  prob b := if b then t else 1-t
  pos b := by split; exact ht; exact sub_pos.mpr ht1
  kraft := by simp

def simple : Observer Unit := ⟨(), fun _ _ => (), rfl⟩

def cost (K : BinaryCode) := outputCost simple (fun _ => K)

def fair := coin (1/2) (by norm_num) (by norm_num)

def price (K : BinaryCode) (z : Packet n) := cost fair z.2.1.val + cost K z.2.2.val

theorem fair_cost (b : Bool) : fair.cost b = Real.log 2 := by
  cases b <;> simp [fair,coin,BinaryCode.cost,one_div,show (1:ℝ)-2⁻¹ = 2⁻¹ by norm_num]

variable (p a : Anchor)

def small : Anchor where
  d := a.d*p.d
  pos := mul_pos a.pos p.pos
  lt_one := (mul_lt_of_lt_one_right a.pos p.lt_one).trans a.lt_one

def large : Anchor where
  d := 1-a.d*p.s
  pos := sub_pos.mpr ((mul_le_of_le_one_right a.pos.le
    (sub_le_self _ p.pos.le)).trans_lt a.lt_one)
  lt_one := sub_lt_self _ (mul_pos a.pos p.spos)

def rate (K : BinaryCode) : ℝ :=
  a.s*(Real.log 2 + K.cost false) + a.d*p.s*K.cost true

def chan (p : Anchor) (x : BitWord n) := deletionChannel n p.d p.pos.le p.lt_one.le x

theorem experiment (K : BinaryCode) (x : BitWord n) :
    ∃ P : Law (Packet n), P.map decode = chan (small p a) x ∧
      P.map Prod.fst = chan (large p a) x ∧ expect P (price K) = n * rate p a K := by
  induction n with
  | zero =>
    let e := Output.empty 0
    have m (f : Packet 0 → Output 0) : f = fun _ => e := by
      funext z
      exact Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (f z).property))
    refine ⟨Law.point (e,e,e), ?_, ?_, ?_⟩
    · rw [m decode,Law.map_const,chan,deletionChannel_zero]
    · rw [m Prod.fst,Law.map_const,chan,deletionChannel_zero]
    · simp [expect,Law.point,price,cost,e,Output.empty,outputCost]
  | succ n ih =>
    obtain ⟨P,h₀,h₁,h₂⟩ := ih (Fin.tail x)
    let b := x 0
    let U := (P.map skip).blend (P.map (first b)) p.d p.pos.le p.lt_one.le
    refine ⟨U.blend (P.map (second b)) a.d a.pos.le a.lt_one.le, ?_, ?_, ?_⟩
    · have e₀ : decode ∘ (skip (n := n)) = Output.embed ∘ decode := rfl
      have e₁ : decode ∘ (first (n := n) b) = Output.prepend b ∘ decode := rfl
      have e₂ : decode ∘ (second (n := n) b) = Output.prepend b ∘ decode := rfl
      have step := deletionChannel_cons b (Fin.tail x) (small p a).d
        (small p a).pos.le (small p a).lt_one.le
      simp only [b,Fin.cons_self_tail] at step
      simp only [U,Law.map_blend,Law.map_comp,e₀,e₁,e₂]
      simp only [← Law.map_comp,h₀,chan,step]
      ext y
      simp only [Law.blend,small,b]
      ring
    · have e₀ : Prod.fst ∘ (skip (n := n)) = Output.embed ∘ Prod.fst := rfl
      have e₁ : Prod.fst ∘ (first (n := n) b) = Output.prepend b ∘ Prod.fst := rfl
      have e₂ : Prod.fst ∘ (second (n := n) b) = Output.embed ∘ Prod.fst := rfl
      have step := deletionChannel_cons b (Fin.tail x) (large p a).d
        (large p a).pos.le (large p a).lt_one.le
      simp only [b,Fin.cons_self_tail] at step
      simp only [U,Law.map_blend,Law.map_comp,e₀,e₁,e₂]
      simp only [← Law.map_comp,h₁,chan,step]
      ext y
      simp only [Law.blend,large,Anchor.s,b]
      ring
    · have e₁ (z : Packet n) : price K (first b z) = price K z + K.cost true := by
        simp only [price,cost,first,Output.embed,Output.prepend,outputCost]; ring
      have e₂ (z : Packet n) :
          price K (second b z) = price K z + (Real.log 2 + K.cost false) := by
        simp only [price,cost,second,Output.embed,Output.prepend,outputCost,fair_cost]; ring
      have e₀ (z : Packet n) : price K (skip z) = price K z := rfl
      unfold U expect
      rw [Law.blend_expectation,Law.blend_expectation,Law.map_expectation,
        Law.map_expectation,Law.map_expectation]
      simp only [e₀,e₁,e₂,mul_add,sum_add_distrib,← sum_mul,P.total,one_mul]
      unfold expect at h₂
      rw [h₂]
      simp only [rate,Anchor.s,Nat.cast_succ]
      ring

def refLaw (K : BinaryCode) (Q : Law (Output n)) : Law (Packet n) :=
  Q.joint fun _ => (wordLaw (cost fair) n).joint fun _ => wordLaw (cost K) n

theorem ref_pos (K : BinaryCode) (Q : Law (Output n)) (hQ : ∀ y, 0 < Q.mass y)
    (z : Packet n) : 0 < (refLaw K Q).mass z :=
  mul_pos (hQ _) (mul_pos (wordLaw_pos _ _ _) (wordLaw_pos _ _ _))

theorem packet_bound (K : BinaryCode) (Q : Law (Output n)) (hQ : ∀ y, 0 < Q.mass y)
    (P : Law (Packet n)) :
    (P.map decode).divergence ((refLaw K Q).map decode) ≤
      (P.map Prod.fst).divergence Q + expect P (price K) + 2*Real.log (n+1) := by
  apply (Law.divergence_map_le P (refLaw K Q) decode
    (fun z hz => ((ref_pos K Q hQ z).ne' hz).elim)).trans
  have logR (z : Packet n) : -Real.log ((refLaw K Q).mass z) ≤
      -Real.log (Q.mass z.1) + price K z + 2*Real.log (n+1) := by
    simp only [refLaw,Law.joint]
    rw [Real.log_mul (hQ _).ne' (mul_pos (wordLaw_pos _ _ _) (wordLaw_pos _ _ _)).ne',
      Real.log_mul (wordLaw_pos _ _ _).ne' (wordLaw_pos _ _ _).ne',wordLaw_log,wordLaw_log]
    unfold price
    linarith [Real.log_le_log (part_pos (cost fair) n) (output_partition simple (fun _ => fair) n),
      Real.log_le_log (part_pos (cost K) n) (output_partition simple (fun _ => K) n)]
  have u := expect_mono P logR
  simp only [expect_add,expect_const] at u
  rw [Law.divergence_eq, Law.divergence_eq]
  unfold Law.crossEntropy
  rw [Law.map_expectation P Prod.fst (fun y => Real.log (Q.mass y))]
  simp only [expect,mul_neg,sum_neg_distrib] at u
  unfold expect
  linarith [Law.entropy_map_le P Prod.fst]

theorem routed {θ B : ℝ} (h : AmbientEnvelope p θ B) (K : BinaryCode) :
    operationalCapacity (small p a).d (small p a).pos.le (small p a).lt_one.le ≤
      (a.d*θ + rate p a K)/Real.log 2 := by
  let F (n : ℕ) := potentialEnvelope (a.d*θ + rate p a K) B n + 2*potentialEnvelope 0 0 n
  apply capacity_le_of_divergence_envelope _ _ _ F
  · intro n
    have ge : p.d ≤ (large p a).d := by
      unfold large; dsimp only [Anchor.s]
      nlinarith [a.spos,p.spos]
    obtain ⟨Q,hQ,hd⟩ := transported h (large p a).d ge (large p a).lt_one n
    refine ⟨(refLaw K Q).map decode, ?_, ?_⟩
    · intro y
      obtain ⟨z,rfl⟩ := decode_onto y
      exact (ref_pos K Q hQ z).trans_le (Law.map_mass_ge _ _ _)
    · intro x
      obtain ⟨P,hy,hz,he⟩ := experiment p a K x
      have m := packet_bound K Q hQ P
      rw [hy,hz,he] at m
      have eq : (1-(large p a).d)/p.s = a.d := by
        simp [large,p.spos.ne']
      have e := hd x
      rw [eq,potentialEnvelope,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at e
      apply m.trans
      apply (add_le_add_left (add_le_add_left e _) _).trans
      unfold F potentialEnvelope
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact le_of_eq (by field_simp; ring)
  · have q := (potentialEnvelope_limit (a.d*θ + rate p a K) B).add
      ((potentialEnvelope_limit 0 0).const_mul 2)
    simpa only [F,add_div, mul_div_assoc,zero_div,mul_zero,add_zero] using q

def binaryEntropy (t : ℝ) :=
  (-(1-t)*Real.log (1-t) - t*Real.log t) / Real.log 2

theorem below_anchor {θ B β : ℝ} (h : AmbientEnvelope p θ B)
    (ht : θ ≤ p.s*β*Real.log 2) {d : ℝ} (hd : 0 < d) (hp : d < p.d) :
    let r := d/p.d
    operationalCapacity d hd.le (hp.trans p.lt_one).le ≤
      1-r + r*p.s*β + (1-d)*binaryEntropy (r*p.s/(1-d)) := by
  let a : Anchor := ⟨d/p.d,div_pos hd p.pos,(div_lt_one p.pos).mpr hp⟩
  let t := a.d*p.s/(1-d)
  have ds := sub_pos.mpr (hp.trans p.lt_one)
  have t0 : 0 < t := div_pos (mul_pos a.pos p.spos) ds
  have eq : a.d*p.d = d := div_mul_cancel₀ _ p.pos.ne'
  have t1 : t < 1 := (div_lt_one ds).mpr (by dsimp [Anchor.s]; linarith [a.lt_one])
  have et : (1-d)*t = a.d*p.s := mul_div_cancel₀ _ ds.ne'
  have ef : (1-d)*(1-t) = 1-a.d := by dsimp [Anchor.s] at et; linarith
  have m := routed p a h (coin t t0 t1)
  have e : (small p a).d = d := eq
  dsimp only
  convert m.trans (show _ ≤ 1-a.d + a.d*p.s*β + (1-d)*binaryEntropy t from ?_) using 1
  · congr; exact e.symm
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ h2).mpr
  simp only [rate,coin,BinaryCode.cost,Bool.false_eq_true,ite_false,ite_true,binaryEntropy]
  rw [add_mul, mul_assoc (1-d), div_mul_cancel₀ _ h2.ne']
  have k₀ := congrArg (fun x => x*Real.log (1-t)) ef
  have k₁ := congrArg (fun x => x*Real.log t) et
  change (1-d)*(1-t)*Real.log (1-t) = _ at k₀
  change (1-d)*t*Real.log t = _ at k₁
  unfold Anchor.s at *
  linarith only [k₀,k₁,mul_le_mul_of_nonneg_left ht a.pos.le]

/-! `Independent` holds at fixed raw routing. `route` then averages
a convex functional, without assuming independence after mixing. -/

private def Independent (P : Law (Packet n)) (A B : Law (Output n)) : Prop :=
  ∀ g : Output n → Output n → ℝ,
    expect P (fun z => g z.1 z.2.1) = expect A (fun x => expect B (g x))

private theorem joint_entropy {P : Law (Packet n)} {A B : Law (Output n)}
    (h : Independent P A B) : A.entropy + B.entropy ≤ P.entropy := by
  let f : Packet n → Output n × Output n := fun z => (z.1,z.2.1)
  have he : P.map f = A.joint (fun _ => B) := by
    ext ⟨x,y⟩
    have t := h (fun u v => if u = x ∧ v = y then 1 else 0)
    simpa [expect,Law.map,Law.joint,f,ite_and,mul_ite] using t
  have t := Law.entropy_map_le P f
  rw [he,Law.entropy_joint,← Finset.sum_mul,A.total,one_mul] at t
  exact t

private def label (K : BinaryCode) (z : Packet n) := cost K z.2.2.val

private def reference (K : BinaryCode) (Q R : Law (Output n)) : Law (Packet n) :=
  Q.joint fun _ => R.joint fun _ => wordLaw (cost K) n

private theorem reference_pos (K : BinaryCode) {Q R : Law (Output n)}
    (hq : ∀ x, 0 < Q.mass x) (hr : ∀ y, 0 < R.mass y) (z : Packet n) :
    0 < (reference K Q R).mass z :=
  mul_pos (hq _) (mul_pos (hr _) (wordLaw_pos _ _ _))

private theorem fixed_bound (K : BinaryCode) {Q R A B : Law (Output n)}
    (hq : ∀ x, 0 < Q.mass x) (hr : ∀ y, 0 < R.mass y)
    {P : Law (Packet n)} (h : Independent P A B) :
    (P.map decode).divergence ((reference K Q R).map decode) ≤
      A.divergence Q + B.divergence R + expect P (label K) + Real.log (n+1) := by
  apply (Law.divergence_map_le P (reference K Q R) decode
    (fun z hz => ((reference_pos K hq hr z).ne' hz).elim)).trans
  have logR (z : Packet n) : -Real.log ((reference K Q R).mass z) ≤
      -Real.log (Q.mass z.1) + -Real.log (R.mass z.2.1) + label K z + Real.log (n+1) := by
    simp only [reference,Law.joint]
    rw [Real.log_mul (hq _).ne' (mul_pos (hr _) (wordLaw_pos _ _ _)).ne',
      Real.log_mul (hr _).ne' (wordLaw_pos _ _ _).ne',wordLaw_log]
    unfold label
    linarith only [Real.log_le_log (part_pos (cost K) n) (output_partition simple (fun _ => K) n)]
  have hl := h (fun u _ => -Real.log (Q.mass u))
  have hr' := h (fun _ v => -Real.log (R.mass v))
  simp only [expect_const] at hl hr'
  have e := expect_mono P logR
  simp only [expect_add,expect_const,hl,hr'] at e
  rw [Law.divergence_eq,Law.divergence_eq,Law.divergence_eq]
  unfold Law.crossEntropy expect
  simp only [expect,mul_neg,sum_neg_distrib] at e
  linarith only [e,joint_entropy h]

private theorem emap {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (P : Law α) (f : α → β) (g : β → ℝ) :
    expect (P.map f) g = expect P (fun x => g (f x)) := Law.map_expectation ..

private theorem eblend {α : Type} [Fintype α] (P Q : Law α)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (g : α → ℝ) :
    expect (P.blend Q d hd hd1) g = d*expect P g + (1-d)*expect Q g :=
  Law.blend_expectation ..

private def send (p : Anchor) (f : Packet n → Packet (n+1)) (P : Law (Packet n)) :=
  (P.map skip).blend (P.map f) p.d p.pos.le p.lt_one.le

private theorem send_blend (p u : Anchor) (f : Packet n → Packet (n+1)) (P Q : Law (Packet n)) :
    send p f (P.blend Q u.d u.pos.le u.lt_one.le) =
      (send p f P).blend (send p f Q) u.d u.pos.le u.lt_one.le := by
  simp only [send,Law.map_blend]
  ext z
  simp only [Law.blend]
  ring

private def subchan (p : Anchor) := thinOutput n p.d p.pos.le p.lt_one.le

private theorem send_first {p q : Anchor} {P : Law (Packet n)} {x y : Output n}
    (h : Independent P (subchan p x) (subchan q y)) (b : Bool) :
    Independent (send p (first b) P) (subchan p (x.prepend b)) (subchan q y.embed) := by
  intro g
  simp only [send,subchan,thinOutput_prepend,thinOutput_embed,eblend,emap,skip,first]
  rw [h (fun u v => g (u.prepend b) v.embed), h (fun u v => g u.embed v.embed)]
  rfl

private theorem send_second {p q : Anchor} {P : Law (Packet n)} {x y : Output n}
    (h : Independent P (subchan p x) (subchan q y)) (b : Bool) :
    Independent (send q (second b) P) (subchan p x.embed) (subchan q (y.prepend b)) := by
  intro g
  simp only [send,subchan,thinOutput_prepend,thinOutput_embed,eblend,emap,skip,second,
    expect_add,expect_mul]
  rw [h (fun u v => g u.embed (v.prepend b)), h (fun u v => g u.embed v.embed)]
  rfl

private theorem send_label (p : Anchor) (K : BinaryCode) (b : Bool)
    (f : Packet n → Packet (n+1)) (hf : ∀ z, (f z).2.2 = z.2.2.prepend b)
    (P : Law (Packet n)) :
    expect (send p f P) (label K) = expect P (label K) + p.s*K.cost b := by
  have e (z : Packet n) : label K (f z) = K.cost b + label K z := by
    rw [label,hf]; rfl
  have e' (z : Packet n) : label K (skip z) = label K z := rfl
  simp only [send,eblend,emap,e,e',expect_add,expect_const,Anchor.s]
  ring

private def mixed (p q u : Anchor) : Anchor where
  d := u.d*p.d + u.s*q.d
  pos := add_pos (mul_pos u.pos p.pos) (mul_pos u.spos q.pos)
  lt_one := by
    have e := add_lt_add (mul_lt_of_lt_one_right u.pos p.lt_one)
      (mul_lt_of_lt_one_right u.spos q.lt_one)
    simpa only [Anchor.s,add_sub_cancel] using e

private def slope (p q u : Anchor) (K : BinaryCode) (θ φ : ℝ) :=
  u.d*(θ + p.s*K.cost true) + u.s*(φ + q.s*K.cost false)

private theorem route (p q u : Anchor) (K : BinaryCode) (θ φ : ℝ) (x : BitWord n) :
    ∃ P : Law (Packet n), P.map decode = chan (mixed p q u) x ∧
      ∀ (V : Law (Packet n) → ℝ) (C : ℝ),
        (∀ A B, V (A.blend B u.d u.pos.le u.lt_one.le) ≤ u.d*V A + u.s*V B) →
        (∀ (l r : Output n) (Z : Law (Packet n)), Independent Z (subchan p l) (subchan q r) →
          V Z ≤ l.val.length*θ + r.val.length*φ + C + expect Z (label K)) →
        V P ≤ n*slope p q u K θ φ + C := by
  induction n with
  | zero =>
    let e := Output.empty 0
    have eq (z : Packet 0) : decode z = e :=
      Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (decode z).property))
    refine ⟨Law.point (e,e,e), ?_, ?_⟩
    · rw [funext eq,Law.map_const,chan,deletionChannel_zero]
    · intro V C _ h
      have ind : Independent (Law.point (e,e,e)) (subchan p e) (subchan q e) := by
        intro g
        simp [e,subchan,thinOutput_empty,expect,Law.point]
      simpa [expect,Law.point,label,cost,e,Output.empty,outputCost] using h e e _ ind
  | succ n ih =>
    obtain ⟨P,hP,h⟩ := ih (Fin.tail x)
    let b := x 0
    refine ⟨(send p (first b) P).blend (send q (second b) P) u.d u.pos.le u.lt_one.le, ?_, ?_⟩
    · have e₀ : decode ∘ (skip (n := n)) = Output.embed ∘ decode := rfl
      have e₁ : decode ∘ (first (n := n) b) = Output.prepend b ∘ decode := rfl
      have e₂ : decode ∘ (second (n := n) b) = Output.prepend b ∘ decode := rfl
      have step := deletionChannel_cons b (Fin.tail x) (mixed p q u).d
        (mixed p q u).pos.le (mixed p q u).lt_one.le
      simp only [b,Fin.cons_self_tail] at step
      simp only [send,Law.map_blend,Law.map_comp,e₀,e₁,e₂]
      simp only [← Law.map_comp,hP,chan,step]
      ext y
      simp only [Law.blend,mixed,Anchor.s,b]
      ring
    · intro V C convex fixed
      have hl := h (fun Z => V (send p (first b) Z)) (C + θ + p.s*K.cost true)
        (by intro A B; rw [send_blend]; exact convex _ _) (by
          intro l r Z hz
          have t := fixed (l.prepend b) r.embed _ (send_first hz b)
          rw [send_label p K true (first b) (fun _ => rfl)] at t
          simp only [Output.prepend,Output.embed,List.length_cons,Nat.cast_add,Nat.cast_one] at t
          linarith only [t])
      have hr := h (fun Z => V (send q (second b) Z)) (C + φ + q.s*K.cost false)
        (by intro A B; rw [send_blend]; exact convex _ _) (by
          intro l r Z hz
          have t := fixed l.embed (r.prepend b) _ (send_second hz b)
          rw [send_label q K false (second b) (fun _ => rfl)] at t
          simp only [Output.prepend,Output.embed,List.length_cons,Nat.cast_add,Nat.cast_one] at t
          linarith only [t])
      apply (convex _ _).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left hl u.pos.le)
        (mul_le_mul_of_nonneg_left hr u.spos.le)).trans_eq
      rw [Nat.cast_succ]
      unfold slope Anchor.s
      ring

private theorem mixed_bound (p q u : Anchor) {θ φ B D : ℝ}
    (hp : AmbientEnvelope p θ B) (hq : AmbientEnvelope q φ D) (K : BinaryCode) :
    operationalCapacity (mixed p q u).d (mixed p q u).pos.le (mixed p q u).lt_one.le ≤
      slope p q u K θ φ / Real.log 2 := by
  let F (n : ℕ) := potentialEnvelope (slope p q u K θ φ) (B+D) n + 2*potentialEnvelope 0 0 n
  apply capacity_le_of_divergence_envelope _ _ _ F
  · intro n
    obtain ⟨A,ha,hA⟩ := hp n
    obtain ⟨B',hb,hB⟩ := hq n
    let R := (reference K A B').map decode
    have hr (y) : 0 < R.mass y := by
      obtain ⟨z,rfl⟩ := decode_onto y
      exact (reference_pos K ha hb z).trans_le (Law.map_mass_ge _ _ _)
    refine ⟨R,hr,fun x => ?_⟩
    obtain ⟨P,he,h⟩ := route p q u K θ φ x
    have hv := h (fun Z => (Z.map decode).divergence R) (2*(B+D) + 3*Real.log (n+1))
      (by
        intro U V
        have hs : R.blend R u.d u.pos.le u.lt_one.le = R := by
          ext y; simp only [Law.blend]; ring
        have e := Law.divergence_blend_le (U.map decode) (V.map decode) R R
          u.d u.pos.le u.lt_one.le (fun y hy => ((hr y).ne' hy).elim)
          (fun y hy => ((hr y).ne' hy).elim)
        rw [hs] at e
        rw [Law.map_blend]
        exact e)
      (by
        intro l r Z hz
        apply (fixed_bound K ha hb hz).trans
        unfold subchan
        linarith only [hA l,hB r])
    rw [he] at hv
    apply hv.trans_eq
    unfold F potentialEnvelope
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    ring
  · have t := (potentialEnvelope_limit (slope p q u K θ φ) (B+D)).add
      ((potentialEnvelope_limit 0 0).const_mul 2)
    simpa only [F,add_div,mul_div_assoc,zero_div,mul_zero,add_zero] using t

/-- Route to two arbitrary interior anchors with common finite-length
references. Only the routing labels of the surviving symbols are priced. -/
theorem two_anchor (p q : Anchor) {θ φ B D β γ : ℝ}
    (hp : AmbientEnvelope p θ B) (hq : AmbientEnvelope q φ D)
    (ht : θ ≤ p.s*β*Real.log 2) (hf : φ ≤ q.s*γ*Real.log 2)
    {d : ℝ} (hd : p.d < d) (hd' : d < q.d) :
    let r := (q.d-d)/(q.d-p.d)
    operationalCapacity d (p.pos.trans hd).le (hd'.trans q.lt_one).le ≤
      r*p.s*β + (1-r)*q.s*γ + (1-d)*binaryEntropy (r*p.s/(1-d)) := by
  have pos := sub_pos.mpr (hd.trans hd')
  let u : Anchor := ⟨(q.d-d)/(q.d-p.d),div_pos (sub_pos.mpr hd') pos,
    (div_lt_one pos).mpr (sub_lt_sub_left hd _)⟩
  have ed : (mixed p q u).d = d := by
    dsimp only [mixed,u,Anchor.s]
    field_simp
    ring
  have sum : u.d*p.s + u.s*q.s = 1-d := by
    simp only [mixed,Anchor.s] at ed ⊢
    linarith only [ed]
  have ds := sub_pos.mpr (hd'.trans q.lt_one)
  let t := u.d*p.s/(1-d)
  have ht0 : 0 < t := div_pos (mul_pos u.pos p.spos) ds
  have ht1 : t < 1 := (div_lt_one ds).mpr (by linarith only [sum,mul_pos u.spos q.spos])
  have et : (1-d)*t = u.d*p.s := mul_div_cancel₀ _ ds.ne'
  have ef : (1-d)*(1-t) = u.s*q.s := by linarith only [sum,et]
  have m := mixed_bound p q u hp hq (coin t ht0 ht1)
  dsimp only
  convert m.trans (show _ ≤ u.d*p.s*β + u.s*q.s*γ + (1-d)*binaryEntropy t from ?_) using 1
  · congr; exact ed.symm
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ h2).mpr
  simp only [slope,coin,BinaryCode.cost,Bool.false_eq_true,ite_false,ite_true,binaryEntropy]
  rw [add_mul,mul_assoc (1-d),div_mul_cancel₀ _ h2.ne']
  have k₀ := congrArg (fun x => x*Real.log (1-t)) ef
  have k₁ := congrArg (fun x => x*Real.log t) et
  change (1-d)*(1-t)*Real.log (1-t) = _ at k₀
  change (1-d)*t*Real.log t = _ at k₁
  linarith only [k₀,k₁,mul_le_mul_of_nonneg_left ht u.pos.le,mul_le_mul_of_nonneg_left hf u.spos.le]

end
end DeletionCapacity.Upper.Routing
