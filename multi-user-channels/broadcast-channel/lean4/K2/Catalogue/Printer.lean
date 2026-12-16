module

public import K2.Catalogue.Weights
public import K2.Catalogue.Game

@[expose] public section

/-! An arithmetic printer for the actual rational free game. The equivalence
numbering the half vectors occurs in the proof, not in the output program. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue.Printer

open SubgroupTestValue (SubgroupTestData)

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1536

def hand (g q : ℕ) := (q*q)^g

def left (q x i : ℕ) := digit (q*q) x i / q
def right (q x i : ℕ) := digit (q*q) x i % q
def join (q x y : ℕ) := y + q*x

def charge (T : SubgroupTestData) (c q t k x y a b : ℕ) :=
  let h := hand T.nGen q
  if checked T c (x/h) (a/h) then
    product T.nGen fun i =>
      weight q t k (portNo T.nGen (depth T).pred c (a/h) i false)
        (join q (left q (x%h) i) (left q (a%h) i)) (join q (left q b i) (left q y i)) *
      weight q t k (portNo T.nGen (depth T).pred c (a/h) i true)
        (join q (right q (a%h) i) (right q (x%h) i)) (join q (right q y i) (right q b i))
  else 0

def answers (T : SubgroupTestData) (c q : ℕ) :=
  c^wordCount T.nGen (depth T) * hand T.nGen q

section Packing

variable {H : Type} {q c t : ℕ} (e : H ≃ Fin q)

def hands (g : ℕ) : Hands (Fin g) H ≃ Fin (hand g q) :=
  ((Equiv.refl (Fin g)).arrowCongr (two e)).trans finFunctionFinEquiv

def ask (g c : ℕ) : AliceQ (Fin g) (Fin c) H ≃ Fin (c * hand g q) :=
  ((Equiv.refl _).prodCongr (hands e g)).trans finProdFinEquiv

def reply (T : SubgroupTestData) (c : ℕ) :
    AliceA (Fin T.nGen) (Fin c) H (depth T) ≃ Fin (answers T c q) :=
  ((vector (wordOrder _ _)).prodCongr (hands e _)).trans finProdFinEquiv

theorem pair_div {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val / n = i.val :=
  congrArg (fun p => p.1.val) (finProdFinEquiv.symm_apply_apply (i,j))

theorem pair_mod {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val % n = j.val :=
  congrArg (fun p => p.2.val) (finProdFinEquiv.symm_apply_apply (i,j))

theorem left_hands {g : ℕ} (x : Hands (Fin g) H) (i : Fin g) :
    left q (hands e g x) i = (e (x i).1).val :=
  (congrArg (· / q) (digit_vector (Equiv.refl _) (fun j => two e (x j)) i)).trans
    (pair_div (e (x i).1) (e (x i).2))

theorem right_hands {g : ℕ} (x : Hands (Fin g) H) (i : Fin g) :
    right q (hands e g x) i = (e (x i).2).val :=
  (congrArg (· % q) (digit_vector (Equiv.refl _) (fun j => two e (x j)) i)).trans
    (pair_mod (e (x i).1) (e (x i).2))

def table (T : SubgroupTestData) (c : ℕ) (ht : 0 < t) (k : ℕ) :
    PortTest (Label (Fin T.nGen) (Fin c) (depth T)) H :=
  sampled e (labelNo (D := (depth T).pred)) ht k

theorem charge_eq (T : SubgroupTestData) (ht : 0 < t) (k : ℕ)
    (x : AliceQ (Fin T.nGen) (Fin c) H) (y : Hands (Fin T.nGen) H)
    (a : AliceA (Fin T.nGen) (Fin c) H (depth T)) (b : Hands (Fin T.nGen) H) :
    (charge T c q t k (ask e _ c x) (hands e _ y) (reply e T c a) (hands e _ b) : ℚ) /
      ((t*t)^T.nGen : ℕ) = (table e T c ht k).payoff (accepts T) x y a b := by
  have hx : (ask e _ c x).val / hand T.nGen q = x.1.val :=
    pair_div x.1 (hands e _ x.2)
  have ha : (reply e T c a).val / hand T.nGen q = (vector (wordOrder _ _) a.1).val :=
    pair_div (vector (wordOrder _ _) a.1) (hands e _ a.2)
  have hx' : (ask e _ c x).val % hand T.nGen q = (hands e _ x.2).val :=
    pair_mod x.1 (hands e _ x.2)
  have ha' : (reply e T c a).val % hand T.nGen q = (hands e _ a.2).val :=
    pair_mod (vector (wordOrder _ _) a.1) (hands e _ a.2)
  have hn (i : Fin T.nGen) (s : Bool) :
      portNo T.nGen (depth T).pred c (vector (wordOrder _ _) a.1) i s =
        labelNo (D := (depth T).pred) (portLabel a.1 (i,s)) :=
    portNo_eq (D := (depth T).pred) a.1 i s
  simp only [charge, hx, ha, checked_iff, PortTest.payoff]
  split
  · simp only [product_eq, hx', ha', left_hands, right_hands, hn, table, sampled, two_val,
      join, div_mul_div_comm, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rfl
  · simp

def game (T : SubgroupTestData) (hc : 0 < c) (hq : 0 < q) (ht : 0 < t) (k : ℕ) :
    RatFreeGame where
  qA := c * hand T.nGen q
  qB := hand T.nGen q
  aA := answers T c q
  aB := hand T.nGen q
  qA_pos := by unfold hand; positivity
  qB_pos := by unfold hand; positivity
  aA_pos := by unfold answers hand; positivity
  aB_pos := by unfold hand; positivity
  payoff x y a b := (table e T c ht k).payoff (accepts T)
    ((ask e _ c).symm x) ((hands e _).symm y) ((reply e T c).symm a) ((hands e _).symm b)
  payoff_nonneg _ _ _ _ := PortTest.payoff_nonneg ..
  payoff_le_one _ _ _ _ := PortTest.payoff_le_one ..

theorem game_payoff (T : SubgroupTestData) (hc : 0 < c) (hq : 0 < q) (ht : 0 < t) (k : ℕ)
    (x : Fin (c * hand T.nGen q)) (y : Fin (hand T.nGen q))
    (a : Fin (answers T c q)) (b : Fin (hand T.nGen q)) :
    (game e T hc hq ht k).payoff x y a b =
      (charge T c q t k x y a b : ℚ) / ((t*t)^T.nGen : ℕ) := by
  simpa only [game, Equiv.apply_symm_apply] using
    (charge_eq e T ht k ((ask e _ c).symm x) ((hands e _).symm y)
      ((reply e T c).symm a) ((hands e _).symm b)).symm

end Packing

def divisor (a b : ℕ) := Nat.findGreatest (fun d => b % d = 0 ∧ a % d = 0) b

def fraction (a b : ℕ) := (a / divisor a b, b / divisor a b)

theorem fraction_eq (a b : ℕ) (hb : 0 < b) :
    fraction a b = ratToPair ((a:ℚ) / b) := by
  have hd : divisor a b = Nat.gcd b a := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨Nat.gcd_le_left a hb, fun _ => ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b a),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b a)⟩, ?_⟩
    intro n hn _ h
    exact hn.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left a hb)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2)))
  have hz : (0:ℤ) < b := by exact_mod_cast hb
  have he : (a:ℚ)/b = Rat.divInt (a:ℤ) b := by simp [Rat.divInt_eq_div]
  rw [fraction, hd, ratToPair, he, Rat.num_divInt, Rat.den_divInt,
    Int.sign_eq_one_of_pos hz, one_mul, Int.gcd_natCast_natCast, ← Int.natCast_ediv,
    Int.toNat_natCast, ite_eq_right hz.ne', Int.natAbs_natCast]

def flat (T : SubgroupTestData) (c q t k : ℕ) : RawRatFreeGame :=
  let h := hand T.nGen q
  let r := answers T c q
  (c*h,h,r,h, grid (c*h*h*r*h) fun i =>
    fraction (charge T c q t k (i/h/r/h) (i/h/r%h) (i/h%r) (i%h)) ((t*t)^T.nGen))

theorem game_raw {H : Type} {q c t : ℕ} (e : H ≃ Fin q) (T : SubgroupTestData)
    (hc : 0 < c) (hq : 0 < q) (ht : 0 < t) (k : ℕ) :
    (game e T hc hq ht k).toRaw = flat T c q t k := by
  unfold RatFreeGame.toRaw flat
  dsimp only
  rw [grid_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  apply congrArg List.ofFn
  funext i
  let p := (fin4Equiv (c * hand T.nGen q) (hand T.nGen q) (answers T c q)
    (hand T.nGen q)).symm i
  exact (congrArg ratToPair (game_payoff e T hc hq ht k p.1.1.1 p.1.1.2 p.1.2 p.2)).trans
    (fraction_eq _ _ (by positivity)).symm

section Recursion

open Primrec

variable {X : Type} [Primcodable X]

theorem pr_fraction : Primrec₂ fraction := by
  have hd : Primrec fun p : ℕ × ℕ => divisor p.1 p.2 := by
    apply nat_findGreatest (p := fun p d => p.2 % d = 0 ∧ p.1 % d = 0) snd
    exact ((Primrec.eq.comp (nat_mod.comp (snd.comp fst) snd) (const 0)).and
      (Primrec.eq.comp (nat_mod.comp (fst.comp fst) snd) (const 0))).primrecRel
  exact ((nat_div.comp fst hd).pair (nat_div.comp snd hd)).to₂

theorem pr_hand : Primrec₂ hand :=
  (primrec_pow.comp (nat_mul.comp snd snd) fst).to₂

theorem pr_answers {T : X → SubgroupTestData} {c q : X → ℕ}
    (hT : Primrec T) (hc : Primrec c) (hq : Primrec q) :
    Primrec fun x => answers (T x) (c x) (q x) :=
  nat_mul.comp (primrec_pow.comp hc
    (primrec_wordCount.comp (primrec_gen.comp hT) (primrec_depth.comp hT)))
    (pr_hand.comp (primrec_gen.comp hT) hq)

theorem pr_half {q x i : X → ℕ} (hq : Primrec q) (hx : Primrec x) (hi : Primrec i) :
    (Primrec fun p => left (q p) (x p) (i p)) ∧
    (Primrec fun p => right (q p) (x p) (i p)) := by
  have h := pr_digit (nat_mul.comp hq hq) hx hi
  exact ⟨nat_div.comp h hq,nat_mod.comp h hq⟩

theorem pr_join {q x y : X → ℕ} (hq : Primrec q) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun p => join (q p) (x p) (y p) :=
  nat_add.comp hy (nat_mul.comp hq hx)

theorem pr_charge {T : X → SubgroupTestData} {c q t k x y a b : X → ℕ}
    (hT : Primrec T) (hc : Primrec c) (hq : Primrec q) (ht : Primrec t) (hk : Primrec k)
    (hx : Primrec x) (hy : Primrec y) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun p => charge (T p) (c p) (q p) (t p) (k p) (x p) (y p) (a p) (b p) := by
  have hg := primrec_gen.comp hT
  have h := pr_hand.comp hg hq
  have hr := nat_div.comp ha h
  unfold charge
  refine Primrec.ite (pr_checked hT hc (nat_div.comp hx h) hr) (pr_product hg ?_) (const 0)
  have hq' : Primrec fun p : X × ℕ => q p.1 := hq.comp fst
  have hl := fun s => pr_portNo s (hg.comp fst) ((pred.comp (primrec_depth.comp hT)).comp fst)
    (hc.comp fst) (hr.comp fst) (Primrec.snd (α := X) (β := ℕ))
  have hX := pr_half hq' ((nat_mod.comp hx h).comp fst) snd
  have hY := pr_half hq' (hy.comp fst) snd
  have hA := pr_half hq' ((nat_mod.comp ha h).comp fst) snd
  have hB := pr_half hq' (hb.comp fst) snd
  exact nat_mul.comp (pr_weight hq' (ht.comp fst) (hk.comp fst) (hl false)
      (pr_join hq' hX.1 hA.1) (pr_join hq' hB.1 hY.1))
    (pr_weight hq' (ht.comp fst) (hk.comp fst) (hl true)
      (pr_join hq' hA.2 hX.2) (pr_join hq' hY.2 hB.2))

theorem pr_flat {T : X → SubgroupTestData} {c q t k : X → ℕ}
    (hT : Primrec T) (hc : Primrec c) (hq : Primrec q) (ht : Primrec t) (hk : Primrec k) :
    Primrec fun p => flat (T p) (c p) (q p) (t p) (k p) := by
  have hg := primrec_gen.comp hT
  have h := pr_hand.comp hg hq
  have r := pr_answers hT hc hq
  have d := primrec_pow.comp (nat_mul.comp ht ht) hg
  have x := nat_mul.comp hc h
  have size := nat_mul.comp (nat_mul.comp (nat_mul.comp x h) r) h
  have ia := nat_div.comp (Primrec.snd (α := X) (β := ℕ)) (h.comp fst)
  have iy := nat_div.comp ia (r.comp fst)
  unfold flat
  exact x.pair (h.pair (r.pair (h.pair (pr_grid size (pr_fraction.comp
    (pr_charge (hT.comp fst) (hc.comp fst) (hq.comp fst) (ht.comp fst) (hk.comp fst)
      (nat_div.comp iy (h.comp fst)) (nat_mod.comp iy (h.comp fst))
        (nat_mod.comp ia (r.comp fst)) (nat_mod.comp snd (h.comp fst))) (d.comp fst))))))

end Recursion

#print axioms charge_eq
#print axioms game_raw
#print axioms pr_flat

end K2.Catalogue.Printer
