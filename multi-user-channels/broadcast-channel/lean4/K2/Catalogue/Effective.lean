module

public import K2.Catalogue.Source

@[expose] public section

/-! Effective numerical parameters, without enumerating a finite action or
using the action size in any of the alphabet sizes. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue

open SubgroupTestValue (SubgroupTestData)

def wordCount (g D : ℕ) : ℕ := Nat.rec 1 (fun _ w => g * 2 * w + 1) D

theorem words_count (G : Type) [Fintype G] (D : ℕ) :
    (words G D).card = wordCount (Fintype.card G) D := by
  induction D with
  | zero => simp [words, wordCount]
  | succ d ih =>
    have hi : Function.Injective (fun p : Letter G × Word G => p.1 :: p.2) := by
      rintro ⟨l,w⟩ ⟨l',w'⟩ h
      simpa using h
    rw [words, card_insert_of_notMem (by simp), card_image_of_injective _ hi, card_product,
      card_univ, Fintype.card_prod, Fintype.card_bool, ih]
    rfl

def denominator (T : SubgroupTestData) (η : ℕ) : ℕ := 2 ^ exponent T.nGen (width T η)

theorem u_fraction (T : SubgroupTestData) (η : ℕ) :
    u T.nGen (width T η) = 1 / (denominator T η : ℚ) := by
  simp [u, denominator, one_div]

def handSize (g s : ℕ) := 2 ^ (4 * (3*scale s)^4 * g)

theorem hands_card {G : Type} [Fintype G] {s : ℕ} (hs : 65536 ≤ s) :
    Fintype.card (Hands G (Half (Block (scale s)))) = handSize (Fintype.card G) s := by
  rw [Fintype.card_fun, port_card (E := Block (scale s)), block_rank (scale_large hs), ← pow_mul]
  rfl

def alphabets (T : SubgroupTestData) (η : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let s := width T η
  let c := 2^bits s
  let w := wordCount T.nGen (depth T)
  let h := handSize T.nGen s
  (c*h, h, c^w*h, h)

section Recursion

open Primrec

theorem primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem primrec_wordCount : Primrec₂ wordCount :=
  nat_rec (const 1)
    (nat_add.comp (nat_mul.comp (nat_mul.comp fst (const 2)) (snd.comp snd)) (const 1)).to₂

private theorem sum_primrec : Primrec (List.sum : List ℕ → ℕ) := by
  refine (list_foldr Primrec.id (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => ?_
  change l.foldr (· + ·) 0 = l.sum
  induction l with
  | nil => rfl
  | cons n l ih => simp [ih]

theorem primrec_gen : Primrec SubgroupTestData.nGen :=
  fst.comp (Primrec.of_equiv (e := SubgroupTestData.equivTuple))

theorem primrec_depth : Primrec depth :=
  succ.comp (sum_primrec.comp (list_map
    (snd.comp (Primrec.of_equiv (e := SubgroupTestData.equivTuple)))
    (sum_primrec.comp (list_map (fst.comp (snd.comp snd)) (list_length.comp snd).to₂)).to₂))

theorem primrec_width : Primrec₂ width := by
  refine (nat_max.comp (const 65536) (nat_max.comp (primrec_gen.comp fst) (nat_max.comp
    (primrec_wordCount.comp (primrec_gen.comp fst) (primrec_depth.comp fst)) snd))).to₂.of_eq ?_
  intro T η
  rw [width, words_count, Fintype.card_fin]

theorem primrec_bits : Primrec bits :=
  primrec_pow.comp (const 2) (primrec_pow.comp Primrec.id (const 100))

theorem primrec_scale : Primrec scale :=
  primrec_pow.comp (const 2) (nat_mul.comp (const 2) (primrec_pow.comp Primrec.id (const 100)))

theorem primrec_exponent : Primrec₂ exponent :=
  (nat_add.comp (nat_mul.comp (nat_mul.comp (const 4) (primrec_scale.comp snd)) fst)
    (succ.comp fst)).to₂

theorem primrec_denominator : Primrec₂ denominator :=
  (primrec_pow.comp (const 2) (primrec_exponent.comp (primrec_gen.comp fst)
    (primrec_width.comp fst snd))).to₂

theorem primrec_handSize : Primrec₂ handSize :=
  (primrec_pow.comp (const 2) (nat_mul.comp (nat_mul.comp (const 4)
    (primrec_pow.comp (nat_mul.comp (const 3) (primrec_scale.comp snd)) (const 4))) fst)).to₂

theorem primrec_alphabets : Primrec₂ alphabets := by
  have hs : Primrec fun p : SubgroupTestData × ℕ => width p.1 p.2 := primrec_width.comp fst snd
  have hc := primrec_pow.comp (const 2) (primrec_bits.comp hs)
  have hw : Primrec fun p : SubgroupTestData × ℕ => wordCount p.1.nGen (depth p.1) :=
    primrec_wordCount.comp (primrec_gen.comp fst) (primrec_depth.comp fst)
  have hh := primrec_handSize.comp (primrec_gen.comp fst) hs
  exact ((nat_mul.comp hc hh).pair (hh.pair ((nat_mul.comp (primrec_pow.comp hc hw) hh).pair hh))).to₂

end Recursion

#print axioms primrec_denominator
#print axioms primrec_alphabets

end K2.Catalogue
