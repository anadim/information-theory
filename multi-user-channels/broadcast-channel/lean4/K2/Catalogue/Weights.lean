module

public import K2.Catalogue.Numbering

@[expose] public section

/-! Effective enumeration of scalar tests. Only a lower bound on the
mean square of each label is needed for completeness. Labels failing that
finite integer comparison are replaced by the constant-one test. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue.Printer

set_option maxHeartbeats 800000

def total (n : ℕ) (f : ℕ → ℕ) := (grid n f).sum
def product (n : ℕ) (f : ℕ → ℕ) := (grid n f).prod

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i := by
  rw [total, grid_eq, List.sum_ofFn]

theorem product_eq (n : ℕ) (f : ℕ → ℕ) : product n f = ∏ i : Fin n, f i := by
  rw [product, grid_eq, List.prod_ofFn]

def entry (t k : ℕ) (l : Name) (x y : ℕ) := digit (t+1) k (Encodable.encode (l,x,y))

def mass (q t k : ℕ) (l : Name) :=
  total (q*q) fun x => total (q*q) fun y => entry t k l x y ^ 2

def heavy (q t k : ℕ) (l : Name) : Prop := (q*q)*(q*q) ≤ 2*t^2 * mass q t k l

def weight (q t k : ℕ) (l : Name) (x y : ℕ) :=
  if heavy q t k l then entry t k l x y else t

theorem weight_le (q t k : ℕ) (l : Name) (x y : ℕ) : weight q t k l x y ≤ t := by
  unfold weight
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos t))
  · exact le_rfl

def floor (t : ℕ) : ℝ := (1 - (2:ℝ)⁻¹) * ((t:ℝ)^2)⁻¹ ^ 2

theorem floor_nonneg (t : ℕ) : 0 ≤ floor t :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem floor_le_one {t : ℕ} (ht : 0 < t) : floor t ≤ 1 := by
  have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold floor
  exact (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)).trans
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h)))

section Scalar

variable {H L : Type} {q t : ℕ} (e : H ≃ Fin q)

def two : (H × H) ≃ Fin (q*q) := (e.prodCongr e).trans finProdFinEquiv

theorem two_val (x y : H) :
    (two e (x,y)).val = (e y).val + q * (e x).val := rfl

def sampled (ν : L → Name) (ht : 0 < t) (k : ℕ) : PortTest L H where
  pay l x y := (weight q t k (ν l) (two e x) (two e y) : ℚ) / t
  nonneg _ _ _ := by positivity
  le_one _ _ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast weight_le ..)

variable [Fintype H]

theorem mass_eq (t k : ℕ) (l : Name) :
    mass q t k l = ∑ p : Trial H, entry t k l (two e p.1) (two e p.2) ^ 2 := by
  simp only [mass, total_eq]
  rw [Fintype.sum_prod_type]
  rw [← (two e).sum_comp (fun i : Fin (q*q) =>
    ∑ j : Fin (q*q), entry t k l i j ^ 2)]
  apply sum_congr rfl
  intro x _
  exact ((two e).sum_comp (fun j : Fin (q*q) => entry t k l (two e x) j ^ 2)).symm

include e in
theorem trial_size : Fintype.card (Trial H) = (q*q)*(q*q) := by
  have h := Fintype.card_congr (two e)
  rw [Fintype.card_fin] at h
  rw [Fintype.card_prod, h]

variable [Nonempty H]

theorem heavy_iff (ht : 0 < t) (k : ℕ) (l : Name) :
    heavy q t k l ↔ floor t ≤ avg (fun p : Trial H =>
      ((entry t k l (two e p.1) (two e p.2) : ℝ) / t)^2) := by
  have hq := Fintype.card_pos (α := H)
  rw [Fintype.card_congr e, Fintype.card_fin] at hq
  rw [heavy, ← Nat.cast_le (α := ℝ), mass_eq e, floor, avg, trial_size e]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, div_pow, ← sum_div]
  field_simp
  ring_nf

theorem sampled_floor (ν : L → Name) (ht : 0 < t) (k : ℕ) (l : L) :
    floor t ≤ avg (fun p : Trial H => ((sampled e ν ht k).pay l p.1 p.2 : ℝ)^2) := by
  by_cases h : heavy q t k (ν l)
  · simpa only [sampled, weight, ite_eq_left h, Rat.cast_div, Rat.cast_natCast]
      using (heavy_iff e ht k (ν l)).mp h
  · apply (floor_le_one ht).trans
    have hn : (Fintype.card (Trial H) : ℝ) ≠ 0 := by positivity
    have ht' : (t : ℚ) ≠ 0 := by positivity
    simp only [sampled, weight, ite_eq_right h, div_self ht', Rat.cast_one, one_pow, avg,
      sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn, le_refl]

omit [Fintype H] [Nonempty H] in
theorem port_ext {M N : PortTest L H} (he : M.pay = N.pay) : M = N := by
  cases M
  cases N
  congr

variable [Fintype L]

/-- Every table on the right grid with sufficiently heavy labels occurs.
Only the interpolation of its finite list of entries uses choice. -/
theorem sampled_contains (ν : L → Name) (hν : Function.Injective ν)
    (ht : 0 < t) (M : PortTest L H)
    (entries : ∀ l x y, ∃ i : ℕ, i ≤ t ∧ M.pay l x y = (i:ℚ) / t)
    (squares : ∀ l, floor t ≤ avg (fun p : Trial H => (M.pay l p.1 p.2 : ℝ)^2)) :
    ∃ k, sampled e ν ht k = M := by
  choose v hv he using entries
  let addr := fun p : L × Trial H =>
    Encodable.encode (ν p.1, (two e p.2.1).val, (two e p.2.2).val)
  have hi : Function.Injective addr := by
    intro a b h
    have hh := Encodable.encode_injective h
    exact Prod.ext (hν (congrArg Prod.fst hh))
      (Prod.ext ((two e).injective (Fin.ext (congrArg (fun p => p.2.1) hh)))
        ((two e).injective (Fin.ext (congrArg (fun p => p.2.2) hh))))
  obtain ⟨k,hk⟩ := digits_exist addr hi (Nat.succ_pos t)
    (fun p => v p.1 p.2.1 p.2.2) (fun _ => Nat.lt_succ_of_le (hv ..))
  have hits (l : L) (x y : H × H) :
      entry t k (ν l) (two e x) (two e y) = v l x y := hk (l,x,y)
  have hh (l : L) : heavy q t k (ν l) := by
    rw [heavy_iff e ht]
    simpa only [he, hits, Rat.cast_div, Rat.cast_natCast] using squares l
  have hp : (sampled e ν ht k).pay = M.pay := by
    funext l x y
    simp only [sampled, weight, ite_eq_left (hh l), hits, he]
  exact ⟨k,port_ext hp⟩

end Scalar

section Recursion

open Primrec
variable {X : Type} [Primcodable X]

theorem pr_total {n : X → ℕ} {f : X → ℕ → ℕ} (hn : Primrec n)
    (hf : Primrec fun p : X × ℕ => f p.1 p.2) :
    Primrec fun x => total (n x) (f x) := by
  have hs : Primrec (List.sum : List ℕ → ℕ) := by
    refine (list_foldr Primrec.id (const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => ?_
    change l.foldr (· + ·) 0 = l.sum
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact hs.comp (pr_grid hn hf)

theorem pr_product {n : X → ℕ} {f : X → ℕ → ℕ} (hn : Primrec n)
    (hf : Primrec fun p : X × ℕ => f p.1 p.2) :
    Primrec fun x => product (n x) (f x) := by
  have hp : Primrec (List.prod : List ℕ → ℕ) := by
    refine (list_foldr Primrec.id (const 1)
      (nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => ?_
    change l.foldr (· * ·) 1 = l.prod
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact hp.comp (pr_grid hn hf)

theorem pr_entry {t k x y : X → ℕ} {l : X → Name}
    (ht : Primrec t) (hk : Primrec k) (hl : Primrec l) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun p => entry (t p) (k p) (l p) (x p) (y p) :=
  pr_digit (succ.comp ht) hk (Primrec.encode.comp (hl.pair (hx.pair hy)))

theorem pr_mass {q t k : X → ℕ} {l : X → Name}
    (hq : Primrec q) (ht : Primrec t) (hk : Primrec k) (hl : Primrec l) :
    Primrec fun p => mass (q p) (t p) (k p) (l p) := by
  have h := nat_mul.comp hq hq
  unfold mass
  apply pr_total h
  apply pr_total (h.comp fst)
  exact primrec_pow.comp (pr_entry (ht.comp (fst.comp fst)) (hk.comp (fst.comp fst))
    (hl.comp (fst.comp fst)) (snd.comp fst) snd) (const 2)

theorem pr_weight {q t k x y : X → ℕ} {l : X → Name}
    (hq : Primrec q) (ht : Primrec t) (hk : Primrec k) (hl : Primrec l)
    (hx : Primrec x) (hy : Primrec y) :
    Primrec fun p => weight (q p) (t p) (k p) (l p) (x p) (y p) := by
  have h := nat_mul.comp hq hq
  have hh : PrimrecPred fun p => heavy (q p) (t p) (k p) (l p) :=
    nat_le.comp (nat_mul.comp h h) (nat_mul.comp
      (nat_mul.comp (const 2) (primrec_pow.comp ht (const 2))) (pr_mass hq ht hk hl))
  exact Primrec.ite hh (pr_entry ht hk hl hx hy) ht

end Recursion

#print axioms sampled_floor
#print axioms sampled_contains
#print axioms pr_weight

end K2.Catalogue.Printer
