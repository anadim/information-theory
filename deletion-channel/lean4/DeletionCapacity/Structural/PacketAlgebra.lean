import DeletionCapacity.Structural.InformationBasic
import DeletionCapacity.Structural.SubsequenceMoments
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Abel

/-!
# Signed measures on finite words

Multiplication in the free monoid algebra is *ordered* concatenation with
all equal resulting texts combined. This applies even when the factors
are signed and output lengths are random.
-/

namespace DeletionCapacity.Structural.Packet

open BDCFormal Finset MonoidAlgebra

set_option autoImplicit false
noncomputable section

abbrev Signed := MonoidAlgebra ℝ (FreeMonoid Bool)

def variation (P : Signed) := ∑ w ∈ P.coeff.support, |P.coeff w|

def TV (P Q : Signed) := variation (P-Q) / 2

theorem variation_nonneg (P : Signed) : 0 ≤ variation P :=
  sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem variation_zero : variation 0 = 0 := by simp [variation]

theorem variation_single (w : FreeMonoid Bool) (r : ℝ) :
    variation (single w r) = |r| := by
  change (Finsupp.single w r).sum (fun _ a => |a|) = |r|
  rw [Finsupp.sum_single_index (by simp)]

@[simp] theorem variation_one : variation 1 = 1 := by
  rw [MonoidAlgebra.one_def, variation_single, abs_one]

private theorem partial_le (P : Signed) (s : Finset (FreeMonoid Bool)) :
    ∑ w ∈ s, |P.coeff w| ≤ variation P := by
  classical
  have he : (∑ w ∈ s ∪ P.coeff.support, |P.coeff w|) = variation P := by
    symm
    exact sum_subset subset_union_right (fun w _ hw => by
      rw [Finsupp.notMem_support_iff.mp hw, abs_zero])
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => abs_nonneg _)

theorem variation_sum {α : Type} (s : Finset α) (P : α → Signed) :
    variation (∑ i ∈ s, P i) ≤ ∑ i ∈ s, variation (P i) := by
  let U := (∑ i ∈ s, P i).coeff.support
  calc
    _ ≤ ∑ w ∈ U, ∑ i ∈ s, |(P i).coeff w| := by
      unfold variation
      apply sum_le_sum
      intro w _
      rw [coeff_sum, Finsupp.finsetSum_apply]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => partial_le (P i) U

theorem variation_add (P Q : Signed) : variation (P+Q) ≤ variation P + variation Q := by
  simpa using variation_sum univ (fun b : Bool => if b then P else Q)

theorem variation_smul (a : ℝ) (P : Signed) :
    variation (a • P) ≤ |a| * variation P := by
  let s := (a • P).coeff.support
  change (∑ w ∈ s, |(a • P).coeff w|) ≤ _
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (partial_le P _) (abs_nonneg _)

theorem variation_mul (P Q : Signed) : variation (P*Q) ≤ variation P * variation Q := by
  conv_rhs => unfold variation; rw [sum_mul_sum]
  rw [MonoidAlgebra.mul_def, Finsupp.sum]
  apply (variation_sum ..).trans
  apply sum_le_sum
  intro x _
  rw [Finsupp.sum]
  apply (variation_sum ..).trans
  exact sum_le_sum fun y _ => (variation_single ..).trans_le (abs_mul ..).le

theorem tv_product (P Q R S : Signed) :
    variation ((P-Q)*(R-S)) / 4 ≤ TV P Q * TV R S := by
  unfold TV
  linarith [variation_mul (P-Q) (R-S)]

variable {α β : Type} [Fintype α] [Fintype β]

def encode (P : Law α) (f : α → Word) : Signed :=
  ∑ i, single (FreeMonoid.ofList (f i)) (P.mass i)

def total : Signed →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ ℝ (FreeMonoid Bool) 1

theorem total_encode (P : Law α) (f : α → Word) : total (encode P f) = 1 := by
  simp [encode, total, P.total]

theorem total_eq (P : Signed) : total P = ∑ w ∈ P.coeff.support, P.coeff w := by
  simp [total, MonoidAlgebra.lift_apply, Finsupp.sum]

theorem total_le (P : Signed) : total P ≤ variation P := by
  rw [total_eq]
  exact sum_le_sum fun i _ => le_abs_self (P.coeff i)

theorem variation_encode (P : Law α) (f : α → Word) : variation (encode P f) ≤ 1 := by
  unfold encode
  apply (variation_sum ..).trans
  simpa only [variation_single, abs_of_nonneg (P.nonneg _)] using P.total.le

/-- Unit mass with no cancellation, equivalently a probability table. -/
def IsLaw (P : Signed) : Prop := total P = 1 ∧ variation P ≤ 1

theorem IsLaw.nonneg {P : Signed} (h : IsLaw P) (w : FreeMonoid Bool) : 0 ≤ P.coeff w := by
  by_cases hw : w ∈ P.coeff.support
  · have he : ∑ i ∈ P.coeff.support, (|P.coeff i| - P.coeff i) = 0 := by
      rw [sum_sub_distrib, ← total_eq]
      exact sub_eq_zero.mpr (le_antisymm (h.2.trans h.1.ge) (total_le _))
    exact abs_eq_self.mp (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (le_abs_self (P.coeff i)))).mp he w hw))
  · exact (Finsupp.notMem_support_iff.mp hw).ge

theorem isLaw_encode (P : Law α) (f : α → Word) : IsLaw (encode P f) :=
  ⟨total_encode .., variation_encode ..⟩

theorem IsLaw.mul {P Q : Signed} (h : IsLaw P) (k : IsLaw Q) : IsLaw (P*Q) := by
  refine ⟨by rw [map_mul, h.1, k.1, mul_one], (variation_mul ..).trans ?_⟩
  exact (mul_le_of_le_one_right (variation_nonneg _) k.2).trans h.2

theorem encode_map [DecidableEq β] (P : Law α) (f : α → β) (g : β → Word) :
    encode (P.map f) g = encode P (g ∘ f) := by
  have h (b : β) (r : ℝ) :
      single (FreeMonoid.ofList (g b)) r = singleAddHom (FreeMonoid.ofList (g b)) r := rfl
  simp only [encode, Law.map, h, map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [apply_ite, Function.comp_apply]

theorem encode_pair (P : Law α) (Q : Law β) (f : α → Word) (g : β → Word) :
    encode (Information.pair P Q) (fun z => f z.1 ++ g z.2) = encode P f * encode Q g := by
  simp only [encode, Information.pair, Law.joint, Fintype.sum_prod_type, sum_mul_sum,
    single_mul_single, FreeMonoid.ofList_append]

variable (q : DeletionRate)

def row {n : ℕ} (x : BitWord n) : Signed :=
  encode (deletionChannel n q.d q.pos.le q.lt_one.le x) Subtype.val

theorem row_append {m n : ℕ} (x : BitWord m) (y : BitWord n) :
    row q (Fin.append x y) = row q x * row q y := by
  rw [row, Information.channel_append, encode_map, row, row, ← encode_pair]
  rfl

def emit (x : Word) := row q (listWord x)

theorem emit_fn {n : ℕ} (x : BitWord n) : emit q (List.ofFn x) = row q x := by
  suffices ∀ w : Word, w = List.ofFn x → emit q w = row q x from this _ rfl
  intro w hw
  have he : w.length = n := by simp [hw]
  subst n
  have e : listWord w = x := List.ofFn_injective ((List.ofFn_get w).trans hw)
  rw [emit, e]

theorem emit_append (x y : Word) : emit q (x ++ y) = emit q x * emit q y := by
  induction x using List.ofFnRec with
  | h m a =>
    induction y using List.ofFnRec with
    | h n b => rw [← List.ofFn_fin_append, emit_fn, emit_fn, emit_fn, row_append]

theorem variation_emit (x : Word) : variation (emit q x) ≤ 1 := variation_encode ..

theorem emit_nil : emit q [] = 1 := by
  change encode (deletionChannel 0 q.d q.pos.le q.lt_one.le _) Subtype.val = 1
  rw [deletionChannel_zero, encode, MonoidAlgebra.one_def]
  rw [sum_eq_single (Output.empty 0)]
  · simp [Law.point, Output.empty]
  · intro y _ hy
    simp [Law.point, hy]
  · simp

/-- The actual deletion experiment, extended linearly to signed inputs. -/
def channel : Signed →ₐ[ℝ] Signed :=
  MonoidAlgebra.lift ℝ Signed (FreeMonoid Bool) {
    toFun := fun w => emit q w.toList
    map_one' := emit_nil q
    map_mul' := fun x y => emit_append q x.toList y.toList }

theorem channel_single (w : Word) (r : ℝ) :
    channel q (single (FreeMonoid.ofList w) r) = r • emit q w := by
  rw [channel, MonoidAlgebra.lift_single]
  rfl

theorem variation_channel (P : Signed) : variation (channel q P) ≤ variation P := by
  rw [channel, MonoidAlgebra.lift_apply, Finsupp.sum]
  apply (variation_sum ..).trans
  apply sum_le_sum
  intro w _
  exact (variation_smul ..).trans (mul_le_of_le_one_right (abs_nonneg _) (variation_emit q w.toList))

theorem total_channel (P : Signed) : total (channel q P) = total P := by
  rw [channel, MonoidAlgebra.lift_apply, Finsupp.sum, map_sum, total_eq P]
  apply sum_congr rfl
  intro w _
  change total (_ • emit q w.toList) = _
  rw [map_smul, emit, row, total_encode, smul_eq_mul, mul_one]

theorem IsLaw.channel {P : Signed} (h : IsLaw P) : IsLaw (channel q P) :=
  ⟨(total_channel q _).trans h.1, (variation_channel q _).trans h.2⟩

theorem tv_channel (P Q : Signed) : TV (channel q P) (channel q Q) ≤ TV P Q := by
  rw [TV, TV, ← map_sub]
  exact div_le_div_of_nonneg_right (variation_channel q _) (by norm_num)

theorem channel_encode (P : Law α) (f : α → Word) :
    channel q (encode P f) = ∑ i, P.mass i • emit q (f i) := by
  simp only [encode, map_sum, channel_single]

structure Cell where
  high : Signed
  low : Signed
  connector : Signed
  contractive : variation connector ≤ 1

def Cell.thin (c : Cell) : Cell where
  high := channel q c.high
  low := channel q c.low
  connector := channel q c.connector
  contractive := (variation_channel q _).trans c.contractive

def Cell.factor (c : Cell) : Signed := (1/2 : ℝ) • ((c.high - c.low)*c.connector)

theorem Cell.variation_factor (c : Cell) : variation c.factor ≤ TV c.high c.low := by
  unfold factor TV
  have h := (variation_mul (c.high-c.low) c.connector).trans
    (mul_le_of_le_one_right (variation_nonneg _) c.contractive)
  have hs := variation_smul (1/2) ((c.high-c.low)*c.connector)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hs
  linarith

/-- Unnormalized parity classes for independent fair signs. False is the
even number of lows. For a nonempty design the conditional laws use twice
these weights. -/
def parity : List Cell → Bool → Signed
  | [], b => if b then 0 else 1
  | c :: cs, b => (1/2 : ℝ) •
    (c.high*c.connector*parity cs b + c.low*c.connector*parity cs (!b))

theorem channel_parity (cs : List Cell) (b : Bool) :
    channel q (parity cs b) = parity (cs.map (Cell.thin q)) b := by
  induction cs generalizing b with
  | nil => cases b <;> simp [parity]
  | cons c cs ih => simp only [parity, map_smul, map_add, map_mul, ih, List.map_cons, Cell.thin]

theorem parity_isLaw {cs : List Cell} (hne : cs ≠ [])
    (h : ∀ c ∈ cs, IsLaw c.high ∧ IsLaw c.low ∧ IsLaw c.connector) (b : Bool) :
    IsLaw ((2 : ℝ) • parity cs b) := by
  induction cs generalizing b with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨hh, hl, hc⟩ := h c (List.mem_cons_self ..)
    rw [parity, smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul]
    by_cases he : cs = []
    · subst cs
      cases b
      · simpa [parity] using hh.mul hc
      · simpa [parity] using hl.mul hc
    have hk (b : Bool) : total (parity cs b) = 1/2 ∧ variation (parity cs b) ≤ 1/2 := by
      have hs := ih he (fun d hd => h d (List.mem_cons_of_mem _ hd)) b
      have ht := hs.1
      rw [map_smul, smul_eq_mul] at ht
      have hv : variation (parity cs b) ≤ |(1:ℝ)/2| * variation ((2:ℝ) • parity cs b) := by
        simpa only [smul_smul, show (1:ℝ)/2 * 2 = 1 by norm_num, one_smul] using
          variation_smul (1/2) ((2:ℝ) • parity cs b)
      refine ⟨by linarith, hv.trans ?_⟩
      simpa using mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 1/2)
    have hu (P : Signed) (hp : IsLaw P) (a : Bool) :
        variation (P * parity cs a) ≤ 1/2 :=
      (variation_mul ..).trans ((mul_le_of_le_one_left (variation_nonneg _) hp.2).trans (hk a).2)
    refine ⟨?_, (variation_add ..).trans ?_⟩
    · rw [map_add, map_mul, map_mul _ (c.low*c.connector), (hh.mul hc).1, (hl.mul hc).1,
        (hk b).1, (hk (!b)).1]
      norm_num
    · linarith only [hu _ (hh.mul hc) b, hu _ (hl.mul hc) (!b)]

theorem parity_difference (cs : List Cell) :
    parity cs false - parity cs true = (cs.map Cell.factor).prod := by
  induction cs with
  | nil => simp [parity]
  | cons c cs ih =>
    simp only [parity, Bool.not_false, Bool.not_true, List.map_cons, List.prod_cons, ← ih,
      Cell.factor, smul_mul_assoc, sub_mul, mul_sub, smul_sub, smul_add]
    abel

private theorem factors_le (cs : List Cell) :
    variation (cs.map Cell.factor).prod ≤ (cs.map fun c => TV c.high c.low).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (variation_mul ..).trans (mul_le_mul c.variation_factor ih (variation_nonneg _)
      (div_nonneg (variation_nonneg _) (by norm_num)))

theorem parity_tv (cs : List Cell) (L R : Signed) (hl : variation L ≤ 1) (hr : variation R ≤ 1) :
    TV (L*((2:ℝ) • parity cs false)*R) (L*((2:ℝ) • parity cs true)*R) ≤
      (cs.map fun c => TV c.high c.low).prod := by
  rw [TV, ← sub_mul, ← mul_sub, ← smul_sub, parity_difference]
  let P := (cs.map Cell.factor).prod
  have h₁ := (variation_mul L ((2:ℝ) • P)).trans
    (mul_le_of_le_one_left (variation_nonneg _) hl)
  have h₂ := (variation_mul (L*((2:ℝ) • P)) R).trans
    (mul_le_of_le_one_right (variation_nonneg _) hr)
  have h₃ := variation_smul 2 P
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₃
  exact le_trans (by linarith only [h₁, h₂, h₃]) (factors_le cs)

theorem parity_tv_channel (cs : List Cell) (L R : Signed)
    (hl : variation L ≤ 1) (hr : variation R ≤ 1) :
    TV (channel q (L*((2:ℝ) • parity cs false)*R))
        (channel q (L*((2:ℝ) • parity cs true)*R)) ≤
      (cs.map fun c => TV (channel q c.high) (channel q c.low)).prod := by
  simp only [map_mul, map_smul, channel_parity]
  simpa only [List.map_map, Function.comp_def, Cell.thin] using
    parity_tv (cs.map (Cell.thin q)) _ _ ((variation_channel q L).trans hl)
      ((variation_channel q R).trans hr)

end
end DeletionCapacity.Structural.Packet
