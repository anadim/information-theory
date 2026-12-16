import DeletionCapacity.Operational.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.List.FinRange

/-!
# Finite information at a raw cut

The channel is the mask pushforward, with no split count at the receiver.
`blockMax` and `infoRate` are in bits. The operational converse is separate
from the purely information-theoretic sandwich.
-/

namespace DeletionCapacity.Structural.Information

open BDCFormal Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

def pair (P : Law α) (Q : Law β) := P.joint fun _ => Q

private theorem entropy_pair (P : Law α) (Q : Law β) :
    (pair P Q).entropy = P.entropy + Q.entropy := by
  rw [pair, Law.entropy_joint, ← sum_mul, P.total, one_mul]

private theorem pair_fst [DecidableEq α] (P : Law α) (Q : Law β) :
    (pair P Q).map Prod.fst = P := by
  ext a
  simp only [pair, Law.map, Law.joint, Fintype.sum_prod_type]
  rw [sum_comm]
  simp [← mul_sum, Q.total]

private theorem pair_snd [DecidableEq β] (P : Law α) (Q : Law β) :
    (pair P Q).map Prod.snd = Q := by
  rw [pair, Law.map_joint_snd, Law.mix_const]

private theorem pair_map [DecidableEq γ] [DecidableEq δ]
    (P : Law α) (Q : Law β) (f : α → γ) (g : β → δ) :
    pair (P.map f) (Q.map g) = (pair P Q).map (fun z => (f z.1, g z.2)) := by
  ext z
  rcases z with ⟨c, e⟩
  simp only [pair, Law.map, Law.joint, Fintype.sum_prod_type, sum_mul_sum, Prod.mk.injEq]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : f a = c <;> by_cases k : g b = e <;> simp [h, k]

theorem entropy_card (P : Law α) :
    P.entropy ≤ Real.log (Fintype.card α) := by
  have hc : 0 < Fintype.card α := by
    by_contra! h
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa using P.total
  have hcr : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hc
  let U : Law α := {
    mass := fun _ => (Fintype.card α : ℝ)⁻¹
    nonneg := fun _ => by positivity
    total := by simp [hcr.ne'] }
  apply (P.entropy_le_crossEntropy U (fun a => inv_pos.mpr hcr)).trans_eq
  simp [Law.crossEntropy, U, ← sum_mul, P.total]

theorem entropy_split [DecidableEq α] [DecidableEq β] (P : Law (α × β)) :
    P.entropy ≤ (P.map Prod.fst).entropy + (P.map Prod.snd).entropy := by
  let U := P.map Prod.fst
  let V := P.map Prod.snd
  have step (z : α × β) :
      P.mass z - (pair U V).mass z ≤
        P.mass z * Real.log (P.mass z) - P.mass z * Real.log (U.mass z.1) -
          P.mass z * Real.log (V.mass z.2) := by
    by_cases hz : P.mass z = 0
    · simpa [hz] using (pair U V).nonneg z
    have hp := lt_of_le_of_ne (P.nonneg z) (Ne.symm hz)
    have hu : 0 < U.mass z.1 := hp.trans_le (P.map_mass_ge Prod.fst z)
    have hv : 0 < V.mass z.2 := hp.trans_le (P.map_mass_ge Prod.snd z)
    have h := Law.gibbs_term _ _ hp.le (mul_pos hu hv)
    rw [Real.log_mul hu.ne' hv.ne'] at h
    exact h.trans_eq (by ring)
  have h := sum_le_sum (s := univ) (fun z _ => step z)
  simp only [sum_sub_distrib, Law.total] at h
  unfold Law.entropy
  rw [Law.map_expectation P Prod.fst (fun a => Real.log (U.mass a)),
    Law.map_expectation P Prod.snd (fun b => Real.log (V.mass b))]
  linarith

private theorem restore [DecidableEq β] [DecidableEq γ] (P : Law α) (f : α → β) (g : α → γ)
    (hi : Function.Injective (fun x => (f x, g x))) :
    P.entropy ≤ (P.map f).entropy + Real.log (Fintype.card γ) := by
  have h := entropy_split (P.map fun x => (f x, g x))
  rw [Law.entropy_map_injective _ _ hi, Law.map_comp, Law.map_comp] at h
  exact h.trans (add_le_add le_rfl (entropy_card _))

private theorem information_prior [DecidableEq β] (P : Law α) (f : α → β) (K : β → Law γ) :
    mutualInformation (P.map f) K = mutualInformation P (fun x => K (f x)) := by
  rw [mutualInformation, Law.mix_map, Law.map_expectation P f (fun x => (K x).entropy)]
  rfl

private theorem information_map [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ) :
    mutualInformation P (fun a => (K a).map f) ≤ mutualInformation P K := by
  let Q := P.mix K
  have h (a : α) : P.mass a * ((K a).map f).divergence (Q.map f) ≤
      P.mass a * (K a).divergence Q := by
    by_cases ha : P.mass a = 0
    · simp [ha]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg a)
    apply Law.divergence_map_le
    intro b hb
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun x _ => mul_nonneg (P.nonneg x) ((K x).nonneg b))).mp hb a (mem_univ a))).resolve_left ha
  have e (R : Law β) : R.divergence R = 0 := by simp [Law.divergence]
  have e' (R : Law γ) : R.divergence R = 0 := by simp [Law.divergence]
  have bound := sum_le_sum (s := univ) (fun a _ => h a)
  unfold Q at bound
  rwa [dual_identity, dual_identity, Law.map_mix, e, e', add_zero, add_zero] at bound

private theorem gap_pair (P : Law α)
    (K : α → Law β) (L : α → Law γ) :
    mutualInformation P (fun x => pair (K x) (L x)) -
      (mutualInformation P K + mutualInformation P L) =
    (P.mix (fun x => pair (K x) (L x))).entropy -
      ((P.mix K).entropy + (P.mix L).entropy) := by
  simp only [mutualInformation, entropy_pair, mul_add, sum_add_distrib]
  ring

private theorem information_pair_le [DecidableEq β] [DecidableEq γ] (P : Law α)
    (K : α → Law β) (L : α → Law γ) :
    mutualInformation P (fun x => pair (K x) (L x)) ≤
      mutualInformation P K + mutualInformation P L := by
  rw [← sub_nonpos, gap_pair, sub_nonpos]
  simpa only [Law.map_mix, pair_fst, pair_snd] using
    entropy_split (P.mix (fun x => pair (K x) (L x)))

private theorem independent [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : Law α) (Q : Law β) (K : α → Law γ) (L : β → Law δ) :
    mutualInformation (pair P Q) (fun x => pair (K x.1) (L x.2)) =
    mutualInformation P K + mutualInformation Q L := by
  have h : (pair P Q).mix (fun x => pair (K x.1) (L x.2)) = pair (P.mix K) (Q.mix L) := by
    ext z
    simp only [pair, Law.mix, Law.joint, Fintype.sum_prod_type, sum_mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have hs := gap_pair (pair P Q) (fun x => K x.1) (fun x => L x.2)
  rw [h, entropy_pair, ← Law.mix_map _ Prod.fst K, ← Law.mix_map _ Prod.snd L,
    ← information_prior _ Prod.fst K, ← information_prior _ Prod.snd L,
    pair_fst, pair_snd, sub_self] at hs
  exact sub_eq_zero.mp hs

variable {m n : ℕ}

def join (p : Output m × Output n) : Output (m + n) :=
  ⟨p.1.val ++ p.2.val, by rw [List.length_append]; exact Nat.add_le_add p.1.property p.2.property⟩

def count (p : Output m × Output n) : Fin (m+1) := ⟨p.1.val.length, Nat.lt_succ_of_le p.1.property⟩

theorem join_count_injective :
    Function.Injective (fun p : Output m × Output n => (join p, count p)) := by
  intro a b h
  obtain ⟨hu, hv⟩ := Prod.mk.inj h
  have hw : a.1.val ++ a.2.val = b.1.val ++ b.2.val := congrArg Subtype.val hu
  obtain ⟨hl, hr⟩ := List.append_inj hw (congrArg Fin.val hv)
  exact Prod.ext (Subtype.ext hl) (Subtype.ext hr)

private theorem delete_append (x e : BitWord m) (y f : BitWord n) :
    delete (Fin.append x y) (Fin.append e f) = join (delete x e, delete y f) := by
  apply Subtype.ext
  simp only [delete, join]
  rw [← List.ofFn_id (m+n), List.ofFn_add]
  simp only [List.ofFn_eq_map, id_eq, List.filter_append, List.map_append,
    List.filter_map, List.map_map, Function.comp_def, Fin.append_left', Fin.append_right]

variable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)

private theorem mask_append (m n : ℕ) :
    maskLaw (m+n) d hd hd1 =
      (pair (maskLaw m d hd hd1) (maskLaw n d hd hd1)).map
        (fun p => Fin.append p.1 p.2) := by
  have hi : Function.Injective (fun p : BitWord m × BitWord n => Fin.append p.1 p.2) := by
    intro a b h
    apply Prod.ext
    · funext i; simpa using congrFun h (Fin.castAdd n i)
    · funext i; simpa using congrFun h (Fin.natAdd m i)
  ext e
  let p : BitWord m × BitWord n := (fun i => e (Fin.castAdd n i), fun i => e (Fin.natAdd m i))
  have he : Fin.append p.1 p.2 = e := Fin.append_castAdd_natAdd
  have hm := Law.map_mass_injective (pair (maskLaw m d hd hd1) (maskLaw n d hd hd1)) _ hi p
  rw [he] at hm
  rw [hm]
  exact Fin.prod_univ_add (fun i => if e i then 1-d else d)

theorem channel_append (x : BitWord m) (y : BitWord n) :
    deletionChannel (m+n) d hd hd1 (Fin.append x y) =
      (pair (deletionChannel m d hd hd1 x) (deletionChannel n d hd hd1 y)).map join := by
  rw [deletionChannel, mask_append, Law.map_comp, deletionChannel, deletionChannel,
    pair_map, Law.map_comp]
  simp only [Function.comp_def, delete_append]

def blockMax (n : ℕ) := sSup (Set.range (deletionInformation n d hd hd1))

theorem le_blockMax (P : Law (BitWord n)) : deletionInformation n d hd hd1 P ≤
    blockMax d hd hd1 n := by
  apply le_csSup _ (Set.mem_range_self P)
  refine ⟨Real.log (Fintype.card (Output n)) / Real.log 2, ?_⟩
  rintro _ ⟨Q, rfl⟩
  apply (div_le_div_iff_of_pos_right log_two).mpr
  exact (sub_le_self _ (sum_nonneg fun x _ =>
    mul_nonneg (Q.nonneg x) (Law.entropy_nonneg _))).trans (entropy_card _)

private theorem block_nonneg (n : ℕ) : 0 ≤ blockMax d hd hd1 n := by
  have h := le_blockMax d hd hd1 (Law.point (fun _ : Fin n => false))
  rw [deletionInformation, mutualInformation, Law.mix_point] at h
  simpa [Law.point] using h

theorem block_le {a : ℝ} (h : ∀ P, deletionInformation n d hd hd1 P ≤ a) :
    blockMax d hd hd1 n ≤ a := by
  apply csSup_le ⟨_, Set.mem_range_self (Law.point (fun _ : Fin n => false))⟩
  rintro _ ⟨P, rfl⟩
  exact h P

def front (m n : ℕ) (x : BitWord (m+n)) (i : Fin m) := x (Fin.castAdd n i)

def back (m n : ℕ) (x : BitWord (m+n)) (i : Fin n) := x (Fin.natAdd m i)

theorem split_le (P : Law (BitWord (m+n))) :
    deletionInformation (m+n) d hd hd1 P ≤
      deletionInformation m d hd hd1 (P.map (front m n)) +
      deletionInformation n d hd hd1 (P.map (back m n)) := by
  let f := front m n
  let g := back m n
  let K (x : BitWord (m+n)) := deletionChannel m d hd hd1 (f x)
  let L (x : BitWord (m+n)) := deletionChannel n d hd hd1 (g x)
  have hw : deletionChannel (m+n) d hd hd1 = fun x => (pair (K x) (L x)).map join := by
    funext x
    exact (congrArg (deletionChannel (m+n) d hd hd1)
      (show Fin.append (f x) (g x) = x from Fin.append_castAdd_natAdd)).symm.trans
      (channel_append d hd hd1 (f x) (g x))
  unfold deletionInformation
  rw [hw, ← add_div, div_le_div_iff_of_pos_right log_two, information_prior, information_prior]
  exact (information_map P (fun x => pair (K x) (L x)) join).trans (information_pair_le P K L)

theorem subadditive : Subadditive (blockMax d hd hd1) := by
  intro m n
  apply block_le
  intro P
  exact (split_le d hd hd1 P).trans (add_le_add (le_blockMax ..) (le_blockMax ..))

def fee (x : ℝ) := Real.log (1+x) / Real.log 2

theorem joined_lower (P : Law (BitWord m)) (Q : Law (BitWord n)) :
    deletionInformation m d hd hd1 P + deletionInformation n d hd hd1 Q - fee m ≤
      deletionInformation (m+n) d hd hd1 ((pair P Q).map (fun z => Fin.append z.1 z.2)) := by
  let R := pair P Q
  let W (x : BitWord m × BitWord n) :=
    pair (deletionChannel m d hd hd1 x.1) (deletionChannel n d hd hd1 x.2)
  have h := restore (R.mix W) join count join_count_injective
  rw [Law.map_mix, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ)] at h
  have hc : (∑ x, R.mass x * ((W x).map join).entropy) ≤ ∑ x, R.mass x * (W x).entropy :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((W x).entropy_map_le join) (R.nonneg _)
  unfold deletionInformation fee
  rw [← add_div, ← sub_div, div_le_div_iff_of_pos_right log_two, ← independent,
    information_prior]
  simp only [channel_append]
  change mutualInformation R W - _ ≤ mutualInformation R (fun x => (W x).map join)
  unfold mutualInformation
  linarith

theorem count_charge (m n : ℕ) :
    blockMax d hd hd1 m + blockMax d hd hd1 n - fee m ≤ blockMax d hd hd1 (m+n) := by
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le]
  apply block_le
  intro P
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply block_le
  intro Q
  rw [le_sub_iff_add_le, add_comm, ← sub_le_iff_le_add]
  exact (joined_lower d hd hd1 P Q).trans (le_blockMax ..)

def infoRate := (subadditive d hd hd1).lim

private theorem bounded : BddBelow (Set.range (fun n => blockMax d hd hd1 n / n)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (block_nonneg d hd hd1 n) (Nat.cast_nonneg _)

theorem converges :
    Tendsto (fun n => blockMax d hd hd1 n / n) atTop (𝓝 (infoRate d hd hd1)) :=
  (subadditive d hd hd1).tendsto_lim (bounded d hd hd1)

theorem sandwich (hn : 0 < n) :
    n * infoRate d hd hd1 ≤ blockMax d hd hd1 n ∧
      blockMax d hd hd1 n ≤ n * infoRate d hd hd1 + fee n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rw [mul_comm, ← le_div_iff₀ hn']
    exact (subadditive d hd hd1).lim_le_div (bounded d hd hd1) hn.ne'
  have step (k : ℕ) :
      k * (blockMax d hd hd1 n - fee n) ≤ blockMax d hd hd1 (n*k) := by
    induction k with
    | zero => simpa using block_nonneg d hd hd1 0
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm (n*k) n, Nat.cast_succ]
      linarith [count_charge d hd hd1 n (n*k)]
  have ht : Tendsto (fun k : ℕ => n*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hn) tendsto_id
  rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hn']
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((converges d hd hd1).comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [div_le_div_iff₀ hn' (mul_pos hn' hk')]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (step k) hn'.le)

private theorem divergence_cap (P Q : Law α) {p : ℝ} (hp : 0 < p)
    (h : ∀ a, p * P.mass a ≤ Q.mass a) : P.divergence Q ≤ -Real.log p := by
  calc
    _ ≤ ∑ a, P.mass a * -Real.log p := by
      apply sum_le_sum
      intro a _
      by_cases ha : P.mass a = 0
      · simp [ha]
      have hl := Real.log_le_log (mul_pos hp (lt_of_le_of_ne (P.nonneg a) (Ne.symm ha))) (h a)
      rw [Real.log_mul hp.ne' ha] at hl
      exact mul_le_mul_of_nonneg_left (by linarith) (P.nonneg _)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

private theorem fano (code : BlockCode n) (hn : 0 < n) :
    (1 - code.error d hd hd1) * code.rate ≤ blockMax d hd hd1 n / n + 2 / (n : ℝ) := by
  let M := code.messages
  let P := uniformMessages M code.messages_pos
  let K (i : Fin M) := deletionChannel n d hd hd1 (code.encode i)
  let R := P.mix K
  have hcard : (0 : ℝ) < Fintype.card (Output n) := by
    have : Nonempty (Output n) := ⟨⟨[], Nat.zero_le n⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let U : Law (Output n) := {
    mass := fun _ => (Fintype.card (Output n) : ℝ)⁻¹
    nonneg := fun _ => by positivity
    total := by simp [hcard.ne'] }
  let Q := R.blend U (1/2) (by norm_num) (by norm_num)
  have hQ (y) : 0 < Q.mass y := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (R.nonneg _))
      (mul_pos (by norm_num) (inv_pos.mpr hcard))
  have hf := decoder_converse code.messages_pos K code.decode Q hQ
  have hdv : R.divergence Q ≤ Real.log 2 := by
    simpa [one_div] using divergence_cap R Q (p := 1/2) (by norm_num) (fun a =>
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (U.nonneg a)))
  have he : (∑ i, (K i).divergence Q) / (M : ℝ) = mutualInformation P K + R.divergence Q := by
    rw [show R = P.mix K from rfl, ← dual_identity]
    simp only [P, uniformMessages, ← mul_sum]
    ring
  change (1 - code.error d hd hd1) * Real.log M ≤ (∑ i, (K i).divergence Q) / M + Real.log 2 at hf
  rw [he] at hf
  have hb := le_blockMax d hd hd1 (P.map code.encode)
  rw [deletionInformation, information_prior, div_le_iff₀ log_two] at hb
  change mutualInformation P K ≤ _ at hb
  unfold BlockCode.rate
  rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn),
    ← mul_div_assoc, div_le_iff₀ log_two]
  change (1 - code.error d hd hd1) * Real.log M ≤ _
  linarith

theorem operational_le_infoRate : operationalCapacity d hd hd1 ≤ infoRate d hd hd1 := by
  apply csSup_le ⟨0, zero_achievable d hd hd1⟩
  rintro R ⟨_, codes, herr, hrate⟩
  have hl : Tendsto (fun n => (1 - (codes n).error d hd hd1) * (codes n).rate)
      atTop (𝓝 R) := by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul hrate
  have hr : Tendsto (fun n => blockMax d hd hd1 n / n + 2 / (n : ℝ))
      atTop (𝓝 (infoRate d hd hd1)) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero, add_zero] using (converges d hd hd1).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop 0] with n hn using fano d hd hd1 (codes n) hn

theorem operational_block_converse (hn : 0 < n) :
    n * operationalCapacity d hd hd1 ≤ blockMax d hd hd1 n :=
  (mul_le_mul_of_nonneg_left (operational_le_infoRate d hd hd1) (Nat.cast_nonneg _)).trans
    (sandwich d hd hd1 hn).1

private theorem component_cost (P Q : Law α) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ a, p * P.mass a ≤ Q.mass a) :
    p * P.divergence Q ≤ p * Real.log p⁻¹ := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he]
  rw [Real.log_inv]
  exact mul_le_mul_of_nonneg_left (divergence_cap _ _ hp h) hp.le

/-- Exposing a binary flag costs at most its entropy, even when one
branch has zero probability or lacks full support. Units here are nats. -/
theorem binary_flag (P Q : Law α) (K : α → Law β) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mutualInformation (P.blend Q p hp hp') K ≤
      p * mutualInformation P K + (1-p) * mutualInformation Q K + Real.binEntropy p := by
  let S := (P.mix K).blend (Q.mix K) p hp hp'
  have h₁ := component_cost (P.mix K) S hp (fun a =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp') ((Q.mix K).nonneg a)))
  have h₂ := component_cost (Q.mix K) S (sub_nonneg.mpr hp') (fun a =>
    le_add_of_nonneg_left (mul_nonneg hp ((P.mix K).nonneg a)))
  have h₃ := Law.blend_divergence_identity (P.mix K) (Q.mix K) p hp hp'
  have he : (∑ a, (P.blend Q p hp hp').mass a * (K a).entropy) =
      p * (∑ a, P.mass a * (K a).entropy) + (1-p) * (∑ a, Q.mass a * (K a).entropy) := by
    simp only [Law.blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  unfold S at h₁ h₂
  unfold mutualInformation Real.binEntropy
  rw [Law.mix_blend, he]
  linarith

theorem split_dominated (P Q : Law α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ a, p * P.mass a ≤ Q.mass a) : ∃ R, Q = P.blend R p hp hp' := by
  rcases hp'.eq_or_lt with he | hl
  · subst p
    have hs : ∑ a, (Q.mass a - 1 * P.mass a) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, Q.total, P.total, mul_one, sub_self]
    refine ⟨Q, Law.ext_mass _ _ (fun a => ?_)⟩
    have ha := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun a _ => sub_nonneg.mpr (h a))).mp hs a (mem_univ a))
    simpa [Law.blend] using ha
  have hr := sub_pos.mpr hl
  let R : Law α := {
    mass := fun a => (Q.mass a - p * P.mass a) * (1-p)⁻¹
    nonneg := fun a => mul_nonneg (sub_nonneg.mpr (h a)) (inv_nonneg.mpr hr.le)
    total := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, Q.total, P.total, mul_one, mul_inv_cancel₀ hr.ne'] }
  refine ⟨R, Law.ext_mass _ _ (fun a => ?_)⟩
  simp only [Law.blend, R]
  field_simp
  ring

def flagBits (p : ℝ) := Real.binEntropy p / Real.log 2

/-- The single-block bound has a larger count penalty than the result
obtained by coalescing consecutive unflagged blocks. -/
theorem rare_single (P Q : Law (BitWord n)) (hn : 0 < n) {p Δ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (h : ∀ a, p * P.mass a ≤ Q.mass a)
    (hr : n * (infoRate d hd hd1 - Δ) ≤ deletionInformation n d hd hd1 Q) :
    n * infoRate d hd hd1 - n * Δ / p - flagBits p / p - (1-p) * fee n / p ≤
      deletionInformation n d hd hd1 P := by
  obtain ⟨R, rfl⟩ := split_dominated P Q hp.le hp' h
  have he := div_le_div_of_nonneg_right (binary_flag P R (deletionChannel n d hd hd1) hp.le hp')
    log_two.le
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc] at he
  have hR := mul_le_mul_of_nonneg_left
    ((le_blockMax d hd hd1 R).trans (sandwich d hd hd1 hn).2) (sub_nonneg.mpr hp')
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne']
  unfold flagBits deletionInformation at *
  linarith

private theorem fee_tangent {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    fee x ≤ fee a + (x - a) * ((1+a)*Real.log 2)⁻¹ := by
  have h₁ : 0 < 1+x := by positivity
  have h₂ : 0 < 1+a := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h
  have he : (1+x) / (1+a) - 1 = (x-a) / (1+a) := by field_simp; ring
  rw [he] at h
  rw [fee, fee, ← div_eq_mul_inv, ← div_div, ← add_div, div_le_div_iff_of_pos_right log_two]
  linarith

/-- Expected counts of gaps of length `k`, including both end gaps.
The finite split bound in the last conjunct is a premise, not a coding
or independence assumption silently attached to a stationary law. -/
def GapCharge (n : ℕ) (C Δ p I : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ (s : Finset ℕ) (w : ℕ → ℝ),
    (∀ k ∈ s, 0 ≤ w k) ∧ (∑ k ∈ s, w k) = b*p + 1 ∧
    (∑ k ∈ s, w k * (k : ℝ)) = (b : ℝ)*n*(1-p) ∧
    (b : ℝ)*n*(C-Δ) ≤ b*flagBits p + b*p*I + ∑ k ∈ s, w k * (k*C + fee k)

/-- The sharp rare-input debit from the finite flag ledger. A tangent
at the limiting mean gap avoids a separate convergence argument. -/
theorem rare_flag_of_gap_charge {p C Δ I : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h : GapCharge n C Δ p I) :
    n*C - n*Δ/p - flagBits p/p - fee (n*(1-p)/p) ≤ I := by
  let a := n*(1-p)/p
  let D := ((1+a)*Real.log 2)⁻¹
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp')) hp.le
  have hD : 0 ≤ D := inv_nonneg.mpr (mul_nonneg (by positivity) log_two.le)
  let gap := p * (n*C - I - fee a) - n*Δ - flagBits p
  have bound (b : ℕ) (hb : 0 < b) : b * gap ≤ fee a := by
    obtain ⟨s, w, hw, hw₁, hw₂, hc⟩ := h b hb
    have he (k : ℕ) (hk : k ∈ s) : w k * (k*C + fee k) ≤
        w k * k * C + w k * fee a + w k * k * D - w k * (a*D) := by
      have ht := fee_tangent ha (Nat.cast_nonneg k)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (hw k hk)).trans_eq
        (by unfold D; ring)
    have hu := sum_le_sum he
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
      ← sum_mul, ← sum_mul, hw₁, hw₂] at hu
    have hb' : (b : ℝ)*n*(1-p) = (b : ℝ)*p*a := by
      unfold a
      field_simp
    rw [hb'] at hu
    unfold gap
    linarith only [hu, hc, mul_nonneg ha hD, congrArg (· * C) hb']
  by_contra! hlo
  have hpos : 0 < gap := by
    have hm := mul_lt_mul_of_pos_left hlo hp
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne'] at hm
    unfold gap a
    linarith
  obtain ⟨b, hb⟩ := exists_nat_gt (max 0 (fee a / gap))
  exact ((div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hb)).not_ge
    (bound b (Nat.cast_pos.mp ((le_max_left _ _).trans_lt hb)))

end
end DeletionCapacity.Structural.Information
