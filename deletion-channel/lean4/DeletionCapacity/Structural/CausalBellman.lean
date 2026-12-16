import DeletionCapacity.Structural.WindowHierarchy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Unfolded causal windows

The entropy (occupation measure) formulation uses the raw edge `b :: w`
and a conditional law of the exterior register at its right end. No
independence between that register and the action `b` is imposed. Only
the coins on the edge itself must be fresh. Entropies are in nats until
the final objective is divided by `log 2`.
-/

namespace DeletionCapacity.Structural.CausalBellman

open BDCFormal Information Finset Filter Topology Trace Real WindowHierarchy

set_option autoImplicit false
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {q : DeletionRate} {μ : StationaryLaw} {i j k L n : ℕ}

private def condH [DecidableEq β] (f : α → β) (P : Law α) :=
  P.entropy - (P.map f).entropy

private theorem concave [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ) :
    (∑ x, P.mass x * condH f (K x)) ≤ condH f (P.mix K) := by
  have h (x : α) : P.mass x * ((K x).map f).divergence ((P.mix K).map f) ≤
      P.mass x * (K x).divergence (P.mix K) := by
    by_cases hx : P.mass x = 0
    · simp [hx]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
    apply Law.divergence_map_le
    intro y hy
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg y))).mp hy x (mem_univ x))).resolve_left hx
  have e {δ : Type} [Fintype δ] (R : Law δ) : R.divergence R = 0 := by simp [Law.divergence]
  have ht := sum_le_sum (s := univ) (fun x _ => h x)
  rw [dual_identity, dual_identity, Law.map_mix, e, e, mutualInformation, mutualInformation] at ht
  simp only [condH, mul_sub, sum_sub_distrib, Law.map_mix]
  linarith only [ht]

private theorem entropy_upper (P Q : Law α) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (P.blend Q p hp hp').entropy ≤ p*P.entropy + (1-p)*Q.entropy + binEntropy p := by
  classical
  have iden (T : Law α) : mutualInformation T (fun x => Law.point x) = T.entropy := by
    have h : T.mix (fun x => Law.point x) = T := by ext x; simp [Law.mix, Law.point]
    rw [mutualInformation, h]
    simp [Law.entropy, Law.point, ite_mul]
  simpa only [iden] using binary_flag P Q (fun x => Law.point x) hp hp'

private theorem change_bound [DecidableEq β] (f : α → β) {P Q G : Law α}
    {p M : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : Dom p G P) (hQ : Dom p G Q)
    (hM : ∀ R : Law α, Dom (1-p) R P → condH f R ≤ M) :
    condH f P ≤ condH f Q + (1-p)*M + binEntropy p := by
  obtain ⟨R,rfl⟩ := split_dominated G P hp hp' hP
  obtain ⟨S,rfl⟩ := split_dominated G Q hp hp' hQ
  have hr := hM R fun x => le_add_of_nonneg_left (mul_nonneg hp (G.nonneg _))
  have hlo : p * condH f G ≤ condH f (G.blend S p hp hp') := by
    have hb : (survivalBitLaw p hp hp').mix (fun b => if b then S else G) = G.blend S p hp hp' :=
      by ext x; simp [Law.mix, survivalBitLaw, Law.blend, add_comm]
    have ht := concave (survivalBitLaw p hp hp') (fun b => if b then S else G) f
    rw [hb] at ht
    have hs : 0 ≤ condH f S := S.deterministic_conditional_entropy_nonneg f
    simpa [survivalBitLaw, add_comm] using
      (show p * condH f G ≤ (1-p)*condH f S + p*condH f G from
        le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp') hs)).trans
        (by simpa [survivalBitLaw, add_comm] using ht :
          (1-p)*condH f S + p*condH f G ≤ condH f (G.blend S p hp hp'))
  unfold condH at *
  rw [Law.map_blend]
  linarith only [hlo, entropy_upper G R hp hp', Law.entropy_blend (G.map f) (R.map f) p hp hp',
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp')]

private theorem dom_map [DecidableEq β] {P Q : Law α} {p : ℝ} (h : Dom p P Q) (f : α → β) :
    Dom p (P.map f) (Q.map f) := by
  intro y
  rw [Law.map, Law.map, mul_sum]
  apply sum_le_sum
  intro x _
  split <;> simp [h x]

def push (b : Bool) (t : BitWord k) : BitWord k := pad k (b :: List.ofFn t)

def coin (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) :=
  T.blend (T.map (push b)) q.d q.pos.le q.lt_one.le

private def tag (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) :=
  (T.map (Prod.mk false)).blend ((T.map (push b)).map (Prod.mk true)) q.d q.pos.le q.lt_one.le

def mask (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) := condH Prod.snd (tag q b T)

private theorem tag_forget (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) :
    (tag q b T).map Prod.snd = coin q b T := by
  rw [tag, Law.map_blend, Law.map_comp, Law.map_comp]
  simp only [show (Prod.snd ∘ Prod.mk false : BitWord k → BitWord k) = id from rfl,
    show (Prod.snd ∘ Prod.mk true : BitWord k → BitWord k) = id from rfl, Law.map_id, coin]

private theorem mask_eq (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) :
    mask q b T = binEntropy q.s + q.d*T.entropy + q.s*(T.map (push b)).entropy -
      (coin q b T).entropy := by
  rw [mask, condH, tag_forget, tag, Restart.disjoint_entropy,
    Law.entropy_map_injective _ _ (Prod.mk_right_injective _),
    Law.entropy_map_injective _ _ (Prod.mk_right_injective _)]
  rintro ⟨a,t⟩
  cases a <;> simp [Law.map]

private theorem mask_le (q : DeletionRate) (b : Bool) (T : Law (BitWord k)) :
    mask q b T ≤ binEntropy q.s := by
  rw [mask_eq, coin]
  unfold DeletionRate.s
  linarith only [T.entropy_blend (T.map (push b)) q.d q.pos.le q.lt_one.le]

private theorem mask_mix (q : DeletionRate) (b : Bool) (P : Law α) (T : α → Law (BitWord k)) :
    (∑ x, P.mass x * mask q b (T x)) ≤ mask q b (P.mix T) := by
  simpa only [mask, tag, Law.map_mix, Law.blend_mix] using
    concave P (fun x => tag q b (T x)) Prod.snd

private theorem mask_change (q : DeletionRate) (b : Bool) {P Q G : Law (BitWord k)}
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : Dom p G P) (hQ : Dom p G Q) :
    mask q b P ≤ mask q b Q + (1-p)*binEntropy q.s + binEntropy p := by
  obtain ⟨R,rfl⟩ := split_dominated G P hp hp' hP
  obtain ⟨S,rfl⟩ := split_dominated G Q hp hp' hQ
  have e (T : Law (BitWord k)) :
      tag q b (G.blend T p hp hp') = (tag q b G).blend (tag q b T) p hp hp' := by
    simp only [tag, Law.map_blend]
    ext x
    simp only [Law.blend]
    ring
  have hlo : p*mask q b G ≤ mask q b (G.blend S p hp hp') := by
    have ht := mask_mix q b (survivalBitLaw p hp hp') (fun a => if a then S else G)
    have hb : (survivalBitLaw p hp hp').mix (fun a => if a then S else G) = G.blend S p hp hp' :=
      by ext x; simp [Law.mix, survivalBitLaw, Law.blend, add_comm]
    rw [hb] at ht
    have hs : 0 ≤ mask q b S := Law.deterministic_conditional_entropy_nonneg _ _
    exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp') hs)).trans
      (by simpa [survivalBitLaw, add_comm] using ht)
  have hu := entropy_upper (tag q b G) (tag q b R) hp hp'
  have hl := Law.entropy_blend ((tag q b G).map Prod.snd) ((tag q b R).map Prod.snd) p hp hp'
  have hr := mul_le_mul_of_nonneg_left (mask_le q b R) (sub_nonneg.mpr hp')
  unfold mask condH at *
  rw [e, Law.map_blend]
  linarith only [hu, hl, hr, hlo]

private def headH (P : Law (BitWord (i+1))) := condH (fun z => Fin.tail z) P

private theorem head_le (P : Law (BitWord (i+1))) : headH P ≤ log 2 := by
  let f (z : BitWord (i+1)) : Bool × BitWord i := (z 0, Fin.tail z)
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact (Fin.cons_self_tail x).symm.trans ((congrArg₂ (fun c (w : BitWord i) =>
      (Fin.cons c w : BitWord (i+1))) h₁ h₂).trans (Fin.cons_self_tail y))
  have h := entropy_split (P.map f)
  rw [Law.entropy_map_injective _ _ hi, Law.map_comp, Law.map_comp] at h
  have ht := entropy_card (P.map (Prod.fst ∘ f))
  simp only [Fintype.card_bool, Nat.cast_ofNat] at ht
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add ht le_rfl))

def shortageProb (q : DeletionRate) (k L : ℕ) :=
  clock q L (fun m => if m < k then 1 else 0)

theorem shortage_mem (q : DeletionRate) (k L : ℕ) : shortageProb q k L ∈ Set.Icc (0:ℝ) 1 := by
  unfold shortageProb clock
  constructor
  · refine le_trans (E_const q (List.replicate L false) 0).symm.le ?_
    exact E_mono _ _ (fun y => by dsimp; split <;> norm_num)
  · refine le_trans ?_ (E_const q (List.replicate L false) 1).le
    exact E_mono _ _ (fun y => by dsimp; split <;> norm_num)

private def pack (k : ℕ) (y : Word) (z : BitWord k) := pad k (y ++ List.ofFn z)

def fill (q : DeletionRate) (w : Word) (Z : Law (BitWord k)) :=
  (W q w).mix (fun y => Z.map (pack k y.val))

private theorem pack_pad (k : ℕ) (u v : Word) :
    pack k u (pad k v) = pad k (u ++ v) := by
  funext t
  by_cases h : t.val < u.length
  · simp only [pack, pad, List.getElem?_append_left h]
  · have ht : t.val - u.length < k := by omega
    simp [pack, pad, List.getElem?_append_right (not_lt.mp h), ht]

private theorem fill_clip (q : DeletionRate) (k : ℕ) (u v : Word) :
    fill q u (clip q k v) = clip q k (u ++ v) := by
  ext z
  rw [fill, Law.mix, clip_mass, E_append]
  exact sum_congr rfl fun y _ => by
    rw [clip, Law.map_comp]
    simp only [E, Law.map, Function.comp_apply, pack_pad, mul_ite, mul_one, mul_zero]

private theorem fill_mix (q : DeletionRate) (w : Word) (P : Law α) (Z : α → Law (BitWord k)) :
    fill q w (P.mix Z) = P.mix (fun x => fill q w (Z x)) := by
  ext z
  simp only [fill, Law.map_mix]
  simp only [Law.mix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private theorem common (q : DeletionRate) (k : ℕ) (w : Word) :
    ∃ G : Law (BitWord k), ∀ Z : Law (BitWord k),
      Dom (1-shortageProb q k w.length) G (fill q w Z) := by
  let p := 1-shortageProb q k w.length
  let g := fun z : BitWord k => E q w (fun y => if k ≤ y.length then
    (if pad k y = z then 1 else 0) else 0)
  have hn z : 0 ≤ g z := by
    rw [← E_const q w 0]
    exact E_mono _ _ (fun y => by split_ifs <;> norm_num)
  have hs : ∑ z, g z = p := by
    have e : E q w (fun y => if y.length < k then 1 else 0) = shortageProb q k w.length := by
      induction w using List.ofFnRec with
      | h n x => rw [E_fn, List.length_ofFn]; exact clock_row q x (fun m => if m < k then 1 else 0)
    rw [show p = 1 - E q w (fun y => if y.length < k then 1 else 0) from congrArg (1 - ·) e.symm]
    simp only [g, E, mul_ite, mul_one, mul_zero]
    rw [sum_comm, ← (W q w).total, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by
      by_cases h : y.val.length < k
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
  rcases (sub_nonneg.mpr (shortage_mem q k w.length).2).eq_or_lt with hp|hp
  · exact ⟨Law.point (pad k []), fun Z z => by rw [← hp, zero_mul]; exact Law.nonneg ..⟩
  refine ⟨⟨fun z => g z / p, fun z => div_nonneg (hn _) hp.le, by
    rw [← sum_div, hs, div_self hp.ne']⟩,fun Z z => ?_⟩
  change p * (g z / p) ≤ _
  rw [mul_div_cancel₀ _ hp.ne', fill, Law.mix]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (Law.nonneg ..)
  by_cases hy : k ≤ y.val.length
  · have e : pack k y.val = fun _ => pad k y.val := by
      funext t i
      simp only [pack, pad, List.getElem?_append_left (i.isLt.trans_le hy)]
    rw [e, Law.map_const]
    simp [hy, Law.point, eq_comm]
  · simpa [hy] using (Z.map (pack k y.val)).nonneg z

/-! ## Physical occupations and their finite approximants -/

private def Cvg (P : ℕ → Law α) (Q : Law α) : Prop :=
  ∀ x, Tendsto (fun n => (P n).mass x) atTop (𝓝 (Q.mass x))

private theorem Cvg.map [DecidableEq β] {P : ℕ → Law α} {Q : Law α} (h : Cvg P Q)
    (f : α → β) : Cvg (fun n => (P n).map f) (Q.map f) := by
  intro y
  simp only [Law.map]
  apply tendsto_finsetSum
  intro x _
  by_cases hx : f x = y
  · simpa [hx] using h x
  · simp [hx]

private theorem Cvg.mix (R : Law α) {P : ℕ → α → Law β} {Q : α → Law β}
    (h : ∀ x, Cvg (fun n => P n x) (Q x)) : Cvg (fun n => R.mix (P n)) (R.mix Q) :=
  fun y => tendsto_finsetSum _ fun x _ => (h x y).const_mul _

private theorem Cvg.coin {P : ℕ → Law (BitWord k)} {Q : Law (BitWord k)} (h : Cvg P Q)
    (q : DeletionRate) (b : Bool) :
    Cvg (fun n => CausalBellman.coin q b (P n)) (CausalBellman.coin q b Q) :=
  fun y => ((h y).const_mul q.d).add (((h.map (push b)) y).const_mul q.s)

private theorem Cvg.mask {P : ℕ → Law (BitWord k)} {Q : Law (BitWord k)} (h : Cvg P Q)
    (q : DeletionRate) (b : Bool) :
    Tendsto (fun n => CausalBellman.mask q b (P n)) atTop (𝓝 (CausalBellman.mask q b Q)) := by
  simp only [mask_eq]
  exact ((tendsto_const_nhds.add ((entropy_tendsto h).const_mul _)).add
    ((entropy_tendsto (h.map (push b))).const_mul _)).sub (entropy_tendsto (h.coin q b))

private def suffix (μ : StationaryLaw) (x : Word) (n : ℕ) : Law (BitWord n) :=
  if h : 0 < μ x then
    ⟨fun y => μ (x ++ List.ofFn y)/μ x,fun _ => div_nonneg (μ.nonneg _) h.le,by
      rw [← sum_div, sum_words_fn n (fun y => μ (x++y)), μ.sum_suffix, div_self h.ne']⟩
  else μ.block n

private theorem suffix_mul (μ : StationaryLaw) (x : Word) (y : BitWord n) :
    μ x * (suffix μ x n).mass y = μ (x ++ List.ofFn y) := by
  by_cases h : 0 < μ x
  · simp [suffix, h, mul_div_cancel₀ _ h.ne']
  have hz := le_antisymm (not_lt.mp h) (μ.nonneg _)
  rw [hz, zero_mul]
  exact (μ.nonneg _).antisymm ((μ.append_le_left ..).trans_eq hz)

private theorem mean_suffix (μ : StationaryLaw) (m n : ℕ) (f : Word → ℝ) :
    μ.mean (m+n) f = μ.mean m (fun x =>
      ∑ y, (suffix μ x n).mass y * f (x ++ List.ofFn y)) := by
  rw [StationaryLaw.mean_apply, sum_words_add, StationaryLaw.mean_apply]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum, ← mul_assoc, suffix_mul]
  exact (sum_words_fn n (fun y => μ (x++y) * f (x++y))).symm

private def approx (q : DeletionRate) (μ : StationaryLaw) (k n : ℕ) (x : Word) :=
  (suffix μ x n).mix (fun y => clip q k (List.ofFn y))

private theorem approx_mass (q : DeletionRate) (μ : StationaryLaw) (x : Word) (t : BitWord k)
    (n : ℕ) : μ x * (approx q μ k n x).mass t = Restart.partialMass q μ x t n := by
  simp only [approx, Law.mix, mul_sum, ← mul_assoc, suffix_mul]
  exact sum_words_fn n (fun y => μ (x ++ y) * (clip q k y).mass t)

def physical (q : DeletionRate) (μ : StationaryLaw) (k : ℕ) (x : Word) : Law (BitWord k) :=
  if h : 0 < μ x then
    ⟨fun z => Restart.cylinder q μ x z / μ x, fun z => div_nonneg
      (ge_of_tendsto' (Restart.partial_limit q μ x z) fun n =>
        sum_nonneg fun _ _ => mul_nonneg (μ.nonneg _) (Law.nonneg ..)) h.le,by
      rw [← sum_div, Restart.cylinder_sum, div_self h.ne']⟩
  else (q.survivor μ).block k

private theorem approx_limit (q : DeletionRate) (μ : StationaryLaw) (k : ℕ) (x : Word) :
    Cvg (fun n => approx q μ k n x) (physical q μ k x) := by
  intro z
  by_cases h : 0 < μ x
  · simp only [physical, dite_eq_left h]
    apply ((Restart.partial_limit q μ x z).div_const (μ x)).congr'
    filter_upwards with n
    rw [← approx_mass, mul_div_cancel_left₀ _ h.ne']
  · simpa only [approx, suffix, physical, dite_eq_right h, markLaw] using mark_limit q μ z

private theorem phys_mass (q : DeletionRate) (μ : StationaryLaw) (x : Word) (z : BitWord k) :
    μ x * (physical q μ k x).mass z = Restart.cylinder q μ x z :=
  tendsto_nhds_unique (((approx_limit q μ k x z).const_mul (μ x)).congr'
    (Eventually.of_forall fun n => approx_mass q μ x z n)) (Restart.partial_limit q μ x z)

private theorem push_clip (q : DeletionRate) (k : ℕ) (b : Bool) (x : Word) :
    (clip q (k+1) x).map (push b) = (clip q k x).map (Fin.cons b) := by
  rw [clip, clip, Law.map_comp, Law.map_comp]
  apply congrArg (fun f => (W q x).map f)
  funext y
  exact (pack_pad (k+1) [b] y.val).trans (pad_cons _ _)

private theorem coin_clip (q : DeletionRate) (k : ℕ) (b : Bool) (x : Word) :
    coin q b (clip q (k+1) x) = clip q (k+1) (b::x) := by
  rw [coin, push_clip, clip_cons]

private theorem mask_clip (q : DeletionRate) (k : ℕ) (b : Bool) (x : Word) :
    mask q b (clip q (k+1) x) = binEntropy q.s - flagGain q k (b::x) := by
  rw [mask_eq, coin_clip, push_clip, Law.entropy_map_injective _ _ (cons_inj _)]
  simp only [flagGain, List.tail_cons]
  ring

private theorem approx_step (q : DeletionRate) (μ : StationaryLaw) (x : Word) (b : Bool)
    (z : BitWord (k+1)) (n : ℕ) :
    μ x * (coin q b (approx q μ (k+1) n x)).mass z =
      ∑ y ∈ words n, μ (x++y) * (clip q (k+1) (b::y)).mass z := by
  unfold approx coin
  rw [Law.map_mix, ← Law.blend_mix]
  change μ x * ((suffix μ x n).mix (fun y => coin q b
    (clip q (k+1) (List.ofFn y)))).mass z = _
  simp only [coin_clip, Law.mix, mul_sum, ← mul_assoc, suffix_mul]
  exact sum_words_fn n (fun y => μ (x++y) * (clip q (k+1) (b::y)).mass z)

/-- Balance at each raw state and exterior register. The register is
updated with the letter falling off the right of the prepended edge. -/
def Balanced (q : DeletionRate) (L : ℕ) (μ : StationaryLaw) (Z : Word → Law (BitWord k)) :=
  ∀ w : Word, w.length = L → ∀ z : BitWord k,
    μ (false::w) * (Z (false::w)).mass z + μ (true::w) * (Z (true::w)).mass z =
    μ (w++[false]) * (coin q false (Z (w++[false]))).mass z +
    μ (w++[true]) * (coin q true (Z (w++[true]))).mass z

theorem physical_balanced (q : DeletionRate) (μ : StationaryLaw) (k L : ℕ) :
    Balanced q L μ (physical q μ (k+1)) := by
  intro w _ z
  rw [phys_mass, phys_mass, Restart.cylinder_left]
  have h (b : Bool) := (((approx_limit q μ (k+1) (w++[b])).coin q b) z).const_mul (μ (w++[b]))
  apply tendsto_nhds_unique ((Restart.partial_limit q μ w z).comp (tendsto_add_atTop_nat 1))
  apply ((h false).add (h true)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, approx_step, Restart.partialMass, sum_words_succ,
    List.append_assoc, List.singleton_append, sum_add_distrib]

/-! ## Raw edges and the two conditional entropies -/

private def seen (q : DeletionRate) (Z : Word → Law (BitWord k)) (x : Word) :=
  fill q x.tail (Z x)

private def predict (i : ℕ) (b : Bool) (t : BitWord k) : BitWord (i+1) :=
  Fin.cons b (pad i (List.ofFn t))

private def marks (μ : StationaryLaw) (L i : ℕ) (T : Word → Law (BitWord k)) :=
  (μ.block (L+1)).mix (fun x =>
    (T (List.ofFn x)).map (predict i ((List.ofFn x).headD false)))

private theorem marks_mass (μ : StationaryLaw) (L : ℕ) (z : BitWord (i+1))
    (T : Word → Law (BitWord k)) :
    (marks μ L i T).mass z = μ.mean (L+1) (fun x =>
      ((T x).map (predict i (x.headD false))).mass z) :=
  (mean_fn μ (L+1) (fun x => ((T x).map (predict i (x.headD false))).mass z)).symm

private theorem predict_clip (q : DeletionRate) (hi : i ≤ k) (b : Bool) (x : Word) :
    (clip q k x).map (predict i b) = (clip q i x).map (Fin.cons b) := by
  rw [clip, clip, Law.map_comp, Law.map_comp]
  apply congrArg (fun f => (W q x).map f)
  funext y
  apply congrArg (fun t : BitWord i => (Fin.cons b t : BitWord (i+1)))
  funext t
  simp [pad, t.isLt.trans_le hi]

private theorem seen_approx (q : DeletionRate) (μ : StationaryLaw) (k n : ℕ) (x : Word) :
    seen q (approx q μ k n) x =
      (suffix μ x n).mix (fun y => clip q k (x.tail ++ List.ofFn y)) := by
  simp only [seen, approx, fill_mix, fill_clip]

private theorem seen_limit (q : DeletionRate) (μ : StationaryLaw) (k : ℕ) (x : Word) :
    Cvg (fun n => seen q (approx q μ k n) x) (seen q (physical q μ k) x) := by
  intro z
  exact tendsto_finsetSum _ fun y _ =>
    (((approx_limit q μ k x).map (pack k y.val)) z).const_mul _

private theorem marks_step (q : DeletionRate) (μ : StationaryLaw) (hi : i ≤ k)
    (L n : ℕ) (z : BitWord (i+1)) :
    (markLaw q μ (i+1) (L+n+1)).mass z =
      q.d * (markLaw q μ (i+1) (L+n)).mass z +
      q.s * (marks μ L i (seen q (approx q μ k n))).mass z := by
  have hm : μ.mean (L+n+1) (fun x => (clip q (i+1) x.tail).mass z) =
      μ.mean (L+n) (fun x => (clip q (i+1) x).mass z) :=
    μ.mean_cons (L+n) fun _ _ => rfl
  rw [mark_mass, mark_mass, ← hm, marks_mass, show L+n+1=L+1+n by omega,
    mean_suffix μ (L+1) n, mean_suffix μ (L+1) n, ← avg_mul, ← avg_mul, ← avg_add]
  apply avg_congr
  intro x hx
  cases x with
  | nil => simp at hx
  | cons b w =>
    simp only [List.cons_append, List.headD_cons, List.tail_cons, clip_cons, seen_approx,
      Law.map_mix, predict_clip q hi]
    simp only [Law.blend, Law.mix, DeletionRate.s, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem physical_marks (q : DeletionRate) (μ : StationaryLaw) (hi : i ≤ k) (L : ℕ) :
    marks μ L i (seen q (physical q μ k)) = (q.survivor μ).block (i+1) := by
  ext z
  have ht : Cvg (fun n => marks μ L i (seen q (approx q μ k n)))
      (marks μ L i (seen q (physical q μ k))) := by
    apply Cvg.mix
    intro x
    exact (seen_limit q μ k _).map _
  have h := (mark_limit q μ z).comp (tendsto_add_atTop_nat L)
  have he : ((q.survivor μ).block (i+1)).mass z =
      q.d * ((q.survivor μ).block (i+1)).mass z +
        q.s * (marks μ L i (seen q (physical q μ k))).mass z := by
    apply tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1))
    apply ((h.const_mul q.d).add ((ht z).const_mul q.s)).congr'
    filter_upwards with n
    simp only [Function.comp_apply, Nat.add_comm _ L, ← Nat.add_assoc, marks_step q μ hi]
  apply mul_left_cancel₀ q.s_pos.ne'
  unfold DeletionRate.s at *
  linarith only [he]

private theorem physical_head (q : DeletionRate) (μ : StationaryLaw) (hi : i ≤ k) (L : ℕ) :
    headH (marks μ L i (seen q (physical q μ k))) = a q μ (i+1) * log 2 := by
  have ht (P : StationaryLaw) : (P.block (i+1)).map (fun z => Fin.tail z) = P.block i := by
    ext y
    have h := tail_mean P (fun t => if t = y then 1 else 0)
    simpa [Law.map, mul_ite] using h
  rw [physical_marks q μ hi, headH, condH, ht, a, div_mul_cancel₀ _ log_two.ne']
  rfl

private theorem head_bound (q : DeletionRate) (μ : StationaryLaw) (hi : i ≤ k) (L : ℕ)
    (Z : Word → Law (BitWord k)) :
    headH (marks μ L i (seen q Z)) ≤ a q μ (i+1) * log 2 +
      shortageProb q k L * log 2 + binEntropy (shortageProb q k L) := by
  choose G hG using common q k
  let p := 1 - shortageProb q k L
  have h (V : Word → Law (BitWord k)) :
      Dom p (marks μ L i (fun x => G x.tail)) (marks μ L i (seen q V)) := by
    intro z
    rw [marks_mass, marks_mass, ← avg_mul]
    apply avg_mono
    intro x hx
    have h' := hG x.tail (V x)
    rw [List.length_tail, hx, Nat.add_sub_cancel] at h'
    exact dom_map h' _ z
  obtain ⟨h₀,h₁⟩ := shortage_mem q k L
  have hb := change_bound (fun z : BitWord (i+1) => Fin.tail z) (sub_nonneg.mpr h₁)
    (sub_le_self _ h₀) (h Z) (h (physical q μ k)) (fun R _ => head_le R)
  rw [← physical_head q μ hi L]
  simpa only [headH, p, sub_sub_cancel, binEntropy_one_sub] using hb

private def maskMean (q : DeletionRate) (μ : StationaryLaw) (L : ℕ)
    (Z : Word → Law (BitWord k)) :=
  μ.mean (L+1) (fun x => mask q (x.headD false) (seen q Z x))

private theorem mask_limit (q : DeletionRate) (μ : StationaryLaw) (k L : ℕ) :
    Tendsto (fun n => binEntropy q.s - μ.mean (L+1+n) (flagGain q k)) atTop
      (𝓝 (binEntropy q.s - q.s * b q μ (k+1) * log 2)) := by
  have h := (flagGain_limit q μ k).comp (tendsto_add_atTop_nat L)
  simp only [b, Nat.add_sub_cancel, mul_assoc, div_mul_cancel₀ _ log_two.ne']
  apply (h.const_sub _).congr'
  filter_upwards with n
  rw [Function.comp_apply, show n+L+1=L+1+n by omega]

private theorem mask_lower (q : DeletionRate) (μ : StationaryLaw) (k L : ℕ) :
    binEntropy q.s - q.s * b q μ (k+1) * log 2 ≤
      maskMean q μ L (physical q μ (k+1)) := by
  have ht : Tendsto (fun n => maskMean q μ L (approx q μ (k+1) n)) atTop
      (𝓝 (maskMean q μ L (physical q μ (k+1)))) :=
    tendsto_finsetSum _ fun x _ => ((seen_limit q μ (k+1) x).mask q _).const_mul _
  apply le_of_tendsto_of_tendsto (mask_limit q μ k L) ht
  filter_upwards with n
  rw [← avg_const μ (L+1+n) (binEntropy q.s), ← avg_sub, mean_suffix, maskMean]
  apply avg_mono
  intro x hx
  cases x with
  | nil => simp at hx
  | cons c w =>
    rw [seen_approx]
    simpa only [List.cons_append, List.headD_cons, List.tail_cons, mask_clip] using
      mask_mix q c (suffix μ (c::w) n) (fun y => clip q (k+1) (w ++ List.ofFn y))

private theorem mask_upper (q : DeletionRate) (μ : StationaryLaw) (k L : ℕ)
    (Z : Word → Law (BitWord (k+1))) :
    maskMean q μ L Z ≤ binEntropy q.s - q.s * b q μ (k+1) * log 2 +
      shortageProb q (k+1) L * binEntropy q.s + binEntropy (shortageProb q (k+1) L) := by
  refine ge_of_tendsto' (((mask_limit q μ k L).add_const _).add_const _) fun n => ?_
  let e := shortageProb q (k+1) L
  have hc := shortage_mem q (k+1) L
  have hu (w : Word) (hw : w.length = L) (c : Bool) (y : Word) :
      mask q c (seen q Z (c::w)) ≤ binEntropy q.s - flagGain q k (c::(w++y)) +
        e * binEntropy q.s + binEntropy e := by
    obtain ⟨G,hG⟩ := common q (k+1) w
    rw [hw] at hG
    have h := mask_change q c (sub_nonneg.mpr hc.2) (sub_le_self _ hc.1)
      (hG (Z (c::w))) (hG (clip q (k+1) y))
    rw [fill_clip, mask_clip, sub_sub_cancel, binEntropy_one_sub (shortageProb q (k+1) L)] at h
    exact h
  have he : μ.mean (L+1+n) (fun x => binEntropy q.s - flagGain q k x +
      e * binEntropy q.s + binEntropy e) =
      binEntropy q.s - μ.mean (L+1+n) (flagGain q k) +
        shortageProb q (k+1) L * binEntropy q.s + binEntropy (shortageProb q (k+1) L) := by
    rw [avg_add, avg_add, avg_sub, avg_const, avg_const, avg_const]
  rw [← he, mean_suffix, maskMean]
  apply avg_mono
  intro x hx
  rw [← one_mul (mask ..), ← (suffix μ x n).total, sum_mul]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (Law.nonneg ..)
  cases x with
  | nil => simp at hx
  | cons c w => exact hu w (Nat.succ.inj hx) c _

/-- Occupation reward, `K` the prediction length, `k` the exterior length. -/
def reward (q : DeletionRate) (μ : StationaryLaw) (L K : ℕ) (Z : Word → Law (BitWord k)) :=
  (q.s * headH (marks μ L (K-1) (seen q Z)) - binEntropy q.s + maskMean q μ L Z) / log 2

def error (q : DeletionRate) (k L : ℕ) :=
  (q.s + flagBits q.s) * shortageProb q k L + (1+q.s) * flagBits (shortageProb q k L)

private theorem reward_upper (q : DeletionRate) (μ : StationaryLaw) (L : ℕ)
    (Z : Word → Law (BitWord (k+1))) (hi : i ≤ k+1) (hk : k ≤ i) :
    reward q μ L (i+1) Z ≤ A q (k+1) + error q (k+1) L := by
  apply le_trans _ (add_le_add (F_le_A q μ _) le_rfl)
  have h₁ := mul_le_mul_of_nonneg_left (head_bound q μ hi L Z) q.s_pos.le
  have h₂ := mask_upper q μ k L Z
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a_antitone q μ (Nat.succ_le_succ hk)) q.s_pos.le) log_two.le
  rw [reward, Nat.add_sub_cancel, div_le_iff₀ log_two, F, error, flagBits, flagBits]
  field_simp
  linarith only [h₁,h₂,h₃]

private theorem reward_lower (q : DeletionRate) (μ : StationaryLaw) (L : ℕ)
    (hi : i ≤ k+1) (hk : k ≤ i) :
    F q μ (i+1) ≤ reward q μ L (i+1) (physical q μ (k+1)) := by
  rw [reward, Nat.add_sub_cancel, physical_head q μ hi, le_div_iff₀ log_two, F]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (b_monotone q μ (Nat.succ_le_succ hk)) q.s_pos.le) log_two.le
  linarith only [h, mask_lower q μ k L]

/-- The balanced-flow value. Only the length `L+1` marginal of `μ` occurs. -/
def U (q : DeletionRate) (k L K : ℕ) :=
  sSup {r | ∃ (μ : StationaryLaw) (Z : Word → Law (BitWord k)),
    Balanced q L μ Z ∧ reward q μ L K Z = r}

theorem sandwich (q : DeletionRate) {k K : ℕ} (hk : 0 < k) (L : ℕ) (hK : K = k ∨ K = k+1) :
    A q K ≤ U q k L K ∧ U q k L K ≤ A q k + error q k L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have hi : i ≤ k+1 := by omega
  have hk' : k ≤ i := by omega
  let S := {r | ∃ (μ : StationaryLaw) (Z : Word → Law (BitWord (k+1))),
    Balanced q L μ Z ∧ reward q μ L (i+1) Z = r}
  have hu : ∀ r ∈ S, r ≤ A q (k+1) + error q (k+1) L := by
    rintro _ ⟨ν,Z,_,rfl⟩
    exact reward_upper q ν L Z hi hk'
  have hm (ν : StationaryLaw) : reward q ν L (i+1) (physical q ν (k+1)) ∈ S :=
    ⟨ν,_,physical_balanced q ν k L,rfl⟩
  obtain ⟨ν,_⟩ := exists_optimal q
  exact ⟨A_le q fun μ => (reward_lower q μ L hi hk').trans
    (le_csSup ⟨_,hu⟩ (hm μ)),csSup_le ⟨_,hm ν⟩ hu⟩

/-! ## Linear raw lookahead -/

def lookahead (q : DeletionRate) (k : ℕ) := ⌈2*(k:ℝ)/q.s⌉₊

theorem shortage_diagonal (q : DeletionRate) (k : ℕ) :
    shortageProb q k (lookahead q k) ≤ decay (1/4) k := by
  let L := lookahead q k
  have h := shortage q k (List.replicate L false)
  rw [List.length_replicate] at h
  apply h.trans
  have ht : 2*(k:ℝ) ≤ L*q.s := (div_le_iff₀ q.s_pos).mp (Nat.le_ceil _)
  have hp := add_pos q.pos (half_pos q.s_pos)
  have hb : log (q.d + q.s/2) ≤ -(q.s/2) := by
    refine (log_le_sub_one_of_pos hp).trans ?_
    unfold DeletionRate.s
    linarith
  unfold defect decay
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_exp]
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left (show log 2 ≤ 3/4 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg k)]

theorem error_sharp (q : DeletionRate) (k : ℕ) :
    error q k (lookahead q k) ≤ (2 + 2*(1+(k:ℝ)/4)/log 2) * decay (1/4) k := by
  let e := shortageProb q k (lookahead q k)
  let t := decay (1/4) k
  have he : e ≤ t := shortage_diagonal q k
  obtain ⟨h₀,h₁⟩ := shortage_mem q k (lookahead q k)
  have hs : q.s ≤ 1 := sub_le_self _ q.pos.le
  have hb : flagBits q.s ≤ 1 := (div_le_one log_two).2 binEntropy_le_log_two
  have h : binEntropy e ≤ (1+(k:ℝ)/4)*t := by
    have hu := Law.gibbs_term e t h₀ (decay_pos ..)
    rw [show log t = -((1/4)*(k:ℝ)) from log_exp _] at hu
    have hv : negMulLog (1-e) ≤ 1-(1-e) := negMulLog_le_one_sub_self (sub_nonneg.mpr h₁)
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog at hv ⊢
    linarith only [hu,hv,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]
  calc
    _ ≤ 2*t + 2*((1+(k:ℝ)/4)*t/log 2) :=
      add_le_add (mul_le_mul (by linarith only [hs,hb]) he h₀ zero_le_two)
        (mul_le_mul (by linarith only [hs]) (div_le_div_of_nonneg_right h log_two.le)
          (div_nonneg (binEntropy_nonneg h₀ h₁) log_two.le) zero_le_two)
    _ = _ := by unfold t; ring

private theorem bin_sqrt {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : binEntropy x ≤ 2 * √x := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h := negMulLog_mul (√x) (√x)
  rw [mul_self_sqrt h₀] at h
  nlinarith only [h, negMulLog_le_one_sub_self (sub_nonneg.mpr h₁), h₀, sq_sqrt h₀,
    mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self (sqrt_nonneg x)) (sqrt_nonneg x)]

theorem error_diagonal (q : DeletionRate) (k : ℕ) :
    error q k (lookahead q k) ≤ (2 + 4/log 2) * decay (1/8) k := by
  let e := shortageProb q k (lookahead q k)
  obtain ⟨h₀,h₁⟩ := shortage_mem q k (lookahead q k)
  have hs : q.s ≤ 1 := sub_le_self _ q.pos.le
  have he : e ≤ decay (1/8) k := (shortage_diagonal q k).trans (decay_rate (by norm_num) _)
  have hr : √e ≤ decay (1/8) k := by
    have h := sqrt_le_sqrt (shortage_diagonal q k)
    rw [decay_half, sqrt_sq (decay_pos ..).le] at h
    norm_num at h
    exact h
  have hu : flagBits e ≤ 2 * decay (1/8) k / log 2 :=
    div_le_div_of_nonneg_right ((bin_sqrt h₀ h₁).trans
      (mul_le_mul_of_nonneg_left hr zero_le_two)) log_two.le
  have hb : flagBits q.s ≤ 1 := (div_le_one log_two).2 binEntropy_le_log_two
  calc
    _ ≤ 2 * decay (1/8) k + 2 * (2 * decay (1/8) k / log 2) :=
      add_le_add (mul_le_mul (by linarith only [hs,hb]) he h₀ zero_le_two)
        (mul_le_mul (by linarith only [hs]) hu (div_nonneg (binEntropy_nonneg h₀ h₁) log_two.le)
          zero_le_two)
    _ = _ := by ring

def diagonal (q : DeletionRate) (K : ℕ → ℕ) (k : ℕ) := U q k (lookahead q k) (K k)

/-- Even a varying choice of the two prediction lengths is allowed. -/
theorem exponential_iff (q : DeletionRate) {K : ℕ → ℕ} (hK : ∀ k, K k = k ∨ K k = k+1) :
    Exponential (fun k => diagonal q K k - C q) ↔ Exponential (fun k => A q k - C q) := by
  constructor
  · rintro ⟨M,c,hM,hc,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine ⟨M / decay c 1,c,div_pos hM (decay_pos ..),hc,?_⟩
    filter_upwards [eventually_ge_atTop (N+2)] with k hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hl := sandwich q (show 0<n by omega) (lookahead q n) (hK n)
    have ha := A_antitone q (show K n ≤ n+1 by specialize hK n; omega)
    apply (sub_le_sub (ha.trans hl.1) le_rfl).trans
    rw [Nat.succ_eq_add_one, decay_add, ← mul_assoc, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (decay_pos ..).ne']
    exact hN _ (by omega)
  · rintro ⟨M,c,hM,hc,h⟩
    have hb : 0 < 2 + 4/log 2 := by have := log_two; positivity
    refine ⟨M+(2+4/log 2),min c (1/8),add_pos hM hb,lt_min hc (by norm_num),?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with k hk hk'
    have hu := (sandwich q hk' (lookahead q k) (hK k)).2
    rw [diagonal, add_mul]
    linarith only [hu, hk, error_diagonal q k,
      mul_le_mul_of_nonneg_left (decay_rate (min_le_left c (1/8)) k) hM.le,
      mul_le_mul_of_nonneg_left (decay_rate (min_le_right c (1/8)) k) hb.le]

theorem theta_iff (q : DeletionRate) {K : ℕ → ℕ} (hK : ∀ k, K k = k ∨ K k = k+1) :
    Exponential (fun k => diagonal q K k - operationalCapacity q.d q.pos.le q.lt_one.le) ↔
      Exponential (thetaPlus q) := by
  rw [operational_eq_infoRate]
  exact (exponential_iff q hK).trans (WindowHierarchy.exponential_iff q)

/-! ## Realization of an arbitrary finite circulation

The stationary law used to parameterize `U` imposes no further
constraint on a balanced raw edge table. Run its order-`L` chain
backwards, with arbitrary transitions at null contexts.
-/

private def chain (L : ℕ) (B : Bool → Word → ℝ) : Word → ℝ
  | [] => 1
  | b::x => B b (x.take L) * chain L B x

theorem extend_edges (L : ℕ) (e : Word → ℝ) (hn : ∀ x, 0 ≤ e x)
    (ht : ∑ x ∈ words (L+1), e x = 1)
    (hb : ∀ w : Word, w.length = L →
      e (false::w) + e (true::w) = e (w++[false]) + e (w++[true])) :
    ∃ μ : StationaryLaw, ∀ x : Word, x.length = L+1 → μ x = e x := by
  let m (w : Word) := ∑ y ∈ words (L+1-w.length), e (w++y)
  have hm (w) : 0 ≤ m w := sum_nonneg fun _ _ => hn _
  have h₀ : m [] = 1 := by simpa [m] using ht
  have hL (w : Word) (hw : w.length = L+1) : m w = e w := by simp [m, hw, words]
  have hr (w : Word) (hw : w.length ≤ L) :
      m (w++[false]) + m (w++[true]) = m w := by
    simp only [m,List.length_append,List.length_singleton,Nat.add_sub_add_right]
    rw [show L+1-w.length = L-w.length+1 by omega,sum_words_succ]
    simp only [List.append_assoc,List.singleton_append,sum_add_distrib]
  have hl (w : Word) (hw : w.length ≤ L) :
      m (false::w) + m (true::w) = m w := by
    simp only [m,List.length_cons,Nat.add_sub_add_right]
    rw [show L+1-w.length = L-w.length+1 by omega,sum_words_snoc,← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    simpa only [List.cons_append,List.append_assoc] using
      hb (w++y) (by rw [List.length_append,mem_words.mp hy]; omega)
  let B (b : Bool) (w : Word) := if 0 < m w then m (b::w) / m w else 1/2
  have hB (b w) : 0 ≤ B b w := by
    unfold B
    split
    · exact div_nonneg (hm _) (hm _)
    · norm_num
  have hshort (w : Word) (hw : w.length ≤ L+1) : chain L B w = m w := by
    induction w with
    | nil => exact h₀.symm
    | cons b w ih =>
      have h : w.length ≤ L := Nat.le_of_succ_le_succ hw
      rw [chain,ih (by omega),List.take_of_length_le h]
      rcases (hm w).eq_or_lt with hz|hp
      · rw [← hz,mul_zero]
        have ha := hl w h
        cases b <;> linarith only [hz,ha,hm (false::w),hm (true::w)]
      · simp [B,hp,div_mul_cancel₀ _ hp.ne']
  have hleft (w : Word) : chain L B (false::w) + chain L B (true::w) = chain L B w := by
    have hs : B false (w.take L) + B true (w.take L) = 1 := by
      have ha := hl (w.take L) (by simp)
      by_cases h : 0 < m (w.take L)
      · simp only [B,ite_eq_left h,← add_div,ha,div_self h.ne']
      · norm_num [B,h]
    rw [chain,chain,← add_mul,hs,one_mul]
  have hright (w : Word) :
      chain L B (w++[false]) + chain L B (w++[true]) = chain L B w := by
    induction w with
    | nil =>
      rw [hshort _ (by simp),hshort _ (by simp),hshort _ (by simp),hr _ (by simp)]
    | cons b w ih =>
      by_cases h : L ≤ w.length
      · simp only [List.cons_append,chain,List.take_append_of_le_length h,← mul_add,ih]
      · have ha : (b::w).length ≤ L := by simp; omega
        rw [hshort _ (by simp; omega),hshort _ (by simp; omega),hshort _ (by omega),hr _ ha]
  have hnn (w : Word) : 0 ≤ chain L B w := by
    induction w with
    | nil => exact zero_le_one
    | cons b w ih => exact mul_nonneg (hB ..) ih
  exact ⟨⟨chain L B,hnn,rfl,hleft,hright⟩,fun x hx => (hshort x hx.le).trans (hL x hx)⟩

/-! ## Finite row duality

Separate the open strict epigraph of all rows from a constant vector.
Its upward closure makes the separator nonnegative. This handles
unbounded potentials and positive (not uniformly clipped) codes at once.
-/

private theorem separate {ι : Type} [Nonempty ι] (T : ι → α → ℝ)
    (hc : ∀ p q : ι, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∃ u : ι, ∀ x, T u x ≤ a*T p x + b*T q x)
    (r : ℝ) (hn : ¬ ∃ p : ι, ∀ x, T p x < r) :
    ∃ P : Law α, ∀ p, r ≤ ∑ x, P.mass x * T p x := by
  classical
  let S : Set (α → ℝ) := {v | ∃ p : ι, ∀ x, T p x < v x}
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨p,hp⟩
    have h : ∀ᶠ u : α → ℝ in 𝓝 v, ∀ x, T p x < u x :=
      eventually_all.mpr fun x => ((continuous_apply x).tendsto v).eventually
        (lt_mem_nhds (hp x))
    exact h.mono fun _ hu => ⟨p,hu⟩
  have hC : Convex ℝ S := by
    rintro u ⟨p,hp⟩ v ⟨q,hq⟩ a b ha hb he
    obtain ⟨t,ht⟩ := hc p q a b ha hb he
    refine ⟨t,fun x => (ht x).trans_lt ?_⟩
    change _ < a*u x + b*v x
    rcases ha.eq_or_lt with hz|h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hp x).le ha)
        (mul_lt_mul_of_pos_left (hq x) (by linarith only [hz,he]))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hp x) h)
        (mul_le_mul_of_nonneg_left (hq x).le hb)
  let one : α → ℝ := fun _ => 1
  have hnr : r • one ∉ S := by simpa [S,one] using hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hC hS hnr
  obtain ⟨p⟩ := ‹Nonempty ι›
  obtain ⟨M,hM⟩ := (Set.finite_range (T p)).bddAbove
  let c := max r M + 1
  have hr : r < c := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  have hT (x) : T p x < c :=
    lt_add_of_le_of_pos ((hM (Set.mem_range_self x)).trans (le_max_right ..)) zero_lt_one
  have h1 : 0 < f one := by
    have h := hf (c • one) ⟨p,by simpa [one] using hT⟩
    simp only [map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right (by rw [sub_mul]; exact sub_pos.mpr h :
      0 < (c-r)*f one) (sub_nonneg.mpr hr.le)
  let e (x y : α) : ℝ := if x=y then 1 else 0
  have hnn (x) : 0 ≤ f (e x) := by
    by_contra! hx
    let t := (c-r)*f one / (-f (e x))
    have ht : 0 < t := div_pos (mul_pos (sub_pos.mpr hr) h1) (neg_pos.mpr hx)
    have h : c • one + t • e x ∈ S := by
      refine ⟨p,fun y => (hT y).trans_le ?_⟩
      simp [one,e]
      split <;> simp [ht.le]
    have h' := hf _ h
    simp only [map_add,map_smul,smul_eq_mul] at h'
    linarith only [h',show t*(-f (e x)) = (c-r)*f one from div_mul_cancel₀ _
      (neg_pos.mpr hx).ne']
  have hsum (v : α → ℝ) : ∑ x, f (e x) * v x = f v := by
    have hv : ∑ x, v x • e x = v := by
      funext y
      simp [Finset.sum_apply,e]
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg f hv
  have htot : ∑ x, f (e x) = f one := by simpa [one] using hsum one
  refine ⟨⟨fun x => f (e x) / f one,fun x => div_nonneg (hnn _) h1.le,by
    rw [← sum_div,htot,div_self h1.ne']⟩,fun t => ?_⟩
  change r ≤ ∑ x, f (e x) / f one * T t x
  simp only [div_mul_eq_mul_div,← sum_div,hsum]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h := hf (T t + δ • one) ⟨t,fun x => by simp [one,hδ]⟩
  simp only [map_add,map_smul,smul_eq_mul] at h
  rw [← sub_le_iff_le_add,le_div_iff₀ h1,sub_mul,sub_le_iff_le_add]
  exact h.le

/-- A strictly positive normalized binary code. Inputs are the bit to
encode and the information available to the decoder. -/
structure Code (α : Type) where
  prob : Bool × α → ℝ
  pos : ∀ z, 0 < prob z
  norm : ∀ x, prob (false,x) + prob (true,x) = 1

namespace Code

instance : Inhabited (Code α) := ⟨⟨fun _ => 1/2,by intros; norm_num,by intros; norm_num⟩⟩

def cost (c : Code α) (P : Law (Bool × α)) := ∑ z, P.mass z * (-log (c.prob z))

private def combine (c d : Code α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    Code α where
  prob z := a*c.prob z + b*d.prob z
  pos z := by
    rcases ha.eq_or_lt with hz|hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (c.pos _).le)
        (mul_pos (by linarith only [hz,h]) (d.pos _))
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (c.pos _)) (mul_nonneg hb (d.pos _).le)
  norm x := by linarith only [h,congrArg (a * ·) (c.norm x),congrArg (b * ·) (d.norm x)]

private theorem convex (P : Law (Bool × α)) (c d : Code α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    (c.combine d ha hb h).cost P ≤ a*c.cost P + b*d.cost P := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hu := strictConcaveOn_log_Ioi.concaveOn.2 (c.pos z) (d.pos z) ha hb h
  simp only [smul_eq_mul] at hu
  simp only [combine]
  linarith only [mul_le_mul_of_nonneg_left hu (P.nonneg z)]

variable [DecidableEq α]

private theorem lower (P : Law (Bool × α)) (c : Code α) :
    condH Prod.snd P ≤ c.cost P := by
  let U := P.map Prod.snd
  have he (z : Bool × α) :
      P.mass z - U.mass z.2 * c.prob z ≤
        P.mass z * log (P.mass z) - P.mass z * log (U.mass z.2) +
          P.mass z * (-log (c.prob z)) := by
    rcases (P.nonneg z).eq_or_lt with hz|hz
    · simpa only [← hz,zero_mul,sub_zero,add_zero,zero_sub,neg_nonpos] using
        mul_nonneg (U.nonneg z.2) (c.pos z).le
    have hu : 0 < U.mass z.2 := hz.trans_le (P.map_mass_ge Prod.snd z)
    have hv := Law.gibbs_term _ _ hz.le (mul_pos hu (c.pos z))
    rw [log_mul hu.ne' (c.pos _).ne'] at hv
    exact hv.trans_eq (by ring)
  have hr : ∑ z : Bool × α, U.mass z.2 * c.prob z = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [← mul_add,add_comm (c.prob (true,_)),c.norm,U.total]
  have hs := sum_le_sum (s := univ) fun z _ => he z
  have ht := P.map_expectation Prod.snd (fun x => log (U.mass x))
  rw [sum_sub_distrib,hr,P.total,sum_add_distrib,sum_sub_distrib,← ht] at hs
  change P.entropy - U.entropy ≤ c.cost P
  change ∑ x, U.mass x * log (U.mass x) = _ at ht
  unfold U at *
  unfold Law.entropy cost
  linarith only [hs]

private theorem near [Nonempty α] (P : Law (Bool × α)) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Code α, c.cost P ≤ condH Prod.snd P + ε := by
  let U := P.map Prod.snd
  let t := ε / (Fintype.card α : ℝ)
  have hc : 0 < (Fintype.card α : ℝ) := by positivity
  have ht : 0 < t := div_pos he hc
  have hp z := add_pos_of_nonneg_of_pos (P.nonneg z) (half_pos ht)
  have hq x := add_pos_of_nonneg_of_pos (U.nonneg x) ht
  let c : Code α := {
    prob z := (P.mass z + t/2)/(U.mass z.2 + t)
    pos z := div_pos (hp _) (hq _)
    norm x := by
      rw [← add_div,div_eq_iff (hq _).ne']
      have hx : U.mass x = P.mass (false,x) + P.mass (true,x) := by
        simp [U,Law.map,Fintype.sum_prod_type,add_comm]
      dsimp only
      linarith only [hx] }
  have hu x : U.mass x * log (U.mass x + t) ≤ U.mass x * log (U.mass x) + t := by
    have h := Law.gibbs_term _ _ (U.nonneg x) (hq x)
    linarith only [h]
  have hv z : P.mass z * log (P.mass z) ≤ P.mass z * log (P.mass z + t/2) := by
    rcases (P.nonneg z).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log hz (le_add_of_nonneg_right (half_pos ht).le)) hz.le
  have hs := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne'] at hs
  have hU : ∑ z, P.mass z * log (U.mass z.2 + t) = ∑ x, U.mass x * log (U.mass x + t) :=
    (P.map_expectation Prod.snd (fun x => log (U.mass x + t))).symm
  refine ⟨c,?_⟩
  change c.cost P ≤ P.entropy - U.entropy + ε
  simp only [cost,c,log_div (hp _).ne' (hq _).ne',neg_sub,mul_sub,sum_sub_distrib,hU,Law.entropy]
  linarith only [hs,sum_le_sum (s := univ) fun z _ => hv z]

end Code

/-! ## Predictors, selectors and Bellman potentials -/

structure Codes (k i : ℕ) where
  predictor : Code (BitWord i)
  selector : Word → Code (BitWord k)
deriving Inhabited

abbrev Potential (k : ℕ) := Word → BitWord k → ℝ

private def unpack (z : BitWord (i+1)) : Bool × BitWord i := (z 0, Fin.tail z)

private theorem unpack_entropy (P : Law (BitWord (i+1))) :
    condH Prod.snd (P.map unpack) = headH P := by
  have hi : Function.Injective (unpack (i := i)) := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact (Fin.cons_self_tail x).symm.trans ((congrArg₂ (fun c (w : BitWord i) =>
      (Fin.cons c w : BitWord (i+1))) h₁ h₂).trans (Fin.cons_self_tail y))
  rw [condH,Law.entropy_map_injective _ _ hi,Law.map_comp]
  rfl

private def predLaw (q : DeletionRate) (i : ℕ) (x : Word) (Z : Law (BitWord k)) :=
  ((fill q x.tail Z).map (predict i (x.headD false))).map unpack

private def flagLaw (q : DeletionRate) (x : Word) (Z : Law (BitWord k)) :=
  tag q (x.headD false) (fill q x.tail Z)

private def loss (q : DeletionRate) (c : Codes k i) (x : Word) (Z : Law (BitWord k)) :=
  q.s * c.predictor.cost (predLaw q i x Z) + (c.selector x).cost (flagLaw q x Z)

private def drift (q : DeletionRate) (V : Potential k) (x : Word) (Z : Law (BitWord k)) :=
  (∑ z, (coin q (x.getLastD false) Z).mass z * V x.dropLast z) -
    ∑ z, Z.mass z * V x.tail z

/-- The row is in nats, before subtracting `binEntropy q.s`. The raw
edge `x = b :: w` determines both the action and the leaf. -/
def bellmanRow (q : DeletionRate) (c : Codes k i) (V : Potential k)
    (x : Word) (z : BitWord k) :=
  loss q c x (Law.point z) + drift q V x (Law.point z)

private theorem combine_rows (q : DeletionRate) (c d : Codes k i) (V W : Potential k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    ∃ (u : Codes k i) (H : Potential k), ∀ x z,
      bellmanRow q u H x z ≤ a*bellmanRow q c V x z + b*bellmanRow q d W x z := by
  refine ⟨⟨c.predictor.combine d.predictor ha hb h,
    fun x => (c.selector x).combine (d.selector x) ha hb h⟩,fun w t => a*V w t + b*W w t,?_⟩
  intro x z
  have he : drift q (fun w t => a*V w t + b*W w t) x (Law.point z) =
      a*drift q V x (Law.point z) + b*drift q W x (Law.point z) := by
    simp only [drift,mul_add,sum_add_distrib,mul_sub,mul_sum]
    simp only [mul_left_comm a, mul_left_comm b]
    ring
  simp only [bellmanRow,loss,he]
  linarith only [mul_le_mul_of_nonneg_left (Code.convex (predLaw q i x (Law.point z))
      c.predictor d.predictor ha hb h) q.s_pos.le,
    Code.convex (flagLaw q x (Law.point z)) (c.selector x) (d.selector x) ha hb h]

private theorem row_mix (q : DeletionRate) (c : Codes k i) (V : Potential k)
    (x : Word) (Z : Law (BitWord k)) :
    (∑ z, Z.mass z * bellmanRow q c V x z) = loss q c x Z + drift q V x Z := by
  have he : Z.mix Law.point = Z := by ext z; simp [Law.mix,Law.point]
  have hp : predLaw q i x Z = Z.mix (fun z => predLaw q i x (Law.point z)) := by
    conv => lhs; rw [← he]
    simp only [predLaw,fill_mix,Law.map_mix]
  have hm : flagLaw q x Z = Z.mix (fun z => flagLaw q x (Law.point z)) := by
    conv => lhs; rw [← he]
    simp only [flagLaw,fill_mix,tag,Law.map_mix,Law.blend_mix]
  have ht (b) : coin q b Z = Z.mix (fun z => coin q b (Law.point z)) := by
    conv => lhs; rw [← he]
    simp only [coin,Law.map_mix,Law.blend_mix]
  have hV (z : BitWord k) : ∑ t, (Law.point z).mass t * V x.tail t = V x.tail z := by
    simp [Law.point]
  simp only [bellmanRow,loss,drift,Code.cost,hp,hm,ht,Law.mix_expectation,hV,mul_add,
    mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,mul_left_comm q.s]

private def net (q : DeletionRate) (e : Word → ℝ) (Z : Word → Law (BitWord k))
    (w : Word) (z : BitWord k) :=
  (e (w++[false]) * (coin q false (Z (w++[false]))).mass z +
    e (w++[true]) * (coin q true (Z (w++[true]))).mass z) -
  (e (false::w) * (Z (false::w)).mass z + e (true::w) * (Z (true::w)).mass z)

private theorem average (q : DeletionRate) (L : ℕ) (e : Word → ℝ) (Z : Word → Law (BitWord k))
    (c : Codes k i) (V : Potential k) :
    (∑ x ∈ words (L+1), e x * ∑ z, (Z x).mass z * bellmanRow q c V x z) =
      (∑ x ∈ words (L+1), e x * loss q c x (Z x)) +
        ∑ w ∈ words L, ∑ z, net q e Z w z * V w z := by
  simp_rw [row_mix]
  simp only [mul_add,sum_add_distrib]
  congr 1
  simp only [drift,mul_sub,sum_sub_distrib]
  rw [sum_words_snoc,sum_words_succ,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  have drop (a : Bool) : (w++[a]).dropLast = w := by simp
  simp only [List.getLastD_concat,drop,List.tail_cons,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold net; ring

private theorem flow_loss (q : DeletionRate) (μ : StationaryLaw) (L : ℕ)
    (Z : Word → Law (BitWord k)) (c : Codes k i) :
    (∑ x ∈ words (L+1), μ x * loss q c x (Z x)) =
      q.s*c.predictor.cost ((marks μ L i (seen q Z)).map unpack) +
      μ.mean (L+1) (fun x => (c.selector x).cost (flagLaw q x (Z x))) := by
  change μ.mean (L+1) (fun x => loss q c x (Z x)) = _
  rw [show (fun x => loss q c x (Z x)) =
      (fun x => q.s * c.predictor.cost (predLaw q i x (Z x)) +
        (c.selector x).cost (flagLaw q x (Z x))) from rfl,
    avg_add,avg_mul,mean_fn,marks,Law.map_mix]
  simp only [Code.cost,Law.mix_expectation,predLaw,seen]

private theorem flow_lower (q : DeletionRate) (μ : StationaryLaw) (L : ℕ)
    (Z : Word → Law (BitWord k)) (c : Codes k i) :
    reward q μ L (i+1) Z * log 2 + binEntropy q.s ≤
      ∑ x ∈ words (L+1), μ x * loss q c x (Z x) := by
  rw [flow_loss,reward,Nat.add_sub_cancel,div_mul_cancel₀ _ log_two.ne',sub_add_eq_add_sub,
    sub_add_cancel]
  apply add_le_add
  · rw [← unpack_entropy]
    exact mul_le_mul_of_nonneg_left (Code.lower ..) q.s_pos.le
  · exact avg_mono μ _ fun x _ => Code.lower (flagLaw q x (Z x)) _

private theorem flow_near (q : DeletionRate) (μ : StationaryLaw) (i L : ℕ)
    (Z : Word → Law (BitWord k)) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Codes k i, (∑ x ∈ words (L+1), μ x * loss q c x (Z x)) ≤
      reward q μ L (i+1) Z * log 2 + binEntropy q.s + ε := by
  obtain ⟨p,hp⟩ := Code.near ((marks μ L i (seen q Z)).map unpack) (half_pos he)
  rw [unpack_entropy] at hp
  choose m hm using fun x => Code.near (flagLaw q x (Z x)) (half_pos he)
  have hm' : μ.mean (L+1) (fun x => (m x).cost (flagLaw q x (Z x))) ≤
      maskMean q μ L Z + ε/2 := by
    rw [maskMean,← avg_const μ (L+1) (ε/2),← avg_add]
    exact avg_mono μ _ fun x _ => hm x
  refine ⟨⟨p,m⟩,?_⟩
  rw [flow_loss,reward,Nat.add_sub_cancel,div_mul_cancel₀ _ log_two.ne']
  dsimp only
  linarith only [hm',mul_le_mul_of_nonneg_left hp q.s_pos.le,
    mul_le_of_le_one_left (half_pos he).le (show q.s ≤ 1 from sub_le_self _ q.pos.le)]

private theorem disintegrate (P : Law (BitWord (L+1) × BitWord k)) :
    ∃ (e : Word → ℝ) (Z : Word → Law (BitWord k)), (∀ x, 0 ≤ e x) ∧
      (∑ x ∈ words (L+1), e x) = 1 ∧ ∀ T : Word → BitWord k → ℝ,
        (∑ u, P.mass u * T (List.ofFn u.1) u.2) =
          ∑ x ∈ words (L+1), e x * ∑ z, (Z x).mass z * T x z := by
  let f (x : Word) (z : BitWord k) := P.mass (pad (L+1) x,z)
  let e (x : Word) := ∑ z, f x z
  have hn x : 0 ≤ e x := sum_nonneg fun _ _ => P.nonneg _
  let Z (x : Word) : Law (BitWord k) := if h : 0 < e x then
    ⟨fun z => f x z / e x,fun _ => div_nonneg (P.nonneg _) h.le,
      by rw [← sum_div]; exact div_self h.ne'⟩ else Law.point (pad k [])
  have hm x z : e x * (Z x).mass z = f x z := by
    rcases (hn x).eq_or_lt with he|hp
    · rw [← he,zero_mul]
      exact le_antisymm (P.nonneg _) ((single_le_sum (f := f x)
        (fun _ _ => P.nonneg _) (mem_univ z)).trans_eq he.symm)
    · simp [Z,hp,mul_div_cancel₀ _ hp.ne']
  have he (T : Word → BitWord k → ℝ) :
      (∑ u, P.mass u * T (List.ofFn u.1) u.2) =
        ∑ x ∈ words (L+1), e x * ∑ z, (Z x).mass z * T x z := by
    have hp (x : BitWord (L+1)) : pad (L+1) (List.ofFn x) = x := by
      funext j
      rw [pad,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt),
        List.getElem_ofFn]
      rfl
    rw [Fintype.sum_prod_type,← sum_words_fn]
    simp only [mul_sum,← mul_assoc,hm]
    simp only [f,hp]
  refine ⟨e,Z,hn,?_,he⟩
  simpa only [mul_one,Law.total] using (he (fun _ _ => 1)).symm

private theorem realize {e : Word → ℝ} {Z : Word → Law (BitWord k)}
    (hn : ∀ x, 0 ≤ e x) (ht : ∑ x ∈ words (L+1), e x = 1)
    (h : ∀ w : Word, w.length = L → ∀ z, net q e Z w z = 0) :
    ∃ μ : StationaryLaw, Balanced q L μ Z ∧ ∀ x : Word, x.length = L+1 → μ x = e x := by
  have hb (w : Word) (hw : w.length = L) :
      e (false::w) + e (true::w) = e (w++[false]) + e (w++[true]) := by
    have hs := sum_congr (s₁ := univ) rfl fun z _ => (sub_eq_zero.mp (h w hw z)).symm
    simpa only [sum_add_distrib,← mul_sum,Law.total,mul_one] using hs
  obtain ⟨μ,hμ⟩ := extend_edges L e hn ht hb
  refine ⟨μ,fun w hw z => ?_,hμ⟩
  rw [hμ _ (by simp [hw]),hμ _ (by simp [hw]),hμ _ (by simp [hw]),hμ _ (by simp [hw])]
  exact (sub_eq_zero.mp (h w hw z)).symm

/-- Worst-row certificates in bits per raw site, without tilts or charges. -/
def RowBound (q : DeletionRate) (k L K : ℕ) (r : ℝ) : Prop :=
  ∃ (c : Codes k (K-1)) (V : Potential k), ∀ x : Word, x.length = L+1 → ∀ z,
    bellmanRow q c V x z ≤ r*log 2 + binEntropy q.s

def primal (q : DeletionRate) (k L K : ℕ) := sInf {r | RowBound q k L K r}

private theorem weak_dual {r : ℝ} (hr : RowBound q (k+1) L (i+1) r) :
    U q (k+1) L (i+1) ≤ r := by
  obtain ⟨c,V,hc⟩ := hr
  obtain ⟨ν,_⟩ := exists_optimal q
  unfold U
  refine csSup_le ?_ ?_
  · exact ⟨_,ν,_,physical_balanced q ν k L,rfl⟩
  rintro _ ⟨μ,Z,hb,rfl⟩
  have ht : (∑ x ∈ words (L+1), μ x * ∑ z, (Z x).mass z * bellmanRow q c V x z) ≤
      r*log 2 + binEntropy q.s := by
    rw [← avg_const μ (L+1) (r*log 2 + binEntropy q.s)]
    apply avg_mono
    intro x hx
    have hu := sum_le_sum (s := univ) fun z _ =>
      mul_le_mul_of_nonneg_left (hc x hx z) ((Z x).nonneg z)
    simpa only [← sum_mul,Law.total,one_mul] using hu
  have hz : ∑ w ∈ words L, ∑ z, net q μ Z w z * V w z = 0 := by
    refine sum_eq_zero fun w hw => sum_eq_zero fun z _ => ?_
    rw [net,hb w (mem_words.mp hw) z,sub_self,zero_mul]
  rw [average,hz,add_zero] at ht
  exact (mul_le_mul_iff_left₀ log_two).mp
    (le_of_add_le_add_right ((flow_lower q μ L Z c).trans ht))

private theorem certificate (q : DeletionRate) (L : ℕ) (hi : i ≤ k+1) (hk : k ≤ i)
    {r : ℝ} (hr : U q (k+1) L (i+1) < r) : RowBound q (k+1) L (i+1) r := by
  classical
  by_contra hn
  let R := r*log 2 + binEntropy q.s
  let T (p : Codes (k+1) i × Potential (k+1)) (u : BitWord (L+1) × BitWord (k+1)) :=
    bellmanRow q p.1 p.2 (List.ofFn u.1) u.2
  have hc : ∀ p t, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∃ u, ∀ x, T u x ≤ a*T p x + b*T t x := by
    intro p t a b ha hb he
    obtain ⟨c,V,h⟩ := combine_rows q p.1 t.1 p.2 t.2 ha hb he
    exact ⟨(c,V),fun x => h _ _⟩
  have hnot : ¬ ∃ p, ∀ u, T p u < R := by
    rintro ⟨p,hp⟩
    apply hn
    refine ⟨p.1,p.2,fun x hx z => ?_⟩
    induction x using List.ofFnRec with
    | h n x =>
      rw [List.length_ofFn] at hx
      subst n
      exact (hp (x,z)).le
  obtain ⟨P,hP⟩ := separate T hc R hnot
  obtain ⟨e,Z,he,ht,hZ⟩ := disintegrate P
  have hu (c : Codes (k+1) i) (V : Potential (k+1)) :
      R ≤ (∑ x ∈ words (L+1), e x * loss q c x (Z x)) +
        ∑ w ∈ words L, ∑ z, net q e Z w z * V w z := by
    rw [← average,← hZ]
    exact hP (c,V)
  have hz (w : Word) (hw : w.length = L) (z : BitWord (k+1)) : net q e Z w z = 0 := by
    by_contra h
    let c : Codes (k+1) i := default
    let M := ∑ x ∈ words (L+1), e x * loss q c x (Z x)
    let y := (R-M-1) / net q e Z w z
    have hy : net q e Z w z * y = R-M-1 := mul_div_cancel₀ _ h
    have h' := hu c (fun v t => if v=w then (if t=z then y else 0) else 0)
    simp only [mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,
      ite_true,mem_words,hw] at h'
    change R ≤ M + net q e Z w z * y at h'
    linarith only [hy,h']
  obtain ⟨μ,hb,hμ⟩ := realize he ht hz
  have hm : reward q μ L (i+1) Z ≤ U q (k+1) L (i+1) := by
    unfold U
    refine le_csSup ?_ ?_
    · refine ⟨A q (k+1) + error q (k+1) L,?_⟩
      rintro _ ⟨ν,W,_,rfl⟩
      exact reward_upper q ν L W hi hk
    · exact ⟨μ,Z,hb,rfl⟩
  apply hr.not_ge
  refine le_trans ?_ hm
  apply (mul_le_mul_iff_left₀ log_two).mp
  suffices r*log 2 + binEntropy q.s ≤
      reward q μ L (i+1) Z * log 2 + binEntropy q.s by linarith only [this]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c,hc'⟩ := flow_near q μ i L Z hε
  have ha := hu c 0
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at ha
  have heq : (∑ x ∈ words (L+1), e x * loss q c x (Z x)) =
      ∑ x ∈ words (L+1), μ x * loss q c x (Z x) :=
    sum_congr rfl fun x hx => by rw [hμ x (mem_words.mp hx)]
  exact ha.trans (heq.le.trans hc')

/-- Exact optimization identity: the infimum over positive normalized
codes and unrestricted potentials equals the balanced-flow supremum. -/
theorem primal_eq (q : DeletionRate) {k K : ℕ} (hk : 0 < k) (L : ℕ)
    (hK : K = k ∨ K = k+1) : primal q k L K = U q k L K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have hc {r : ℝ} (h : U q (k+1) L (i+1) < r) :=
    certificate q L (i := i) (k := k) (by omega) (by omega) h
  have hb : BddBelow {r | RowBound q (k+1) L (i+1) r} :=
    ⟨U q (k+1) L (i+1),fun _ hr => weak_dual (k := k) (i := i) hr⟩
  unfold primal
  refine le_antisymm (le_of_forall_pos_le_add fun _ he =>
    csInf_le hb (hc (lt_add_of_pos_right _ he))) (le_csInf ?_ ?_)
  · exact ⟨_,hc (lt_add_of_pos_right _ zero_lt_one)⟩
  · exact fun _ hr => weak_dual (k := k) (i := i) hr

theorem primal_sandwich (q : DeletionRate) {k K : ℕ} (hk : 0 < k) (L : ℕ)
    (hK : K = k ∨ K = k+1) :
    A q K ≤ primal q k L K ∧ primal q k L K ≤ A q k + error q k L := by
  rw [primal_eq q hk L hK]
  exact sandwich q hk L hK

theorem primal_exponential_iff (q : DeletionRate) {K : ℕ → ℕ}
    (hK : ∀ k, K k = k ∨ K k = k+1) :
    Exponential (fun k => primal q k (lookahead q k) (K k) -
      operationalCapacity q.d q.pos.le q.lt_one.le) ↔ Exponential (fun k => A q k - C q) := by
  rw [operational_eq_infoRate,← exponential_iff q hK]
  constructor <;> rintro ⟨M,c,hM,hc,h⟩ <;> refine ⟨M,c,hM,hc,?_⟩ <;>
    filter_upwards [h,eventually_gt_atTop 0] with k hk hk' <;>
    simpa only [diagonal,primal_eq q hk' _ (hK k)] using hk

end
end DeletionCapacity.Structural.CausalBellman
