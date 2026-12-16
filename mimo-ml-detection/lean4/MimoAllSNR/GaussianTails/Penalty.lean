import MimoAllSNR.GaussianTails.Box
import MimoAllSNR.LineSweep

/-! Singular-value penalties of `paper/paper.tex`, §3.  Indices here are zero-based:
`gain H i` is `n` times singular value `i+1` of the normalized matrix.
Use a dyadic cover rather than a joint density. -/

noncomputable section

open Filter Finset MeasureTheory Real
open scoped RealInnerProductSpace NNReal ENNReal Topology

namespace MimoAllSNR.GaussianTails.Penalty

variable {n p l : ℕ}

/-! ### Min-max comparison without choosing a measurable frame -/

theorem singular_compare_isometry (T S : Box.Lin p n) (Q : Vec p ≃ₗᵢ[ℝ] Vec p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, ‖T (Q x)‖ ≤ a * ‖S x‖ + b * ‖x‖) (k : ℕ) :
    T.singularValues k ≤ a * S.singularValues k + b := by
  by_cases hk : p ≤ k
  · have hd : Module.finrank ℝ (Vec p) ≤ k := by simpa using hk
    rw [T.singularValues_of_finrank_le hd, S.singularValues_of_finrank_le hd, mul_zero, zero_add]
    exact hb
  obtain ⟨U, hi, hw⟩ := Box.weakFrame_of_singular (T := S)
    (a := fun _ : Fin (p - k) => S.singularValues k) (by omega)
    (fun i => S.singularValues_antitone (by omega))
  let j := fun i : Fin (p - k - 1) => (⟨k + 1 + i.val, by omega⟩ : Fin p)
  let f : Box.Lin (p - k) (p - k - 1) :=
    { toFun := fun x => WithLp.toLp 2 fun i => ⟪Tail.rightBasis T (j i), Q (U x)⟫
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have hf : f.ker ≠ ⊥ := f.ker_ne_bot_of_finrank_lt (by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have he : ‖U x‖ = ‖x‖ := (U.isometryOfInner hi).norm_map x
  have ht : T.singularValues k * ‖Q (U x)‖ ≤ ‖T (Q (U x))‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, ← (Tail.rightBasis T).sum_sq_inner_right, mul_sum, Tail.singular_energy]
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt i.val k with hik | hik
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone hik) 2) (sq_nonneg _)
    let m : Fin (p - k - 1) := ⟨i.val - k - 1, by omega⟩
    have hj : j m = i := Fin.ext (by dsimp [j, m]; omega)
    have h0 : ⟪Tail.rightBasis T (j m), Q (U x)⟫ = 0 :=
      congrArg (fun v : Vec (p - k - 1) => v m) (LinearMap.mem_ker.mp hx)
    rw [hj] at h0
    simp [h0]
  have hs : ‖S (U x)‖ ≤ S.singularValues k * ‖x‖ := by
    refine (hw x).trans_eq ?_
    rw [show Box.mult (fun _ => S.singularValues k) x = S.singularValues k • x by rfl,
      norm_smul, Real.norm_of_nonneg (S.singularValues_nonneg k)]
  have hu := (ht.trans (h (U x))).trans (add_le_add_left (mul_le_mul_of_nonneg_left hs ha) _)
  rw [Q.norm_map, he, ← mul_assoc, ← add_mul] at hu
  exact le_of_mul_le_mul_right hu (norm_pos_iff.mpr hx₀)

theorem singular_compare (T S : Box.Lin p n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, ‖T x‖ ≤ a * ‖S x‖ + b * ‖x‖) (k : ℕ) :
    T.singularValues k ≤ a * S.singularValues k + b :=
  singular_compare_isometry T S (LinearIsometryEquiv.refl ℝ _) ha hb h k

theorem singular_rot (H : Fin n → Vec p) (Q : Rotation p) (k : ℕ) :
    (channel (rot Q ∘ H)).toLinearMap.singularValues k =
      (channel H).toLinearMap.singularValues k := by
  have he (x : Vec p) : channel (rot Q ∘ H) (rot Q x) = channel H x := by
    ext i
    exact (rot Q).inner_map_map x (H i)
  apply le_antisymm
  · simpa only [one_mul, add_zero] using
      singular_compare_isometry (channel (rot Q ∘ H)).toLinearMap (channel H).toLinearMap
        (rot Q) zero_le_one le_rfl (fun x => by simp [he]) k
  · simpa only [one_mul, add_zero] using
      singular_compare_isometry (channel H).toLinearMap (channel (rot Q ∘ H)).toLinearMap
        (rot Q).symm zero_le_one le_rfl (fun x => by
          simp only [ContinuousLinearMap.coe_coe, one_mul, zero_mul, add_zero]
          rw [← he, LinearIsometryEquiv.apply_symm_apply]) k

theorem singular_lipschitz (k : ℕ) :
    LipschitzWith 1 (fun T : Vec p →L[ℝ] Vec n => T.toLinearMap.singularValues k) := by
  have h (T S : Vec p →L[ℝ] Vec n) :
      T.toLinearMap.singularValues k - S.toLinearMap.singularValues k ≤ ‖T - S‖ := by
    rw [sub_le_iff_le_add', ← one_mul (S.toLinearMap.singularValues k)]
    refine singular_compare _ _ zero_le_one (norm_nonneg _) (fun x => ?_) k
    rw [one_mul, add_comm]
    exact sub_le_iff_le_add.mp ((norm_sub_norm_le (T x) (S x)).trans
      (ContinuousLinearMap.le_opNorm (T - S) x))
  refine LipschitzWith.of_dist_le_mul fun T S => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by rw [neg_le, neg_sub, norm_sub_rev]; exact h S T, h T S⟩

def gain (H : Fin n → Vec p) (i : ℕ) :=
  √n * (channel H).toLinearMap.singularValues (p - 1 - i)

@[fun_prop] theorem continuous_gain (i : ℕ) :
    Continuous (fun H : Fin n → Vec p => gain H i) :=
  continuous_const.mul ((singular_lipschitz (p - 1 - i)).continuous.comp continuous_channel)

theorem gain_nonneg (H : Fin n → Vec p) (i : ℕ) : 0 ≤ gain H i :=
  mul_nonneg (sqrt_nonneg _) (LinearMap.singularValues_nonneg _ _)

theorem gain_mono (H : Fin n → Vec p) : Monotone (gain H) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    ((channel H).toLinearMap.singularValues_antitone (Nat.sub_le_sub_left h _)) (sqrt_nonneg _)

theorem gain_rot (H : Fin n → Vec p) (Q : Rotation p) (i : ℕ) :
    gain (rot Q ∘ H) i = gain H i := by rw [gain, singular_rot, gain]

theorem gain_normalized (H : Fin n → Vec p) (hn : 0 < n) (T : Box.Lin p n)
    (hT : ∀ v, T v = (√n)⁻¹ • channel H v) (i : ℕ) :
    gain H i = n * T.singularValues (p - 1 - i) := by
  let S := (channel H).toLinearMap
  have hs (x) : ‖T x‖ = (√n)⁻¹ * ‖S x‖ := by
    rw [hT, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  have h₁ := singular_compare T S (by positivity : 0 ≤ (√n)⁻¹) le_rfl
    (fun x => by rw [hs, zero_mul, add_zero]) (p - 1 - i)
  have h₂ := singular_compare S T (sqrt_nonneg (n : ℝ)) le_rfl
    (fun x => by rw [hs, mul_inv_cancel_left₀ (by positivity), zero_mul, add_zero]) (p - 1 - i)
  rw [add_zero] at h₁ h₂
  have he := le_antisymm h₂ ((le_inv_mul_iff₀ (by positivity)).mp h₁)
  change √n * S.singularValues _ = _
  rw [he, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

def degree (i : ℕ) := 2 * i + 4

theorem gain_box (hd : p + 3 = n) (hlp : l ≤ p) {d : Fin l → ℝ} (hd' : ∀ i, 0 < d i) :
    (rows n p).real {H | ∀ i : Fin l, gain H i ≤ d i} ≤
      ∏ i, (Box.constant / l * d i) ^ degree i := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hn : 0 < n := by omega
  have hc := Box.constant_pos
  let a := fun i => d i / √n
  have ha (i) : 0 < a i := by have := hd' i; unfold a; positivity
  refine (measureReal_mono ?_).trans ((Box.singular_box ha hl hlp (by omega : p ≤ n)).trans ?_)
  · intro H h i
    exact (le_div_iff₀' (by positivity)).mpr (h i)
  refine prod_le_prod₀ (fun i _ => by have := ha i; positivity) fun i _ => ?_
  rw [show Box.power (n - p) i = degree i by unfold Box.power degree; omega]
  have := hd' i
  refine pow_le_pow_left₀ (by have := ha i; positivity) (le_trans ?_ (le_of_eq
    (show Box.constant * √n / l * a i = Box.constant / l * d i by unfold a; field_simp))) _
  have := ha i
  gcongr
  omega

theorem gain_pos_ae (hd : p + 3 = n) (hp : 0 < p) :
    ∀ᵐ H ∂rows n p, 0 < gain H 0 := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  have ht : Tendsto (fun r : ℝ => (Box.constant * r) ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := Box.constant)).mul h).pow 4
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  refine le_trans (measureReal_mono ?_) ((gain_box hd hp
    (d := fun _ : Fin 1 => r) (fun _ => hr')).trans_eq ?_)
  · intro H h i
    rw [Fin.eq_zero i]
    exact (le_of_not_gt h).trans hr'.le
  · simp [degree]

/-! ### Integrating a countable cover -/

private theorem integral_cover {α J : Type} [MeasurableSpace α] [Countable J]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {E : J → Set α} (he : ∀ j, MeasurableSet (E j))
    {B : J → ℝ} (hb : ∀ j, 0 ≤ B j) (h : ∀ x, f x ≠ 0 → ∃ j, x ∈ E j ∧ f x ≤ B j)
    {C : ℝ} (hs : ∀ s : Finset J, ∑ j ∈ s, B j * μ.real (E j) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  let g := fun j => (E j).indicator (fun _ => ENNReal.ofReal (B j))
  have hg (j) : Measurable (g j) := measurable_const.indicator (he j)
  have ho : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans (lintegral_mono (g := fun x => ∑' j, g j x) ?_) ?_
    · intro x
      by_cases hx : f x = 0
      · simp [hx]
      obtain ⟨j, hj, hj'⟩ := h x hx
      refine le_trans ?_ (ENNReal.le_tsum (f := fun j => g j x) j)
      rw [show g j x = ENNReal.ofReal (B j) from Set.indicator_of_mem hj _]
      exact ENNReal.ofReal_le_ofReal hj'
    rw [lintegral_tsum (fun j => (hg j).aemeasurable), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => le_trans ?_ (ENNReal.ofReal_le_ofReal (hs s))
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hb j) measureReal_nonneg]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    unfold g
    rw [lintegral_indicator_const (he j), ENNReal.ofReal_mul (hb j), ofReal_measureReal]
  have hf' : 0 ≤ᵐ[μ] f := ae_of_all _ hf₀
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf').mpr
      (ho.trans_lt ENNReal.ofReal_lt_top)⟩
  have hc : 0 ≤ C := by simpa using hs ∅
  rw [integral_eq_lintegral_of_nonneg_ae hf' hi.aestronglyMeasurable]
  exact ⟨hi, (ENNReal.toReal_mono ENNReal.ofReal_ne_top ho).trans_eq (ENNReal.toReal_ofReal hc)⟩

private theorem geometric (s : Finset ℕ) : ∑ j ∈ s, (1 / 2 : ℝ) ^ j ≤ 2 := by
  refine le_trans (Summable.sum_le_tsum _ (fun _ _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem geometric_cells (s : Finset (Fin l → ℕ)) :
    ∑ j ∈ s, ∏ i, (1 / 2 : ℝ) ^ j i ≤ 2 ^ l := by
  let t := fun i => s.image (fun j => j i)
  have hi : s ⊆ Fintype.piFinset t :=
    fun j hj => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun j => j i) hj
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [← prod_univ_sum t (fun _ j => (1 / 2 : ℝ) ^ j)]
  simpa using prod_le_prod₀ (s := univ) (f := fun i => ∑ j ∈ t i, (1 / 2 : ℝ) ^ j)
    (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun i _ => geometric (t i))

/-! ### Dyadic cells for the first `l` ordered gains -/

def gamma := (8 * Box.constant)⁻¹

theorem gamma_pos : 0 < gamma := by have := Box.constant_pos; unfold gamma; positivity

def factor (H : Fin n → Vec p) (i : ℕ) :=
  max 1 (gamma * (i + 1 : ℝ) / gain H i)

def weight (β : ℕ → ℝ) (H : Fin n → Vec p) := ∏ i ∈ range p, factor H i ^ β i

def gated (β : ℕ → ℝ) (b : ℝ) (H : Fin n → Vec p) :=
  {G | gain G 1 ≤ b}.indicator (weight β) H

theorem factor_one_le (H : Fin n → Vec p) (i : ℕ) : 1 ≤ factor H i := le_max_left _ _

theorem weight_nonneg (β : ℕ → ℝ) (H : Fin n → Vec p) : 0 ≤ weight β H :=
  prod_nonneg fun i _ => Real.rpow_nonneg (zero_le_one.trans (factor_one_le H i)) _

theorem gated_nonneg (β : ℕ → ℝ) (b : ℝ) (H : Fin n → Vec p) : 0 ≤ gated β b H :=
  Set.indicator_nonneg (fun G _ => weight_nonneg β G) H

@[fun_prop] theorem measurable_factor (i : ℕ) :
    Measurable (fun H : Fin n → Vec p => factor H i) :=
  measurable_const.max (measurable_const.div (continuous_gain i).measurable)

theorem measurable_gated (β : ℕ → ℝ) (b : ℝ) :
    Measurable (gated (n := n) (p := p) β b) := by
  exact (show Measurable (weight (n := n) (p := p) β) by unfold weight; fun_prop).indicator
    (measurableSet_le (continuous_gain 1).measurable measurable_const)

private def cut (b : ℝ) (i : ℕ) := if i < 2 then min 1 (b / gamma) else 1

private theorem cut_bounds {b : ℝ} (hb : 0 < b) (i : ℕ) : 0 < cut b i ∧ cut b i ≤ 1 := by
  have := gamma_pos
  unfold cut
  split
  · exact ⟨by positivity, min_le_left _ _⟩
  · exact ⟨one_pos, le_rfl⟩

private def drop (b : ℝ) (i j : ℕ) := cut b i * (1 / 2 : ℝ) ^ j

private theorem drop_pos {b : ℝ} (hb : 0 < b) (i j : ℕ) : 0 < drop b i j :=
  mul_pos (cut_bounds hb i).1 (by positivity)

private def cell (n p : ℕ) (b : ℝ) (j : Fin l → ℕ) : Set (Fin n → Vec p) :=
  {H | ∀ i : Fin l, gain H i ≤ gamma * l * drop b i (j i)}

private theorem measurable_cell (n p : ℕ) (b : ℝ) (j : Fin l → ℕ) :
    MeasurableSet (cell n p b j) := by
  rw [cell, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (continuous_gain i).measurable measurable_const

private def cost (β : ℕ → ℝ) (b : ℝ) (j : Fin l → ℕ) :=
  ∏ i : Fin l, (2 / drop b i (j i)) ^ β i

private theorem cost_nonneg (β : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (j : Fin l → ℕ) :
    0 ≤ cost β b j :=
  prod_nonneg fun (i : Fin l) _ =>
    Real.rpow_nonneg (div_nonneg (by norm_num) (drop_pos hb i (j i)).le) _

private def band (β : ℕ → ℝ) (b : ℝ) (l : ℕ) (H : Fin n → Vec p) :=
  (cell n p b (fun _ : Fin l => 0)).indicator (fun G => ∏ i : Fin l, factor G i ^ β i) H

private theorem band_nonneg (β : ℕ → ℝ) (b : ℝ) (l : ℕ) (H : Fin n → Vec p) :
    0 ≤ band β b l H := by
  apply Set.indicator_nonneg
  intro G _
  exact prod_nonneg fun (i : Fin l) _ =>
    Real.rpow_nonneg (zero_le_one.trans (factor_one_le G i)) _

private theorem measurable_band (β : ℕ → ℝ) (b : ℝ) (l : ℕ) :
    Measurable (band (n := n) (p := p) β b l) := by
  unfold band
  exact Measurable.indicator (by fun_prop) (measurable_cell _ _ _ _)

private theorem choose_level {b : ℝ} (hb : 0 < b) (H : Fin n → Vec p) (i : Fin l)
    (hi : gain H i ≤ gamma * l * cut b i) :
    ∃ j, gain H i ≤ gamma * l * drop b i j ∧ factor H i ≤ 2 / drop b i j := by
  have hg := gamma_pos
  have hl := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hc, hc'⟩ := cut_bounds hb i
  rcases (gain_nonneg H i).eq_or_lt with h | h
  · refine ⟨0, by simpa [drop] using hi, ?_⟩
    rw [factor, ← h, div_zero, max_eq_left zero_le_one, drop, pow_zero, mul_one,
      le_div_iff₀ hc, one_mul]
    linarith only [hc']
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos h (by positivity : 0 < gamma * l * cut b i)) ((div_le_one (by positivity)).mpr hi)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [lt_div_iff₀ (by positivity), pow_succ] at hj
  rw [div_le_iff₀ (by positivity)] at hj'
  have hd := drop_pos hb i j
  refine ⟨j, by unfold drop; linarith only [hj'], max_le ?_ ?_⟩
  · rw [le_div_iff₀ hd, one_mul]
    exact (mul_le_of_le_one_right hc.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (hc'.trans (by norm_num))
  rw [div_le_div_iff₀ h hd]
  have hi' : (i.val : ℝ) + 1 ≤ l := by exact_mod_cast i.isLt
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hg.le) hd.le).trans ?_
  unfold drop
  linarith only [hj]

def Admissible (p : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ i < p, 0 ≤ β i ∧ β i + 1 ≤ degree i

private theorem band_cover {β : ℕ → ℝ} (hβ : Admissible p β) {b : ℝ} (hb : 0 < b)
    (hl : l ≤ p) (H : Fin n → Vec p) (hH : band β b l H ≠ 0) :
    ∃ j : Fin l → ℕ, H ∈ cell n p b j ∧ band β b l H ≤ cost β b j := by
  have hm : H ∈ cell n p b (fun _ : Fin l => 0) := by
    by_contra h
    exact hH (Set.indicator_of_notMem h _)
  choose j hj hk using fun i : Fin l => choose_level hb H i (by simpa [drop] using hm i)
  refine ⟨j, hj, ?_⟩
  rw [band, Set.indicator_of_mem hm]
  exact prod_le_prod₀ (fun (i : Fin l) _ =>
    Real.rpow_nonneg (zero_le_one.trans (factor_one_le H i)) _)
    fun i _ => Real.rpow_le_rpow (zero_le_one.trans (factor_one_le H i)) (hk i)
      (hβ i (i.isLt.trans_le hl)).1

private theorem charge {d : ℕ} (hd : 1 ≤ d) {β c : ℝ} (hβ : β + 1 ≤ d) (hc : 0 < c)
    (j : ℕ) :
    (2 / (c * (1 / 2) ^ j)) ^ β * (Box.constant * gamma * (c * (1 / 2) ^ j)) ^ d ≤
      (1 / 4 : ℝ) * c ^ ((d : ℝ) - β) * (1 / 2) ^ j := by
  let z := c * (1 / 2) ^ j
  have hz : 0 < z := by unfold z; positivity
  have he : Box.constant * gamma = 1 / 8 := by
    have := Box.constant_pos
    unfold gamma
    field_simp
  have h₂ : (2 : ℝ) ^ β * (1 / 8) ^ d ≤ 1 / 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show β ≤ d by linarith)
    rw [Real.rpow_natCast] at ht
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1 / 8 : ℝ) ^ d)).trans ?_
    rw [← mul_pow, show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.ne_of_gt hd)
  have hz' : z ^ ((d : ℝ) - β) ≤ c ^ ((d : ℝ) - β) * (1 / 2) ^ j := by
    unfold z
    rw [Real.mul_rpow hc.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (show 1 ≤ (d : ℝ) - β by linarith)).trans_eq
      (Real.rpow_one _)
  rw [he, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₂ hz' (by positivity) (by norm_num))
  rw [Real.div_rpow (by norm_num) hz.le, mul_pow, Real.rpow_sub hz, Real.rpow_natCast]
  ring

private theorem cell_cost (hd : p + 3 = n) (hl : l ≤ p) {β : ℕ → ℝ} (hβ : Admissible p β)
    {b : ℝ} (hb : 0 < b) (j : Fin l → ℕ) :
    cost β b j * (rows n p).real (cell n p b j) ≤
      (1 / 4 : ℝ) ^ l * (∏ i : Fin l, cut b i ^ ((degree i : ℝ) - β i)) *
        ∏ i, (1 / 2 : ℝ) ^ j i := by
  have hg := gamma_pos
  have hr (i : Fin l) : 0 < gamma * l * drop b i (j i) := by
    have := Nat.zero_lt_of_lt i.isLt
    exact mul_pos (by positivity) (drop_pos hb i (j i))
  refine (mul_le_mul_of_nonneg_left (gain_box hd hl hr) (cost_nonneg β hb j)).trans ?_
  rw [cost, ← prod_mul_distrib, show (1 / 4 : ℝ) ^ l = ∏ _ : Fin l, (1 / 4 : ℝ) by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  have := Box.constant_pos
  refine prod_le_prod₀ (fun i _ => by have := drop_pos hb i (j i); positivity) fun i _ => ?_
  have := Nat.zero_lt_of_lt i.isLt
  rw [show Box.constant / l * (gamma * l * drop b i (j i)) =
    Box.constant * gamma * drop b i (j i) by field_simp]
  exact charge (by unfold degree; omega) (hβ i (i.isLt.trans_le hl)).2 (cut_bounds hb i).1 (j i)

/-! ### Summation over the last active penalty -/

def deficit (β : ℕ → ℝ) := (4 - β 0) + (6 - β 1)

private theorem cut_product {β : ℕ → ℝ} (hp : 2 ≤ p) (hβ : Admissible p β)
    {b : ℝ} (hb : 0 < b) (h : 2 ≤ l ∨ gamma ≤ b) :
    ∏ i : Fin l, cut b i ^ ((degree i : ℝ) - β i) ≤ (b / gamma) ^ deficit β := by
  have hg := gamma_pos
  rcases le_or_gt gamma b with he | he
  · have h₁ : 1 ≤ b / gamma := (one_le_div hg).mpr he
    have h₂ : 0 ≤ deficit β := by
      have h₀ := (hβ 0 (by omega)).2
      have h₁' := (hβ 1 (by omega)).2
      norm_num [degree] at h₀ h₁'
      unfold deficit
      linarith
    simpa [cut, min_eq_left h₁] using Real.one_le_rpow h₁ h₂
  have hl := h.resolve_right he.not_ge
  let f := fun i => cut b i ^ ((degree i : ℝ) - β i)
  rw [Fin.prod_univ_eq_prod_range f, ← prod_subset (range_mono hl) (f := f)
    (fun i _ hi => by
      have h' : ¬i < 2 := fun h => hi (mem_range.mpr h)
      unfold f
      rw [cut, ite_eq_right h', Real.one_rpow])]
  have h₁ : b / gamma ≤ 1 := (div_le_one hg).mpr he.le
  rw [deficit, Real.rpow_add (by positivity)]
  norm_num [prod_range_succ, f, cut, min_eq_right h₁, degree]

private theorem band_integral (hd : p + 3 = n) (hp : 2 ≤ p) (hl : l ≤ p) {β : ℕ → ℝ}
    (hβ : Admissible p β) {b : ℝ} (hb : 0 < b) (h : 2 ≤ l ∨ gamma ≤ b) :
    Integrable (band β b l) (rows n p) ∧
    (∫ H, band β b l H ∂rows n p) ≤ (1 / 2 : ℝ) ^ l * (b / gamma) ^ deficit β := by
  have := gamma_pos
  refine integral_cover (measurable_band _ _ _) (band_nonneg _ _ _) (measurable_cell n p b)
    (cost_nonneg β hb) (band_cover hβ hb hl) fun s => ?_
  refine (sum_le_sum fun j _ => cell_cost hd hl hβ hb j).trans ?_
  rw [← mul_sum]
  have hn : 0 ≤ ∏ i : Fin l, cut b i ^ ((degree i : ℝ) - β i) :=
    prod_nonneg fun i _ => Real.rpow_nonneg (cut_bounds hb i).1.le _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (cut_product hp hβ hb h)
    (by positivity : 0 ≤ (1 / 4 : ℝ) ^ l)) (geometric_cells s)
    (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  rw [mul_right_comm, ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]

private def lengths (p : ℕ) (b : ℝ) :=
  (range (p + 1)).filter (fun l => 2 ≤ l ∨ gamma ≤ b)

private theorem last_active (hp : 2 ≤ p) (H : Fin n → Vec p) {b : ℝ} (h : gain H 1 ≤ b) :
    ∃ l ∈ lengths p b, H ∈ cell n p b (fun _ : Fin l => 0) ∧
      ∀ i ∈ range p, i ∉ range l → factor H i = 1 := by
  let S := (range (p + 1)).filter fun l => l = 0 ∨ gain H (l - 1) ≤ gamma * l
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), .inl rfl⟩⟩
  let l := S.max' hs
  obtain ⟨hl, hu⟩ := mem_filter.mp (S.max'_mem hs)
  have hg := gamma_pos
  refine ⟨l, mem_filter.mpr ⟨hl, or_iff_not_imp_right.mpr fun hb => ?_⟩, ?_, ?_⟩
  · refine S.le_max' 2 (mem_filter.mpr ⟨mem_range.mpr (by omega), .inr ?_⟩)
    norm_num
    linarith only [h, hg, not_le.mp hb]
  · intro i
    have hl₀ := Nat.zero_lt_of_lt i.isLt
    have hi := (gain_mono H (show i.val ≤ l - 1 by omega)).trans
      (hu.resolve_left hl₀.ne')
    rw [drop, pow_zero, mul_one, cut]
    split
    case isFalse => simpa using hi
    case isTrue h₂ =>
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ gamma * l), mul_one]
      refine le_min hi (((gain_mono H (show i.val ≤ 1 by omega)).trans h).trans ?_)
      have hb := (gain_nonneg H 1).trans h
      rw [show gamma * l * (b / gamma) = l * b by field_simp]
      exact le_mul_of_one_le_left hb (by exact_mod_cast hl₀)
  · intro i hi hi'
    have hnot : i + 1 ∉ S := fun hm => hi' (mem_range.mpr (S.le_max' (i + 1) hm))
    have hi₀ : gamma * (i + 1 : ℝ) < gain H i := by
      by_contra! h'
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)),
        .inr (by simpa using h')⟩)
    exact max_eq_left ((div_le_one (lt_trans (by positivity) hi₀)).mpr hi₀.le)

private theorem sum_bands (β : ℕ → ℝ) (b : ℝ) (hp : 2 ≤ p) (H : Fin n → Vec p) :
    gated β b H ≤ ∑ l ∈ lengths p b, band β b l H := by
  by_cases h : gain H 1 ≤ b
  · obtain ⟨l, hl, hc, hr⟩ := last_active hp H h
    refine le_trans ?_ (single_le_sum (f := fun l => band β b l H)
      (fun l _ => band_nonneg _ _ _ _) hl)
    rw [gated, Set.indicator_of_mem (show H ∈ {G | gain G 1 ≤ b} from h),
      band, Set.indicator_of_mem hc, weight,
      Fin.prod_univ_eq_prod_range (fun i => factor H i ^ β i)]
    have hlp := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1)
    exact (prod_subset (range_mono hlp) (fun i hi hi' => by rw [hr i hi hi', Real.one_rpow])).ge
  rw [gated, Set.indicator_of_notMem (show H ∉ {G | gain G 1 ≤ b} from h)]
  exact sum_nonneg fun _ _ => band_nonneg _ _ _ _

/-- A uniform moment inequality. One unit of slack per index suffices.
In particular the two lowest powers determine the entire small-`b` gain. -/
theorem moment (hd : p + 3 = n) (hp : 2 ≤ p) {β : ℕ → ℝ} (hβ : Admissible p β)
    {b : ℝ} (hb : 0 < b) :
    Integrable (gated β b) (rows n p) ∧
    (∫ H, gated β b H ∂rows n p) ≤ 2 * (b / gamma) ^ deficit β := by
  have hg := gamma_pos
  have hi (l : ℕ) (hl : l ∈ lengths p b) :=
    band_integral hd hp (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1)) hβ hb
      (mem_filter.mp hl).2
  have hs := integrable_finsetSum _ (fun l hl => (hi l hl).1)
  have ht : Integrable (gated β b) (rows n p) := by
    refine hs.mono' (measurable_gated _ _).aestronglyMeasurable (ae_of_all _ fun H => ?_)
    rw [Real.norm_of_nonneg (gated_nonneg _ _ _)]
    exact sum_bands _ _ hp H
  refine ⟨ht, (integral_mono ht hs (sum_bands _ _ hp)).trans ?_⟩
  rw [integral_finsetSum _ (fun l hl => (hi l hl).1)]
  refine (sum_le_sum (fun l hl => (hi l hl).2)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric _) (by positivity)

def beta (i : ℕ) : ℝ := if i = 0 then 11 / 5 else 6 / 5 * (i + 1 : ℝ) + 2

theorem beta_admissible (p : ℕ) : Admissible p beta := by
  intro i _
  by_cases h : i = 0
  · norm_num [beta, h, degree]
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  simp only [beta, ite_eq_right h, degree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith

/-- Equation (4) of `paper/paper.tex`, with `b = n a` in the paper's notation. -/
theorem all_rho (hd : p + 3 = n) (hp : 2 ≤ p) {b : ℝ} (hb : 0 < b) :
    Integrable (gated beta b) (rows n p) ∧
    (∫ H, gated beta b H ∂rows n p) ≤ 2 * (b / gamma) ^ (17 / 5 : ℝ) := by
  rw [← show deficit beta = 17 / 5 by norm_num [deficit, beta]]
  exact moment hd hp (beta_admissible p) hb

theorem linear_powers (hd : p + 3 = n) (hp : 2 ≤ p) {b : ℝ} (hb : 0 < b) :
    let β := fun i : ℕ => (i : ℝ) + 2
    Integrable (gated β b) (rows n p) ∧ (∫ H, gated β b H ∂rows n p) ≤ 2 * (b / gamma) ^ 5 := by
  intro β
  have h : Admissible p β := by
    intro i _
    simp only [β, degree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have ht := moment hd hp h hb
  rwa [show deficit β = ((5 : ℕ) : ℝ) by norm_num [deficit, β], Real.rpow_natCast] at ht

/-! ### The discarded-coordinate penalty in §7 -/

def discard (H : Fin n → Vec p) := max 1 (n / gain H (p / 100))

def overhead := max 1 (300 / gamma)

theorem overhead_pos : 0 < overhead := one_pos.trans_le (le_max_left _ _)

theorem discard_ge_one (H : Fin n → Vec p) : 1 ≤ discard H := le_max_left _ _

theorem discard_gap {H : Fin n → Vec p} (hg : 0 < gain H 0) :
    (n : ℝ) ≤ discard H * gain H (p / 100) :=
  (div_le_iff₀ (hg.trans_le (gain_mono H (Nat.zero_le _)))).mp (le_max_right _ _)

private def extra (n i : ℕ) : ℝ := if n ≤ 300 * (i + 1) then 400 else 0

private theorem extra_nonneg (n i : ℕ) : 0 ≤ extra n i := by unfold extra; split <;> norm_num

theorem weight_one_le (H : Fin n → Vec p) {β : ℕ → ℝ} (hβ : ∀ i < p, 0 ≤ β i) :
    1 ≤ weight β H :=
  one_le_prod₀ fun i hi => Real.one_le_rpow (factor_one_le H i) (hβ i (mem_range.mp hi))

private theorem admissible_extra (hn : 300000 ≤ n) :
    Admissible p (fun i => beta i + extra n i) := by
  intro i hi
  obtain ⟨h₀, h₁⟩ := beta_admissible p i hi
  refine ⟨add_nonneg h₀ (extra_nonneg _ _), ?_⟩
  dsimp only [extra]
  split
  · have hi₀ : (999 : ℝ) ≤ i := by exact_mod_cast (show 999 ≤ i by omega)
    simp only [beta, ite_eq_right (show i ≠ 0 by omega), degree, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · rwa [add_zero]

private theorem discard_factor {H : Fin n → Vec p} (hg : 0 < gain H 0)
    {i : ℕ} (hi : i ≤ p / 100) (hi' : n ≤ 300 * (i + 1)) :
    discard H ≤ overhead * factor H i := by
  have h₀ := hg.trans_le (gain_mono H (Nat.zero_le i))
  have hγ := gamma_pos
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (factor_one_le H i)) ?_
  calc
    _ ≤ (n : ℝ) / gain H i := div_le_div_of_nonneg_left (by positivity) h₀ (gain_mono H hi)
    _ ≤ 300 / gamma * (gamma * (i + 1 : ℝ) / gain H i) := by
      rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hγ.ne']
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi') h₀.le
    _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) overhead_pos.le

private theorem discard_charge (hd : p + 3 = n) (hn : 300000 ≤ n)
    {H : Fin n → Vec p} (hg : 0 < gain H 0) :
    discard H ^ p * weight beta H ≤
      overhead ^ p * weight (fun i => beta i + extra n i) H := by
  let I := Ico (p / 200) (p / 100)
  let D := max 1 (discard H / overhead)
  have hd₁ : 1 ≤ D := le_max_left _ _
  have hd₀ : 0 < D := one_pos.trans_le hd₁
  have hI : I ⊆ range p := fun i hi => mem_range.mpr
    ((mem_Ico.mp hi).2.trans_le (Nat.div_le_self _ _))
  have hcard : p ≤ 400 * I.card := by unfold I; rw [Nat.card_Ico]; omega
  have hc : D ^ p ≤ weight (extra n) H := by
    refine (pow_le_pow_right₀ hd₁ hcard).trans ?_
    rw [pow_mul, ← Finset.prod_const]
    refine le_trans ?_ (prod_mono_set_of_one_le₀
      (fun i => Real.one_le_rpow (factor_one_le H i) (extra_nonneg n i)) hI)
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have hi' : n ≤ 300 * (i + 1) := by omega
    rw [extra, ite_eq_left hi', show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hd₀.le (max_le (factor_one_le H i)
      ((div_le_iff₀' overhead_pos).mpr (discard_factor hg hu.le hi'))) _
  have he : weight (fun i => beta i + extra n i) H = weight beta H * weight (extra n) H := by
    unfold weight
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => Real.rpow_add (one_pos.trans_le (factor_one_le H i)) _ _
  have hD : discard H ≤ overhead * D := (div_le_iff₀' overhead_pos).mp (le_max_right _ _)
  rw [he, mul_comm (weight beta H) (weight (extra n) H), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
  refine (pow_le_pow_left₀ (zero_le_one.trans (discard_ge_one H)) hD p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg overhead_pos.le _)

/-! ### Integrating over a Haar rotation at each fixed channel -/

theorem rotation_integral {S : Set (Fin n → Vec p)} (hs : MeasurableSet S)
    {f : (Fin n → Vec p) → ℝ} (hf : Integrable f (rows n p))
    (h : ∀ᵐ H ∂rows n p, (rotations p).real {Q | rot Q ∘ H ∈ S} ≤ f H) :
    (rows n p).real S ≤ ∫ H, f H ∂rows n p := by
  let E := {z : (Fin n → Vec p) × Rotation p | rot z.2 ∘ z.1 ∈ S}
  have he : MeasurableSet E := by
    apply hs.preimage (f := fun z : (Fin n → Vec p) × Rotation p => rot z.2 ∘ z.1)
    exact Measurable.of_eval fun i =>
      measurable_rot_apply (Ω := (Fin n → Vec p) × Rotation p) (q := Prod.snd)
        (v := fun z => z.1 i) measurable_snd ((measurable_pi_apply i).comp measurable_fst)
  have hl : (rows n p).real S ≤ ((rotations p).prod (rows n p)).real (Prod.swap ⁻¹' E) := by
    refine fiber_lower (he.preimage measurable_swap) fun Q => ?_
    exact (rotated_rows (p := n) Q).measureReal_preimage hs.nullMeasurableSet |>.symm.le
  rw [← map_measureReal_apply measurable_swap he, Measure.prod_swap] at hl
  have hi := Measure.integrable_measure_prodMk_left he (measure_ne_top ((rows n p).prod
    (rotations p)) E)
  refine hl.trans (le_trans ?_ (integral_mono_ae hi hf h))
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left he).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _), Measure.prod_apply he]

/-- The `D_*^p` factor in the row estimate costs only a universal exponential.
The gain cutoff `b` is `n` times the normalized second singular value cutoff.
Only `S` must be measurable; no selection of nets or singular bases is made. -/
theorem integrate_rotations (hd : p + 3 = n) (hn : 300000 ≤ n)
    {S : Set (Fin n → Vec p)} (hs : MeasurableSet S) {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (h : ∀ H : Fin n → Vec p, 0 < gain H 0 → gain H 1 ≤ b →
      (rotations p).real {Q | rot Q ∘ H ∈ S} ≤ (A * discard H) ^ p * weight beta H) :
    (rows n p).real ({H | gain H 1 ≤ b} ∩ S) ≤
      (A * overhead) ^ p * (2 * (b / gamma) ^ (17 / 5 : ℝ)) := by
  let β := fun i => beta i + extra n i
  have he : deficit β = 17 / 5 := by
    norm_num [deficit, β, beta, extra, show ¬n ≤ 300 by omega, show ¬n ≤ 600 by omega]
  obtain ⟨hi, hm⟩ := moment hd (by omega) (admissible_extra hn) hb
  rw [← he]
  have hc := mul_nonneg hA overhead_pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (pow_nonneg hc p))
  rw [← integral_const_mul]
  refine rotation_integral ((measurableSet_le (continuous_gain 1).measurable
    measurable_const).inter hs) (hi.const_mul _) ?_
  filter_upwards [gain_pos_ae hd (by omega)] with H hg
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, gain_rot, gated]
  by_cases hu : gain H 1 ≤ b
  · simp only [hu, true_and, Set.indicator_of_mem, Set.mem_ofPred_eq]
    refine (h H hg hu).trans ?_
    rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (discard_charge hd hn hg) (pow_nonneg hA _)
  · simp [hu]

end MimoAllSNR.GaussianTails.Penalty
