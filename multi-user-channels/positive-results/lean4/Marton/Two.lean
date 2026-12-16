import Marton.Simultaneous

/-! Sharp one-letter lower bounds, both on operational rays and for
unrestricted sum capacity. The parameter is a rate share. -/

noncomputable section
open Filter Topology
namespace Marton

variable {X ι : Type} [Fintype X] {Y Z : Sig X}

def fraction (θ : ℝ) : ℝ := 1 - θ * (1 - θ)

theorem fraction_square (θ : ℝ) : fraction θ = 3 / 4 + (θ - 1 / 2)^2 := by
  unfold fraction; ring

def Fits (Y Z : Sig X) (a b w : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Cloud X,
    a - ε ≤ C.capY Y ∧ b - ε ≤ C.capZ Z ∧ w - ε ≤ C.score Y Z

namespace Fits
variable {a b w : ℝ}

theorem sum_le (h : Fits Y Z a b w) : w ≤ M₁ Y Z := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨C,_,_,hc⟩ := h ε he
  linarith [score_le_M₁ C Y Z]

theorem pair (h : Fits Y Z a b w) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : r ≤ a) (hb : s ≤ b) (hw : r+s ≤ w) (hp : 0 < w) :
    (r,s) ∈ region Y Z := by
  let f (ε : ℝ) := (max 0 (r - ε), max 0 (s - ε))
  have hf : Continuous f := by unfold f; fun_prop
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ∈ region Y Z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with ε (he : 0 < ε) (hw' : ε < w)
    obtain ⟨C,hc,hd,hg⟩ := h ε he
    apply subset_closure
    apply subset_convexHull ℝ (rawRegion Y Z)
    have cy : 0 ≤ C.capY Y := sub_nonneg.mpr
      ((C.mono (fun _ => Sig.av_I_le _ _ _)).trans (C.covers Y))
    have cz : 0 ≤ C.capZ Z := sub_nonneg.mpr
      ((C.mono (fun _ => Sig.av_I_le _ _ _)).trans (C.covers Z))
    refine ⟨le_max_left _ _,le_max_left _ _,C,max_le cy (by linarith),
      max_le cz (by linarith),?_⟩
    change max 0 (r-ε) + max 0 (s-ε) ≤ _
    rcases le_total 0 (r-ε) with h₁|h₁ <;> rcases le_total 0 (s-ε) with h₂|h₂ <;>
      simp only [max_eq_left, max_eq_right, h₁, h₂] <;> linarith
  have H := isClosed_closure.mem_of_tendsto
    (hf.continuousAt.continuousWithinAt (s := Set.Ioi 0)) hm
  simpa [f, max_eq_right hr, max_eq_right hs, region] using H

end Fits

def switchedSum (r s y z t : ℝ) :=
  min (t*(r+s) + (1-t)*y) (t*z + (1-t)*(r+s))

theorem switched_limit (W : ι → Sig X) {v : Profile ι} (hv : v ∈ profiles W)
    {i j : ι} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Fits (W i) (W j) (rates v i) (rates v j)
      (switchedSum (rates v i) (rates v j) (cuts v i) (cuts v j) t) := by
  let f (u : Profile ι) := switchedSum (rates u i) (rates u j) (cuts u i) (cuts u j) t
  intro ε he
  have near (g : Profile ι → ℝ) (hg : Continuous g) : ∀ᶠ u in 𝓝 v, g v - ε < g u :=
    hg.continuousAt (lt_mem_nhds (sub_lt_self _ he))
  have a := near (fun u => rates u i) (by unfold rates; fun_prop)
  have b := near (fun u => rates u j) (by unfold rates; fun_prop)
  have d := near f (by unfold f switchedSum rates cuts; fun_prop)
  obtain ⟨c,ha,hb,hd⟩ := near_profile W hv (a.and (b.and d))
  obtain ⟨C,h₁,h₂,h₃⟩ := c.switched W i j hij ht
  exact ⟨C, ha.le.trans h₁, hb.le.trans h₂, hd.le.trans h₃⟩

theorem saturated_fits (W : ι → Sig X) {v : Profile ι} (hv : v ∈ profiles W)
    {i j : ι} (hij : i ≠ j) (hi : cuts v i = rates v i) (hj : cuts v j = rates v j) :
    Fits (W i) (W j) (rates v i) (rates v j) (rates v i + rates v j) := by
  intro ε he
  obtain ⟨C,a,b,d⟩ := saturated W hv hij hi hj (show 0 < ε / 3 by positivity)
  have h₁ : C.privateY (W i) ≤ C.capY (W i) := sub_le_sub (C.covers _) le_rfl
  have h₂ : C.privateZ (W j) ≤ C.capZ (W j) := sub_le_sub (C.covers _) le_rfl
  refine ⟨C, by linarith, by linarith, le_min ?_ ?_⟩
  · unfold Cloud.branchY; linarith
  · unfold Cloud.branchZ; linarith

private theorem strict_switch {θ s y z : ℝ}
    (h₀ : 0 < θ) (h₁ : θ < 1) (hs : 0 < s) (hy : θ*s < y) (hz : (1-θ)*s ≤ z) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, fraction θ * s < t*s + (1-t)*y ∧
      fraction θ * s < t*z + (1-t)*s := by
  have h : fraction θ * s < (1-θ)*s + (1-(1-θ))*y := by
    unfold fraction; linarith [mul_lt_mul_of_pos_left hy h₀]
  have hc : Continuous (fun t : ℝ => t*s + (1-t)*y) := by fun_prop
  have ho : ∀ᶠ t in 𝓝 (1-θ), fraction θ*s < t*s + (1-t)*y :=
    hc.continuousAt (lt_mem_nhds h)
  have ha : ∀ᶠ t in 𝓝[<] (1-θ), 0 < t ∧ t < 1-θ ∧ fraction θ*s < t*s + (1-t)*y :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_pos.mpr h₁)) :
      ∀ᶠ t in 𝓝[<] (1-θ), 0 < t)
        (Eventually.and self_mem_nhdsWithin (ho.filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht,ht',hA⟩ := ha.exists
  refine ⟨t,⟨ht.le,by linarith⟩,hA,?_⟩
  unfold fraction
  linarith [mul_le_mul_of_nonneg_left hz ht.le,
    mul_lt_mul_of_pos_right ht' (mul_pos h₀ hs)]

/-- The common cloud gives the share-dependent sum while retaining both
individual budgets. For positive shares there is strict slack in the sum. -/
theorem profile_guarantee (W : ι → Sig X) {v : Profile ι} (hv : v ∈ profiles W)
    {i j : ι} (hij : i ≠ j) {θ s : ℝ} (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s)
    (ha : θ*s ≤ rates v i) (hb : (1-θ)*s ≤ rates v j) :
    ∃ w, Fits (W i) (W j) (rates v i) (rates v j) w ∧
      fraction θ*s ≤ w ∧ (0 < θ → θ < 1 → fraction θ*s < w) := by
  have hy := ha.trans (profile_bounds W hv i).2.1
  have hz := hb.trans (profile_bounds W hv j).2.1
  have hsum : s ≤ rates v i + rates v j := by linarith
  by_cases hi : 0 < θ ∧ θ < 1
  · obtain ⟨h₀,h₁⟩ := hi
    have use_t (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
        (a : fraction θ*s < t*s + (1-t)*cuts v i)
        (b : fraction θ*s < t*cuts v j + (1-t)*s) :
        fraction θ*s < switchedSum (rates v i) (rates v j) (cuts v i) (cuts v j) t :=
      lt_min (a.trans_le (add_le_add (mul_le_mul_of_nonneg_left hsum ht.1) le_rfl))
        (b.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr ht.2))))
    rcases hy.eq_or_lt with e|e
    · rcases hz.eq_or_lt with f|f
      · have d := saturated_fits W hv hij (by linarith [(profile_bounds W hv i).2.1])
          (by linarith [(profile_bounds W hv j).2.1])
        have strict : fraction θ*s < rates v i + rates v j := by
          unfold fraction
          linarith [mul_pos (mul_pos h₀ (sub_pos.mpr h₁)) hs]
        exact ⟨_, d, strict.le, fun _ _ => strict⟩
      · obtain ⟨t,h,a,b⟩ := strict_switch (sub_pos.mpr h₁)
          (show 1-θ < 1 by linarith) hs f (show (1-(1-θ))*s ≤ cuts v i by linarith)
        have h' : 1-t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
        have u := use_t _ h' (by unfold fraction at *; linarith)
          (by unfold fraction at *; linarith)
        exact ⟨_,switched_limit W hv hij h',u.le,fun _ _ => u⟩
    · obtain ⟨t,h,a,b⟩ := strict_switch h₀ h₁ hs e hz
      have u := use_t t h a b
      exact ⟨_,switched_limit W hv hij h,u.le,fun _ _ => u⟩
  · have h : 1-θ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    refine ⟨_,switched_limit W hv hij h,le_min ?_ ?_,fun a b => (hi ⟨a,b⟩).elim⟩
    · unfold fraction
      linarith only [mul_le_mul_of_nonneg_left hsum h.1, mul_le_mul_of_nonneg_left hy ht.1]
    · unfold fraction
      linarith only [mul_le_mul_of_nonneg_left hsum ht.1, mul_le_mul_of_nonneg_left hz h.1]

variable (W : Fin 2 → Sig X)

def path (θ s : ℝ) (i : Fin 2) := if i = 0 then θ*s else (1-θ)*s
def Cθ (θ : ℝ) := sSup {s : ℝ | 0 ≤ s ∧ Achievable W (path θ s)}

omit [Fintype X] in
theorem at_Cθ {θ : ℝ} (hp : 0 < Cθ W θ) :
    ∃ v ∈ profiles W, θ * Cθ W θ ≤ rates v 0 ∧ (1-θ) * Cθ W θ ≤ rates v 1 := by
  let S := {s : ℝ | 0 ≤ s ∧ Achievable W (path θ s)}
  have hn : S.Nonempty := by
    by_contra! h
    have hz : Cθ W θ = 0 := by change sSup S = 0; rw [h, Real.sSup_empty]
    linarith
  have hs : S ⊆ path θ ⁻¹' envelope W := fun _ h => achievable_envelope W h.2
  have hc : Continuous (path θ) := by
    apply continuous_pi
    intro i
    unfold path
    by_cases h : i = 0 <;> simp only [h, ↓reduceIte] <;> fun_prop
  have hb : BddAbove S := by
    refine ⟨(Fintype.card (W 0).Out : ℝ) + Fintype.card (W 1).Out, fun a ha => ?_⟩
    obtain ⟨_,v,hv,h⟩ := achievable_envelope W ha.2
    have e (i : Fin 2) := (h i).trans
      ((profile_bounds W hv i).2.1.trans (profile_bounds W hv i).2.2)
    have f := add_le_add (e 0) (e 1)
    simp [path] at f; linarith
  obtain ⟨_,v,hv,h⟩ := closure_minimal hs ((envelope_compact W).isClosed.preimage hc)
    (csSup_mem_closure hn hb)
  exact ⟨v,hv,by simpa [path, Cθ, S] using h 0,by simpa [path, Cθ, S] using h 1⟩

theorem weighted_pair {θ s : ℝ} (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < s) (h : Achievable W (path θ s)) :
    ray θ (fraction θ*s) ∈ region (W 0) (W 1) := by
  obtain ⟨_,v,hv,hv'⟩ := achievable_envelope W h
  have a : θ*s ≤ rates v 0 := by simpa [path] using hv' 0
  have b : (1-θ)*s ≤ rates v 1 := by simpa [path] using hv' 1
  obtain ⟨w,f,hw,_⟩ := profile_guarantee W hv (by decide : (0 : Fin 2) ≠ 1) ht hp a b
  have h₀ := sub_nonneg.mpr ht.2
  have h₁ : 0 < fraction θ*s := mul_pos (by rw [fraction_square]; positivity) hp
  have h₂ : fraction θ*s ≤ s := by
    unfold fraction; linarith [mul_nonneg (mul_nonneg ht.1 h₀) hp.le]
  exact f.pair (mul_nonneg ht.1 h₁.le) (mul_nonneg h₀ h₁.le)
    ((mul_le_mul_of_nonneg_left h₂ ht.1).trans a) ((mul_le_mul_of_nonneg_left h₂ h₀).trans b)
    (by linarith) (h₁.trans_le hw)

theorem weighted {θ : ℝ} (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < Cθ W θ) :
    fraction θ * Cθ W θ ≤ Mθ (W 0) (W 1) θ ∧
    Mθ (W 0) (W 1) θ ≤ M₁ (W 0) (W 1) ∧
    (0 < θ → θ < 1 → fraction θ * Cθ W θ < Mθ (W 0) (W 1) θ) := by
  obtain ⟨v,hv,a,b⟩ := at_Cθ W hp
  obtain ⟨w,f,hw,hs⟩ := profile_guarantee W hv (by decide : (0 : Fin 2) ≠ 1) ht hp a b
  let r := fraction θ * Cθ W θ
  have h₀ := sub_nonneg.mpr ht.2
  have hr : 0 < r := mul_pos (by rw [fraction_square]; positivity) hp
  have he : r ≤ Cθ W θ := by
    unfold r fraction; linarith [mul_nonneg (mul_nonneg ht.1 h₀) hp.le]
  have good (s : ℝ) (h₁ : 0 < s) (h₂ : s ≤ Cθ W θ) (h₃ : s ≤ w) :
      ray θ s ∈ region (W 0) (W 1) :=
    f.pair (mul_nonneg ht.1 h₁.le) (mul_nonneg h₀ h₁.le)
      ((mul_le_mul_of_nonneg_left h₂ ht.1).trans a) ((mul_le_mul_of_nonneg_left h₂ h₀).trans b)
      (by linarith) (h₁.trans_le h₃)
  have h := good r hr he hw
  refine ⟨ray_le h, csSup_le (s := {s | ray θ s ∈ region (W 0) (W 1)}) ⟨r,h⟩ ?_, ?_⟩
  · intro s h'
    have e := region_sum (show ray θ s ∈ region (W 0) (W 1) from h')
    simp only [ray] at e; linarith
  · intro hθ hθ'
    have h' : r < Cθ W θ := by
      unfold r fraction; linarith [mul_pos (mul_pos hθ (sub_pos.mpr hθ')) hp]
    have u := lt_min h' (hs hθ hθ')
    exact u.trans_le (ray_le (good _ (hr.trans u) (min_le_left _ _) (min_le_right _ _)))

theorem two_receiver (hp : 0 < Csum W) : 3 / 4 * Csum W < M₁ (W 0) (W 1) := by
  obtain ⟨v,hv,h⟩ := at_Csum W hp
  rw [Fin.sum_univ_two] at h
  let s := rates v 0 + rates v 1
  have hs : 0 < s := hp.trans_le h
  let θ := rates v 0 / s
  have ht : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (profile_bounds W hv 0).1 hs.le,
      (div_le_one hs).mpr (le_add_of_nonneg_right (profile_bounds W hv 1).1)⟩
  have e : θ*s = rates v 0 := div_mul_cancel₀ _ hs.ne'
  have k : (1-θ)*s = rates v 1 := by rw [sub_mul, one_mul, e]; unfold s; ring
  obtain ⟨w,f,hw,h'⟩ := profile_guarantee W hv (by decide : (0 : Fin 2) ≠ 1) ht hs e.le k.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/4))
  apply lt_of_lt_of_le _ f.sum_le
  by_cases hθ : θ = 1/2
  · have u := h' (by rw [hθ]; norm_num) (by rw [hθ]; norm_num)
    rw [fraction_square, hθ, sub_self, sq, zero_mul, add_zero] at u
    exact u
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hs) hw
    rw [fraction_square]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ))

end Marton
