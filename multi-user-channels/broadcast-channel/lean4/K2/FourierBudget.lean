module

public import K2.FourierPorts

@[expose] public section

/-! Integral bit budgets for both lists in Broadcast core, section 4.3.
Floor only *after* summing the real rank bounds. -/

noncomputable section

namespace K2.FourierPFR

def allowance (d M s : ℕ) : ℕ := ⌊(d:ℝ)*M/(s:ℝ)^15⌋₊

theorem allowance_le (d M : ℕ) {s : ℕ} (hs : 0 < s) :
    (allowance d M s : ℝ) * (s:ℝ)^15 ≤ (d:ℝ)*M :=
  (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem within_allowance {s M n : ℕ} (d : ℕ) (h : (n:ℝ) ≤ (M:ℝ)/(s:ℝ)^15) :
    d * n ≤ allowance d M s := by
  apply Nat.le_floor
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem enough_padding {s b : ℕ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b) :
    65536 ≤ b ∧ 2^32 * (s^16+3) * s^15 ≤ b := by
  have hpos : 1 ≤ s := by omega
  have h3 := Nat.pow_le_pow_right hpos (show 1 ≤ 16 by decide)
  rw [pow_one] at h3
  refine ⟨hs.trans (h3.trans ((Nat.pow_le_pow_right hpos (by decide)).trans hb)),?_⟩
  calc
    _ ≤ s^2 * (s^16 * s) * s^15 := by
      have h2 : 2^32 ≤ s^2 := Nat.pow_le_pow_left hs 2
      have h4 : s^16+3 ≤ s^16*s := by
        have := Nat.mul_le_mul_left (s^16) (show 2 ≤ s by omega)
        omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h4)
    _ = s^34 := by ring
    _ ≤ b := (Nat.pow_le_pow_right hpos (by decide)).trans hb

theorem pencil_parameters {b m z d : ℕ} (hb : 65536 ≤ b)
    (hd : d = (3*b^2)^4) (hz : z ≤ b^3*m) :
    Catalogue.Parameters d m (2^24*z) ((3*b^2)^3) ((3*b^2)^3*m) := by
  have hb' : 0 < b := by omega
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),
    Nat.mul_le_mul_right _ (by rw [hd]; exact Nat.pow_le_pow_right (by positivity) (by decide)),
    le_rfl,?_⟩
  have h : 6 * 2^24 ≤ 27*b^3 := le_trans (by norm_num : 6*2^24 ≤ 27*65536^3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul h hz).trans_eq (by ring)

theorem pencil_cost {d m b R u : ℕ} (hR : R * b^2 ≤ d*m) (hb : 0 < b) (hu : u ≤ R) :
    (2^30 * Pencil.budget R d m + u) * b ≤ 2^31 * (d:ℝ)*m := by
  have hr : R ≤ d*m := (Nat.le_mul_of_pos_right _ (by positivity : 0 < b^2)).trans hR
  have hl : (u:ℝ) ≤ Pencil.budget R d m := (Nat.cast_le.mpr hu).trans (Pencil.le_budget hr)
  have hs : Pencil.budget R d m * b ≤ (d:ℝ)*m := by
    unfold Pencil.budget
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = (R*(b:ℝ)^2) * ((d:ℝ)*m) := by ring
      _ ≤ _ := by
        rw [sq ((d:ℝ)*m)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)
  calc
    _ ≤ (2^30 * Pencil.budget R d m + Pencil.budget R d m) * b := by gcongr
    _ = (2^30+1) * (Pencil.budget R d m * b) := by ring
    _ ≤ 2^31 * ((d:ℝ)*m) := mul_le_mul (by norm_num) hs
      (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

def price (d m b : ℕ) : ℝ := 2^30 * Pencil.budget ((3*b^2)^3*m) d m

theorem list_budget {s b d m M z n : ℕ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b)
    (hd : d = (3*b^2)^4) (hm : m ≤ M) (hz : z ≤ b^3*m) (hn : n ≤ 2*(s^16+3)) :
    ⌊(n:ℝ) * (price d m b + ((2^24*z:ℕ):ℝ))⌋₊ ≤ allowance d M s := by
  obtain ⟨hb',hpad⟩ := enough_padding hs hb
  have hpos : 0 < b := by omega
  have hp := pencil_parameters hb' hd hz
  have hR : (3*b^2)^3*m*b^2 ≤ d*m := by
    rw [hd]
    exact (Nat.mul_le_mul_left _ (show b^2 ≤ 3*b^2 by omega)).trans_eq (by ring)
  have hc := pencil_cost hR hpos (show 2^24*z ≤ (3*b^2)^3*m by have := hp.density; omega)
  have hsum : (n:ℝ) * 2^31 * (s:ℝ)^15 ≤ b := by
    exact_mod_cast ((Nat.mul_le_mul_right (s^15) (Nat.mul_le_mul_right (2^31) hn)).trans
      (le_trans (by apply le_of_eq; ring) hpad))
  apply Nat.floor_mono
  have hs' : 0 < s := by omega
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by positivity)
  calc
    _ = (n:ℝ) * s^15 * ((price d m b + ((2^24*z:ℕ):ℝ)) * b) := by ring
    _ ≤ (n:ℝ) * s^15 * (2^31 * (d:ℝ)*m) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((n:ℝ) * 2^31 * (s:ℝ)^15) * ((d:ℝ)*m) := by ring
    _ ≤ b * ((d:ℝ)*M) := mul_le_mul hsum (by gcongr) (by positivity) (by positivity)
    _ = _ := by ring

theorem subpatch_budget {s b d m M z : ℕ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b)
    (hd : d = (3*b^2)^4) (hm : m ≤ M) (hz : z ≤ b^3*m) :
    2^24*z ≤ allowance d M s := by
  apply le_trans _ (list_budget hs hb hd hm hz (n := 1) (by omega))
  apply Nat.le_floor
  rw [Nat.cast_one,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

end K2.FourierPFR

#print axioms K2.FourierPFR.list_budget
