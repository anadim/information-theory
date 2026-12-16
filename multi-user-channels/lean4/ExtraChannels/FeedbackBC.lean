module

public import ExtraChannels.FeedbackBCDefs
public import IC.Probe
public import Relay.BudgetAndCoupling
public import Relay.ClockAndReplication

/-! # Adaptive broadcast: visible fresh noise and the finite-action channel -/

@[expose] public section

noncomputable section

namespace ExtraChannels.FeedbackBC

open Finset
open scoped BigOperators
open SubgroupTestValue (SubgroupTestData FiniteAction)
open IC.Registry (Challenge)

/-- The two decoders need not see the same seed. The pair of outputs records
all the fresh randomness, permitting a one-to-one accounting of trajectories. -/
structure VisibleSpec (E : Type) where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  out : Fin a → E → Fin b × Fin c
  seed : Fin b × Fin c → E
  recover : ∀ x e, seed (out x e) = e

namespace VisibleSpec

variable {E : Type} [Fintype E] [Nonempty E] (S : VisibleSpec E)

private theorem sum_support {A B R : Type} [Fintype A] [Fintype B] [AddCommMonoid R]
    (f : A → B) (g : B → A) (h : Function.LeftInverse g f)
    (w : B → R) (hw : ∀ z, z ≠ f (g z) → w z = 0) :
    ∑ z, w z = ∑ a, w (f a) :=
  (Fintype.sum_of_injective f h.injective _ w
    (fun z hn => hw z fun he => hn ⟨g z, he.symm⟩) (fun _ => rfl)).symm

abbrev channel : FeedbackDMBC where
  a := S.a
  b := S.b
  c := S.c
  a_pos := S.a_pos
  b_pos := S.b_pos
  c_pos := S.c_pos
  W x y z := if (y, z) = S.out x (S.seed (y, z)) then 1 / (Fintype.card E : ℚ) else 0
  W_nonneg _ _ _ := by split <;> positivity
  W_sum_one x := by
    let w (p : Fin S.b × Fin S.c) : ℚ :=
      if p = S.out x (S.seed p) then 1 / (Fintype.card E : ℚ) else 0
    have h : Function.LeftInverse S.seed (S.out x) := S.recover x
    change ∑ y, ∑ z, w (y, z) = 1
    rw [← Fintype.sum_prod_type w]
    rw [sum_support _ _ h w (fun _ hn => ite_eq_right hn)]
    have hc : (Fintype.card E : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [w, S.recover, hc]

theorem W_pos_iff (x y z) :
    0 < S.channel.W x y z ↔ (y, z) = S.out x (S.seed (y, z)) := by
  change (0 : ℚ) < (if _ then _ else _) ↔ _
  split
  · exact iff_of_true (by positivity) (by assumption)
  · exact iff_of_false (lt_irrefl _) (by assumption)

variable {n M1 M2 : ℕ} (C : FeedbackBCCode S.channel n M1 M2)

/-- Causal replay of both histories on a fixed noise tape. -/
def run (i : Fin M1) (j : Fin M2) (e : Fin n → E) (t : Fin n) : Fin S.b × Fin S.c :=
  S.out (C.enc t i j
    (fun r => (run i j e (r.castLT (lt_trans r.isLt t.isLt))).1)
    (fun r => (run i j e (r.castLT (lt_trans r.isLt t.isLt))).2)) (e t)
termination_by t.val
decreasing_by all_goals exact r.isLt

def first (i : Fin M1) (j : Fin M2) (e : Fin n → E) (t : Fin n) := (S.run C i j e t).1

def second (i : Fin M1) (j : Fin M2) (e : Fin n → E) (t : Fin n) := (S.run C i j e t).2

def encAt (i : Fin M1) (j : Fin M2) (e : Fin n → E) (t : Fin n) :=
  C.input i j (S.first C i j e) (S.second C i j e) t

theorem run_eq (i j e t) :
    S.run C i j e t = S.out (S.encAt C i j e t) (e t) := by
  rw [run]
  rfl

@[simp] theorem seed_run (i j e t) : S.seed (S.run C i j e t) = e t := by
  rw [S.run_eq, S.recover]

theorem run_congr (i j) {e e' : Fin n → E} (t : Fin n) (he : ∀ r ≤ t, e r = e' r) :
    S.run C i j e t = S.run C i j e' t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rw [S.run_eq, S.run_eq, he t le_rfl]
    refine congrArg (fun x => S.out x (e' t)) (C.input_congr ?_ ?_)
    · exact fun r hr => congrArg Prod.fst (ih r hr fun k hk => he k (hk.trans hr.le))
    · exact fun r hr => congrArg Prod.snd (ih r hr fun k hk => he k (hk.trans hr.le))

theorem encAt_congr (i j) {e e' : Fin n → E} (t : Fin n) (he : ∀ r < t, e r = e' r) :
    S.encAt C i j e t = S.encAt C i j e' t := by
  apply C.input_congr
  · exact fun r hr => congrArg Prod.fst (S.run_congr C i j r fun k hk => he k (hk.trans_lt hr))
  · exact fun r hr => congrArg Prod.snd (S.run_congr C i j r fun k hk => he k (hk.trans_lt hr))

theorem blockProb_run (i j e) :
    C.blockProb i j (S.first C i j e) (S.second C i j e) =
      ((Fintype.card E : ℝ) ^ n)⁻¹ := by
  have ht (t : Fin n) :
      S.channel.W (S.encAt C i j e t) (S.first C i j e t) (S.second C i j e t) =
        1 / (Fintype.card E : ℚ) := by
    change (if S.run C i j e t = S.out _ (S.seed (S.run C i j e t)) then _ else _) = _
    rw [S.seed_run, ite_eq_left (S.run_eq C i j e t)]
  calc
    _ = ∏ _ : Fin n, ((1 / (Fintype.card E : ℚ) : ℚ) : ℝ) :=
      Finset.prod_congr rfl fun t _ => congrArg (fun q : ℚ => (q : ℝ)) (ht t)
    _ = _ := by simp [one_div]

theorem replay (i j y z) (hp : 0 < C.blockProb i j y z) (t : Fin n) :
    (y t, z t) = S.run C i j (fun r => S.seed (y r, z r)) t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rw [S.run_eq, (S.W_pos_iff ..).mp ((C.blockProb_pos_iff ..).mp hp t), S.recover]
    exact congrArg (fun x => S.out x (S.seed (y t, z t))) (C.input_congr (m1 := i) (m2 := j)
      (fun r hr => congrArg Prod.fst (ih r hr)) (fun r hr => congrArg Prod.snd (ih r hr)))

theorem zeroError_iff : C.ZeroError ↔ ∀ i j e,
    C.dec1 (S.first C i j e) = i ∧ C.dec2 (S.second C i j e) = j := by
  constructor
  · intro h i j e
    exact h i j _ _ (by rw [S.blockProb_run]; positivity)
  · intro h i j y z hp
    have he := S.replay C i j y z hp
    have hy : y = S.first C i j (fun r => S.seed (y r, z r)) :=
      funext fun r => congrArg Prod.fst (he r)
    have hz : z = S.second C i j (fun r => S.seed (y r, z r)) :=
      funext fun r => congrArg Prod.snd (he r)
    have hm := h i j (fun r => S.seed (y r, z r))
    rwa [← hy, ← hz] at hm

theorem avgJointError_eq :
    C.avgJointError = 𝔼 p : Fin M1 × Fin M2 × (Fin n → E),
      if C.dec1 (S.first C p.1 p.2.1 p.2.2) = p.1 ∧
         C.dec2 (S.second C p.1 p.2.1 p.2.2) = p.2.1 then (0 : ℝ) else 1 := by
  let w (i : Fin M1) (j : Fin M2) (p : (Fin n → Fin S.b) × (Fin n → Fin S.c)) :=
    if C.dec1 p.1 = i ∧ C.dec2 p.2 = j then (0 : ℝ) else C.blockProb i j p.1 p.2
  have hs (i j) : (∑ y, ∑ z, w i j (y, z)) =
      ∑ e, w i j (S.first C i j e, S.second C i j e) := by
    rw [← Fintype.sum_prod_type (w i j)]
    refine sum_support _ (fun p t => S.seed (p.1 t, p.2 t)) ?_ _ ?_
    · intro e
      exact funext fun t => S.seed_run C i j e t
    · rintro ⟨y, z⟩ hn
      have he : C.blockProb i j y z = 0 := by
        refine le_antisymm (le_of_not_gt fun hp => hn ?_) (C.nonneg_blockProb ..)
        have h := S.replay C i j y z hp
        exact Prod.ext (funext fun t => congrArg Prod.fst (h t))
          (funext fun t => congrArg Prod.snd (h t))
      simp [w, he]
  change (∑ i, ∑ j, ∑ y, ∑ z, w i j (y, z)) / _ = _
  simp_rw [hs]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [w, S.blockProb_run, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.sum_prod_type, Nat.cast_mul, Nat.cast_pow]
  have hm (p : Prop) [Decidable p] (x : ℝ) : (if p then 0 else x) =
      (if p then (0 : ℝ) else 1) * x := by split <;> simp
  simp_rw [hm _ ((Fintype.card E : ℝ) ^ n)⁻¹, ← Finset.sum_mul]
  ring

end VisibleSpec

/-! ## Printed parameters for the half-gap FA reduction -/

abbrev clockTest (T : SubgroupTestData) := Relay.Clock.test T
abbrev g (T : SubgroupTestData) := (clockTest T).nGen
def s (T : SubgroupTestData) := IC.Registry.s (clockTest T)
def b (T : SubgroupTestData) := IC.Registry.challengeWidth (clockTest T)
abbrev G (T : SubgroupTestData) := g T + 1
def ordinaryCount (T : SubgroupTestData) := IC.Registry.cardLabel (clockTest T) (b T)
def L (T : SubgroupTestData) := ordinaryCount T + 2 ^ b T
def w (T : SubgroupTestData) := 4 * L T
def alphaDen (T : SubgroupTestData) := 128 * G T * s T
def tauDen (T : SubgroupTestData) := 64 * w T * alphaDen T
def rhoDen (T : SubgroupTestData) := 2 ^ 68 * (tauDen T) ^ 2
def m (T : SubgroupTestData) := (w T + 2) * rhoDen T
def zetaDen (T : SubgroupTestData) := 16 * (m T + w T) * alphaDen T
def P (T : SubgroupTestData) := b T + (5 + 2 * L T) * (zetaDen T) ^ 2
def u (T : SubgroupTestData) := G T * P T
def J (T : SubgroupTestData) := 4 * (64 + 24 * L T) * alphaDen T
def F (T : SubgroupTestData) := J T * (4 * m T + 2 * w T)
def h (T : SubgroupTestData) := J T * (m T + w T)
def benchB (T : SubgroupTestData) := u T * F T + u T * h T
def epsDen (T : SubgroupTestData) := (128 * s T) ^ 2

theorem g_pos (T : SubgroupTestData) : 0 < g T := Nat.succ_pos _
theorem s_pos (T : SubgroupTestData) : 0 < s T := IC.Registry.s_pos _
theorem b_pos (T : SubgroupTestData) : 0 < b T := IC.Registry.challengeWidth_pos _
theorem G_pos (T : SubgroupTestData) : 0 < G T := Nat.succ_pos _
theorem L_pos (T : SubgroupTestData) : 0 < L T :=
  Nat.add_pos_right _ (Nat.two_pow_pos _)
theorem w_pos (T : SubgroupTestData) : 0 < w T := Nat.mul_pos (by decide) (L_pos T)
theorem alphaDen_pos (T : SubgroupTestData) : 0 < alphaDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (G_pos T)) (s_pos T)
theorem tauDen_pos (T : SubgroupTestData) : 0 < tauDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (w_pos T)) (alphaDen_pos T)
theorem rhoDen_pos (T : SubgroupTestData) : 0 < rhoDen T :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (tauDen_pos T))
theorem m_pos (T : SubgroupTestData) : 0 < m T :=
  Nat.mul_pos (Nat.succ_pos _) (rhoDen_pos T)
theorem zetaDen_pos (T : SubgroupTestData) : 0 < zetaDen T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (m_pos T) _)) (alphaDen_pos T)
theorem P_pos (T : SubgroupTestData) : 0 < P T := Nat.add_pos_left (b_pos T) _
theorem u_pos (T : SubgroupTestData) : 0 < u T := Nat.mul_pos (G_pos T) (P_pos T)
theorem J_pos (T : SubgroupTestData) : 0 < J T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)) (alphaDen_pos T)
theorem F_pos (T : SubgroupTestData) : 0 < F T :=
  Nat.mul_pos (J_pos T) (Nat.add_pos_left (Nat.mul_pos (by decide) (m_pos T)) _)
theorem h_pos (T : SubgroupTestData) : 0 < h T :=
  Nat.mul_pos (J_pos T) (Nat.add_pos_left (m_pos T) _)
theorem epsDen_pos (T : SubgroupTestData) : 0 < epsDen T :=
  Nat.pow_pos (Nat.mul_pos (by decide) (s_pos T))

section Effective

open Primrec
open IC.Probe (primrec_nat_pow)

theorem primrec_clockTest : Primrec clockTest := Relay.Clock.primrec_test
theorem primrec_g : Primrec g :=
  MIPRE.Tailored.Sofic.Measure.primrec_nGen.comp primrec_clockTest
theorem primrec_s : Primrec s := IC.Registry.primrec_s.comp primrec_clockTest
theorem primrec_b : Primrec b := IC.Registry.primrec_challengeWidth.comp primrec_clockTest
theorem primrec_G : Primrec G := succ.comp primrec_g
theorem primrec_ordinaryCount : Primrec ordinaryCount :=
  IC.Registry.primrec_cardLabel.comp primrec_clockTest primrec_b
theorem primrec_L : Primrec L :=
  nat_add.comp primrec_ordinaryCount (primrec_nat_pow.comp (const 2) primrec_b)
theorem primrec_w : Primrec w := nat_mul.comp (const 4) primrec_L
theorem primrec_alphaDen : Primrec alphaDen :=
  nat_mul.comp (nat_mul.comp (const 128) primrec_G) primrec_s
theorem primrec_tauDen : Primrec tauDen :=
  nat_mul.comp (nat_mul.comp (const 64) primrec_w) primrec_alphaDen
theorem primrec_rhoDen : Primrec rhoDen :=
  nat_mul.comp (const (2 ^ 68)) (primrec_nat_pow.comp primrec_tauDen (const 2))
theorem primrec_m : Primrec m := nat_mul.comp (nat_add.comp primrec_w (const 2)) primrec_rhoDen
theorem primrec_zetaDen : Primrec zetaDen :=
  nat_mul.comp (nat_mul.comp (const 16) (nat_add.comp primrec_m primrec_w)) primrec_alphaDen
theorem primrec_P : Primrec P :=
  nat_add.comp primrec_b (nat_mul.comp (nat_add.comp (const 5) (nat_mul.comp (const 2) primrec_L))
    (primrec_nat_pow.comp primrec_zetaDen (const 2)))
theorem primrec_u : Primrec u := nat_mul.comp primrec_G primrec_P
theorem primrec_J : Primrec J :=
  nat_mul.comp (nat_mul.comp (const 4) (nat_add.comp (const 64) (nat_mul.comp (const 24) primrec_L)))
    primrec_alphaDen
theorem primrec_F : Primrec F := nat_mul.comp primrec_J (nat_add.comp
  (nat_mul.comp (const 4) primrec_m) (nat_mul.comp (const 2) primrec_w))
theorem primrec_h : Primrec h := nat_mul.comp primrec_J (nat_add.comp primrec_m primrec_w)
theorem primrec_benchB : Primrec benchB :=
  nat_add.comp (nat_mul.comp primrec_u primrec_F) (nat_mul.comp primrec_u primrec_h)
theorem primrec_epsDen : Primrec epsDen :=
  primrec_nat_pow.comp (nat_mul.comp (const 128) primrec_s) (const 2)
theorem computable_benchB : Computable benchB := primrec_benchB.to_comp
theorem computable_epsDen : Computable epsDen := primrec_epsDen.to_comp

end Effective

/-! ## Quantitative bounds for four-color extraction -/

theorem rho_bound (T : SubgroupTestData) :
    ((w T : ℝ) + 1 / alphaDen T) / m T ≤ 1 / rhoDen T := by
  have ha : (1 : ℝ) ≤ alphaDen T := by exact_mod_cast alphaDen_pos T
  have hr : (0 : ℝ) < rhoDen T := Nat.cast_pos.mpr (rhoDen_pos T)
  have h₁ := (div_le_one (lt_of_lt_of_le zero_lt_one ha)).mpr ha
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (m_pos T)) hr, one_mul, m]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) hr.le

theorem sqrt_rho_bound (T : SubgroupTestData) :
    (2 : ℝ) ^ 32 * Real.sqrt (1 / rhoDen T) ≤ 1 / tauDen T := by
  have ht : (0 : ℝ) < tauDen T := Nat.cast_pos.mpr (tauDen_pos T)
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 32), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold rhoDen
  push_cast
  field_simp
  norm_num

theorem rho_le_tau (T : SubgroupTestData) :
    (1 : ℝ) / rhoDen T ≤ 1 / tauDen T := by
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (tauDen_pos T))
  apply Nat.cast_le.mpr
  rw [rhoDen, pow_two]
  exact (Nat.le_mul_of_pos_right _ (tauDen_pos T)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem budget_bound (T : SubgroupTestData) {N : ℕ} {β : ℝ}
    (hβ : β ≤ (48 + 16 * (L T : ℝ)) * N) :
    2 * ((m T : ℝ) + w T) * (1 / zetaDen T) * N + 2 * β / J T ≤ 1 / alphaDen T * N := by
  have ha : (0 : ℝ) < alphaDen T := Nat.cast_pos.mpr (alphaDen_pos T)
  have hs : (0 : ℝ) < (m T : ℝ) + w T :=
    add_pos (Nat.cast_pos.mpr (m_pos T)) (Nat.cast_pos.mpr (w_pos T))
  have hz : 2 * ((m T : ℝ) + w T) * (1 / zetaDen T) * N =
      1 / (alphaDen T : ℝ) * N / 8 := by
    unfold zetaDen
    push_cast
    field_simp
    ring
  have hj : 2 * β / (J T : ℝ) ≤ 1 / (alphaDen T : ℝ) * N / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (J_pos T))]
    calc
      _ ≤ 2 * ((64 + 24 * (L T : ℝ)) * N) :=
        mul_le_mul_of_nonneg_left (hβ.trans (mul_le_mul_of_nonneg_right
          (by linarith only [Nat.cast_nonneg (α := ℝ) (L T)]) (Nat.cast_nonneg N))) (by norm_num)
      _ = _ := by
        unfold J
        push_cast
        field_simp
        ring
  rw [hz]
  linarith only [hj, show 0 ≤ 1 / (alphaDen T : ℝ) * N by positivity]

private theorem copies_bound {Z : ℕ} (n G b L : ℕ) (hZ : 0 < Z) :
    (5 + 2 * (L : ℝ)) * (n * (G : ℝ)) ≤
      (1 / (Z : ℝ)) ^ 2 * ((n * (G * (b + (5 + 2 * L) * Z ^ 2)) : ℕ) : ℝ) := by
  have hz : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  push_cast
  rw [div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith only [show (0 : ℝ) ≤ n * (G : ℝ) * b by positivity]

theorem zeta_bound (T : SubgroupTestData) (n : ℕ) :
    (5 + 2 * (L T : ℝ)) * (n * (G T : ℝ)) ≤
      (1 / (zetaDen T : ℝ)) ^ 2 * ((n * u T : ℕ) : ℝ) :=
  copies_bound n (G T) (b T) (L T) (zetaDen_pos T)

theorem alignment_strict (T : SubgroupTestData) :
    1 / (alphaDen T : ℝ) + 8 * w T * (1 / tauDen T) < 16 * (1 / alphaDen T) := by
  have ha : (0 : ℝ) < alphaDen T := Nat.cast_pos.mpr (alphaDen_pos T)
  have hw : (0 : ℝ) < w T := Nat.cast_pos.mpr (w_pos T)
  unfold tauDen
  push_cast
  field_simp
  norm_num

/-! ## One use of the joint channel -/

open Relay.Budget (Word Tape Readout Slot Pos read)

abbrev Z (T : SubgroupTestData) := Challenge (b T)
abbrev Reg (T : SubgroupTestData) := IC.Registry.R (clockTest T) (b T)
abbrev X (T : SubgroupTestData) := Tape (u T) (m T) (w T) (J T)
abbrev U (T : SubgroupTestData) := Readout (u T) (m T) (w T) (J T)
abbrev Q (T : SubgroupTestData) := Z T × Word (u T)
abbrev In (T : SubgroupTestData) := Z T × Reg T × Word (u T) × X T × X T × U T
abbrev Noise (T : SubgroupTestData) := (X T × Bool) × Q T
abbrev Out1 (T : SubgroupTestData) := (X T × Bool) × X T
abbrev Out2 (T : SubgroupTestData) := Q T × U T × U T

def port (T : SubgroupTestData) : Fin (G T) × Fin (P T) ≃ Fin (u T) := finProdFinEquiv

/-- The last generator has a disjoint label range. Its source is the fresh
challenge, its sink the claim; the ordinary registry sees only the claim. -/
def portLabel (T : SubgroupTestData) (z : Z T) (r : Reg T) (fresh : Z T) (neg : Bool)
    (p : Fin (u T)) : ℕ :=
  let a := ((port T).symm p).1
  if ha : a.val < g T then
    1 + (IC.Registry.label z r ⟨a.val, ha⟩ neg).val
  else 1 + ordinaryCount T + (if neg then z.val else fresh.val)

theorem portLabel_bounds (T : SubgroupTestData) (z : Z T) (r : Reg T) (fresh : Z T)
    (neg : Bool) (p : Fin (u T)) :
    0 < portLabel T z r fresh neg p ∧ portLabel T z r fresh neg p ≤ L T := by
  unfold portLabel L
  dsimp only
  split
  · rename_i ha
    have hl : (IC.Registry.label z r ⟨_, ha⟩ neg).val < ordinaryCount T := Fin.isLt _
    exact ⟨Nat.add_pos_left Nat.one_pos _, (Nat.add_comm _ _).le.trans
      ((Nat.succ_le_of_lt hl).trans (Nat.le_add_right _ _))⟩
  · split
    · have hz := z.isLt
      omega
    · have hf := fresh.isLt
      omega

def mask {A : Type} (k : Bool) (t x : A → Bool) : A → Bool :=
  fun j => if k then t j ^^ x j else t j

theorem unmask {A : Type} (k : Bool) (t x : A → Bool) : mask k (mask k t x) x = t := by
  funext j
  unfold mask
  cases k <;> cases t j <;> cases x j <;> rfl

/-! ## Two fresh masks on the same adaptive input -/

section Lock

open Relay.Budget (H condH condH_message H_le_of_factors condH_chain condH_comp_le)

namespace MatrixLock

variable {Ω K A B D : Type} {n : ℕ} [Fintype Ω] [Fintype K] [Nonempty K] [Fintype B]

private theorem conditional {S : Type} (c : Ω → S) (x : Ω → A) (y : K → Ω → B)
    (flip : Equiv.Perm K)
    (h : ∀ k i j, y k i = y k j → y (flip k) i = y (flip k) j → x i = x j) :
    let pair := 𝔼 k, 𝔼 l, condH (fun i => (y k i, y l i)) c
    let single := 𝔼 k, condH (y k) c
    condH x c / 2 ≤ pair ∧ pair ≤ 2 * single ∧ condH x c ≤ 2 * single := by
  let z k l i := (y k i, y l i)
  have factor {U V : Type} (u : Ω → U) (v : Ω → V) (hv : ∀ i j, v i = v j → u i = u j) :
      condH u c ≤ condH v c :=
    sub_le_sub (H_le_of_factors _ _ fun i j e =>
      Prod.ext (hv i j (Prod.mk.inj e).1) (Prod.mk.inj e).2) le_rfl
  have upper (k l) : condH (z k l) c ≤ condH (y k) c + condH (y l) c := by
    unfold z
    rw [condH_chain]
    exact add_le_add (condH_comp_le _ _ Prod.snd) le_rfl
  have hx (k) : condH x c ≤ condH (y k) c + condH (y (flip k)) c :=
    (factor x (z k (flip k)) fun i j he =>
      h k i j (Prod.mk.inj he).1 (Prod.mk.inj he).2).trans (upper ..)
  have hs := expect_le_expect (s := univ) fun k _ => hx k
  have hp : (𝔼 k, condH (y (flip k)) c) = 𝔼 k, condH (y k) c :=
    Fintype.expect_equiv flip _ _ fun _ => rfl
  rw [Fintype.expect_const, expect_add_distrib, hp, ← two_mul] at hs
  refine ⟨((div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hs).trans ?_, ?_, hs⟩
  · refine expect_le_expect fun k _ => ?_
    simpa only [Fintype.expect_const] using (expect_le_expect (s := univ)
      fun l _ => factor (y k) (z k l) fun _ _ e => congrArg Prod.fst e)
  · have hu := expect_le_expect (s := univ) fun k _ => expect_le_expect (s := univ)
      fun l _ => upper k l
    simpa only [expect_add_distrib, Fintype.expect_const, two_mul] using hu

private theorem chain (z : Ω → Fin n → A) :
    H z = ∑ i, condH (fun u => z u i) (fun u => FeedbackBCCode.past (z u) i) := by
  induction n with
  | zero =>
    rw [univ_eq_empty, sum_empty]
    exact (Relay.Budget.H_congr z (fun _ => ()) fun _ _ =>
      iff_of_true (Subsingleton.elim _ _) rfl).trans (Relay.Budget.H_const ())
  | succ n ih =>
    let pre := fun u (i : Fin n) => z u i.castSucc
    rw [Fin.sum_univ_castSucc]
    change H z = (∑ i, condH (fun u => pre u i) (fun u => FeedbackBCCode.past (pre u) i)) +
      condH (fun u => z u (Fin.last n)) pre
    rw [← ih pre, condH, add_comm (H pre), sub_add_cancel]
    apply Relay.Budget.H_congr
    intro u v
    refine ⟨fun e => Prod.ext (congrFun e _) (funext fun i => congrFun e _), fun e => ?_⟩
    exact funext (Fin.lastCases (Prod.mk.inj e).1 (fun j => congrFun (Prod.mk.inj e).2 j))

-- Swapping the current seed with an independent draw preserves the uniform law.
private theorem refresh (i : Fin n) (f : (Fin n → K) → ℝ) :
    (𝔼 k, 𝔼 a, f (Function.update k i a)) = 𝔼 k, f k := by
  let swap := fun p : (Fin n → K) × K => (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive swap := by intro p; simp [swap]
  have e := Fintype.expect_equiv (h.toPerm swap) (fun p => f (swap p).1) (fun p => f p.1)
    fun _ => rfl
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using e

def Causal (f : (Fin n → K) → Ω → Fin n → A) : Prop :=
  ∀ k k' u i, (∀ j < i, k j = k' j) → f k u i = f k' u i

def observed (v : K → A → B) (f : (Fin n → K) → Ω → Fin n → A)
    (k : Fin n → K) (u : Ω) (i : Fin n) : B := v (k i) (f k u i)

def givenTape (f : (Fin n → K) → Ω → D) :=
  condH (fun p : (Fin n → K) × Ω => f p.1 p.2) Prod.fst

/-- At each time keep the actual past, and apply two independent fresh
seeds to the very same current input. No future input is conditioned on. -/
def pairCost (v : K → A → B) (f : (Fin n → K) → Ω → Fin n → A) :=
  ∑ i, 𝔼 k, 𝔼 a, 𝔼 b, condH (fun u => (v a (f k u i), v b (f k u i)))
    (fun u => FeedbackBCCode.past (observed v f k u) i)

private theorem chronological [Nonempty Ω] [Fintype A]
    (v : K → A → B) (flip : Equiv.Perm K)
    (sep : ∀ k a b, v k a = v k b → v (flip k) a = v (flip k) b → a = b)
    (f : (Fin n → K) → Ω → Fin n → A) (hf : Causal f) (target : A → D) :
    let e := givenTape (fun k u i => target (f k u i))
    let h := givenTape (observed v f)
    e / 2 ≤ pairCost v f ∧ pairCost v f ≤ 2 * h ∧ e ≤ 2 * h := by
  let y := observed v f
  let r := fun (i : Fin n) k u => FeedbackBCCode.past (y k u) i
  let input := fun i k => condH (fun u => f k u i) (fun u => FeedbackBCCode.past (f k u) i)
  let one := fun i k => 𝔼 a, condH (fun u => v a (f k u i)) (r i k)
  let two := fun i k => 𝔼 a, 𝔼 b, condH (fun u => (v a (f k u i), v b (f k u i))) (r i k)
  have step (i k) : input i k / 2 ≤ two i k ∧ two i k ≤ 2 * one i k ∧
      input i k ≤ 2 * one i k := by
    let g := fun (p : Fin i.val → A) j => v (FeedbackBCCode.past k i j) (p j)
    have hp : input i k ≤ condH (fun u => f k u i) (r i k) :=
      condH_comp_le _ (fun u => FeedbackBCCode.past (f k u) i) g
    obtain ⟨hl, hu, hs⟩ := conditional (r i k) (fun u => f k u i)
      (fun a u => v a (f k u i)) flip (fun a u w => sep a _ _)
    exact ⟨(div_le_div_of_nonneg_right hp (by norm_num)).trans hl, hu, hp.trans hs⟩
  have hin : givenTape (fun k u i => target (f k u i)) ≤ ∑ i, 𝔼 k, input i k := by
    rw [givenTape, condH_message (fun k u i => target (f k u i)), ← expect_sum_comm]
    refine expect_le_expect fun k _ => ?_
    exact (H_le_of_factors _ (f k) fun u w e =>
      funext fun i => congrArg target (congrFun e i)).trans_eq (chain _)
  have hout : givenTape y = ∑ i, 𝔼 k, one i k := by
    rw [givenTape, condH_message y]
    simp_rw [chain]
    rw [expect_sum_comm]
    refine sum_congr rfl fun i _ => ?_
    let cost := fun k => condH (fun u => y k u i) (r i k)
    change (𝔼 k, cost k) = _
    rw [← refresh i cost]
    refine expect_congr rfl fun k _ => expect_congr rfl fun a _ => ?_
    have same (u) (j : Fin n) (hj : j ≤ i) :
        f (Function.update k i a) u j = f k u j :=
      hf _ _ u j (fun l hl => Function.update_of_ne (hl.trans_le hj).ne _ _)
    have hr : r i (Function.update k i a) = r i k := by
      funext u j
      let l := j.castLT (lt_trans j.isLt i.isLt)
      have hl : l < i := j.isLt
      change y (Function.update k i a) u l = y k u l
      simp only [y, observed, same u l hl.le, Function.update_of_ne hl.ne]
    unfold cost
    rw [hr]
    exact congrArg (fun z => condH z (r i k)) (funext fun u => by
      simp only [y, observed, same u i le_rfl, Function.update_self])
  dsimp only
  rw [hout]
  refine ⟨(div_le_div_of_nonneg_right hin (by norm_num)).trans ?_, ?_, hin.trans ?_⟩
  · rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [expect_div]
    exact expect_le_expect fun k _ => (step i k).1
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_expect]
    exact expect_le_expect fun k _ => (step i k).2.1
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_expect]
    exact expect_le_expect fun k _ => (step i k).2.2

def matrix {p d : ℕ} (k : Matrix (Fin p) (Fin d) (ZMod 2))
    (a : (Fin p → ZMod 2) × (Fin d → ZMod 2)) := a.1 + k.mulVec a.2

private theorem matrix_sep {p d : ℕ} (h : d ≤ p) :
    ∃ e : Equiv.Perm (Matrix (Fin p) (Fin d) (ZMod 2)), ∀ k a b,
      matrix k a = matrix k b → matrix (e k) a = matrix (e k) b → a = b := by
  let ι := Fin.castLEEmb h
  let D := Matrix.of fun (i : Fin p) (j : Fin d) => if i = ι j then (1 : ZMod 2) else 0
  have get (v : Fin d → ZMod 2) (i : Fin d) : D.mulVec v (ι i) = v i := by
    simp [D, Matrix.mulVec, dotProduct, ι.injective.eq_iff]
  refine ⟨Equiv.addRight D, ?_⟩
  rintro k ⟨t, x⟩ ⟨t', x'⟩ hk hf
  change t + k.mulVec x = t' + k.mulVec x' at hk
  change t + (k + D).mulVec x = t' + (k + D).mulVec x' at hf
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← add_assoc, ← add_assoc, hk, add_right_inj] at hf
  have hx := funext fun l => (get x l).symm.trans ((congrFun hf _).trans (get x' l))
  rw [hx] at hk
  exact Prod.ext (add_right_cancel hk) hx

/-- The payload and table may adapt to the full strictly past matrix tape.
Translation by the padded identity gives the sharper factor two. -/
theorem rectangular [Nonempty Ω] {p d : ℕ} (hp : d ≤ p)
    (f : (Fin n → Matrix (Fin p) (Fin d) (ZMod 2)) → Ω → Fin n →
      (Fin p → ZMod 2) × (Fin d → ZMod 2)) (hf : Causal f) :
    let e := givenTape (fun k u i => (f k u i).2)
    let h := givenTape (observed matrix f)
    e / 2 ≤ pairCost matrix f ∧ pairCost matrix f ≤ 2 * h ∧ e ≤ 2 * h := by
  obtain ⟨flip, hflip⟩ := matrix_sep hp
  exact chronological matrix flip hflip f hf Prod.snd

def binary {I : Type} (k : Bool) (a : (I → Bool) × (I → Bool)) := mask k a.1 a.2

private theorem binary_sep {I : Type} (k : Bool) (a b : (I → Bool) × (I → Bool))
    (h : binary k a = binary k b) (hf : binary (Equiv.boolNot k) a = binary (Equiv.boolNot k) b) :
    a = b := by
  have ht : a.1 = b.1 := by cases k; exact h; exact hf
  have hx : mask true a.1 a.2 = mask true b.1 b.2 := by cases k; exact hf; exact h
  rw [ht] at hx
  exact Prod.ext ht (funext fun j => Bool.xor_right_inj.mp (congrFun hx j))

end MatrixLock

/-- The two seeds in `pair` are independent. For the tighter single-view
bound we pair each seed with a permutation of it that permits recovery. -/
private theorem fresh_pair_lock {Ω K A B : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype K] [Nonempty K] [Fintype B]
    (x : Ω → A) (y : K → Ω → B) (flip : Equiv.Perm K)
    (h : ∀ k i j, y k i = y k j → y (flip k) i = y (flip k) j → x i = x j) :
    let pair := condH (fun p : (K × K) × Ω => (y p.1.1 p.2, y p.1.2 p.2)) Prod.fst
    let single := condH (fun p : K × Ω => y p.1 p.2) Prod.fst
    H x / 2 ≤ pair ∧ pair ≤ 2 * single ∧ H x ≤ 2 * single := by
  dsimp only
  rw [condH_message (fun k : K × K => fun i => (y k.1 i, y k.2 i)), condH_message y,
    ← univ_product_univ, expect_product]
  simpa only [Relay.Budget.condH_const] using MatrixLock.conditional (fun _ => ()) x y flip h

/-- Uniform binary matrices of the original rectangular dimensions. Adding
the padded identity permutes all matrices, and subtracting the two views
then recovers every input coordinate. No rank estimate or spare row is needed. -/
theorem uniform_matrix_lock {Ω : Type} [Fintype Ω] [Nonempty Ω] {d p : ℕ} (h : d ≤ p)
    (t : Ω → Fin p → ZMod 2) (x : Ω → Fin d → ZMod 2) :
    let K := Matrix (Fin p) (Fin d) (ZMod 2)
    let y := fun (k : K) i => t i + Matrix.mulVec k (x i)
    let pair := condH (fun a : (K × K) × Ω => (y a.1.1 a.2, y a.1.2 a.2)) Prod.fst
    let single := condH (fun a : K × Ω => y a.1 a.2) Prod.fst
    H x / 2 ≤ pair ∧ pair ≤ 2 * single ∧ H x ≤ 2 * single := by
  obtain ⟨flip, hs⟩ := MatrixLock.matrix_sep h
  exact fresh_pair_lock x (fun k i => t i + Matrix.mulVec k (x i)) flip
    (fun k i j hk hf => congrArg Prod.snd (hs k (t i, x i) (t j, x j) hk hf))

/-- The channel needs only the two matrices `{0,I}`. Translating by the
identity now amounts to flipping a single fair bit. -/
theorem two_fresh_matrix_lock {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A]
    (t x : Ω → A → Bool) :
    let y := fun k i => mask k (t i) (x i)
    let pair := condH (fun p : (Bool × Bool) × Ω => (y p.1.1 p.2, y p.1.2 p.2)) Prod.fst
    let single := condH (fun p : Bool × Ω => y p.1 p.2) Prod.fst
    H x / 2 ≤ pair ∧ pair ≤ 2 * single ∧ H x ≤ 2 * single := by
  classical
  exact fresh_pair_lock x (fun k i => mask k (t i) (x i)) Equiv.boolNot
    (fun k i j hk hf => congrArg Prod.snd (MatrixLock.binary_sep k (t i, x i) (t j, x j) hk hf))

end Lock

def respond (T : SubgroupTestData) (a : In T) (e : Noise T) : Out1 T × Out2 T :=
  let (z, r, R, xhat, t, v) := a
  let ((x, k), fresh, S) := e
  let A := read (portLabel T z r fresh false) S x
  let D := read (portLabel T z r fresh true) R xhat
  (((x, k), mask k t xhat), ((fresh, S), D, fun p l => v p l ^^ A p l))

def pairFin {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a * b) :=
  (f.prodCongr g).trans finProdFinEquiv

def bitsFin {A : Type} {d : ℕ} (e : A ≃ Fin d) : (A → Bool) ≃ Fin (2 ^ d) :=
  (e.arrowCongr (Equiv.refl Bool)).trans (IC.Probe.bitsEquivFin d)

def slotEquiv (m w J : ℕ) : Slot m w J ≃ Fin (J * (m + w)) :=
  finSumFinEquiv.trans (finCongr (Nat.mul_add J m w).symm)

def posEquiv (m w J : ℕ) : Pos m w J ≃ Fin (J * (4 * m + 2 * w)) :=
  ((Equiv.sumCongr finProdFinEquiv (pairFin (Equiv.refl _) finTwoEquiv.symm)).trans
    finSumFinEquiv).trans (finCongr (by ring))

def xIndex (T : SubgroupTestData) :
    Fin (u T) × Pos (m T) (w T) (J T) ≃ Fin (u T * F T) :=
  pairFin (Equiv.refl _) (posEquiv ..)

def uIndex (T : SubgroupTestData) :
    Fin (u T) × Slot (m T) (w T) (J T) ≃ Fin (u T * h T) :=
  pairFin (Equiv.refl _) (slotEquiv ..)

def xSize (T : SubgroupTestData) := 2 ^ (u T * F T)
def uSize (T : SubgroupTestData) := 2 ^ (u T * h T)
abbrev qSize (T : SubgroupTestData) := 2 ^ b T * 4 ^ u T
abbrev aSize (T : SubgroupTestData) := 2 ^ b T * (IC.Registry.cardR (clockTest T) (b T) *
  (4 ^ u T * (xSize T * (xSize T * uSize T))))
abbrev bSize (T : SubgroupTestData) := xSize T * 2 * xSize T
abbrev cSize (T : SubgroupTestData) := qSize T * (uSize T * uSize T)
def noiseSize (T : SubgroupTestData) := xSize T * 2 * qSize T

def xEquiv (T : SubgroupTestData) : X T ≃ Fin (xSize T) := bitsFin (xIndex T)
def uEquiv (T : SubgroupTestData) : U T ≃ Fin (uSize T) :=
  (Equiv.curry _ _ _).symm.trans (bitsFin (uIndex T))
def qEquiv (T : SubgroupTestData) : Q T ≃ Fin (qSize T) :=
  pairFin (Equiv.refl _) finFunctionFinEquiv
def inEquiv (T : SubgroupTestData) : In T ≃ Fin (aSize T) :=
  pairFin (Equiv.refl _) (pairFin (Equiv.refl _) (pairFin finFunctionFinEquiv
    (pairFin (xEquiv T) (pairFin (xEquiv T) (uEquiv T)))))
def out1Equiv (T : SubgroupTestData) : Out1 T ≃ Fin (bSize T) :=
  pairFin (pairFin (xEquiv T) finTwoEquiv.symm) (xEquiv T)
def out2Equiv (T : SubgroupTestData) : Out2 T ≃ Fin (cSize T) :=
  pairFin (qEquiv T) (pairFin (uEquiv T) (uEquiv T))

theorem card_noise (T : SubgroupTestData) : Fintype.card (Noise T) = noiseSize T :=
  (Fintype.card_congr (pairFin (pairFin (xEquiv T) finTwoEquiv.symm) (qEquiv T))).trans
    (Fintype.card_fin _)

abbrev spec (T : SubgroupTestData) : VisibleSpec (Noise T) where
  a := aSize T
  b := bSize T
  c := cSize T
  a_pos := by
    have := IC.Registry.cardR_pos (clockTest T) (b T)
    unfold aSize xSize uSize
    positivity
  b_pos := by unfold bSize xSize; positivity
  c_pos := by unfold cSize qSize uSize; positivity
  out i e :=
    let o := respond T ((inEquiv T).symm i) e
    (out1Equiv T o.1, out2Equiv T o.2)
  seed p := (((out1Equiv T).symm p.1).1, ((out2Equiv T).symm p.2).1)
  recover i e := by simp only [Equiv.symm_apply_apply]; rfl

abbrev channelOfFA (T : SubgroupTestData) : FeedbackDMBC := (spec T).channel

theorem channel_dyadic (T : SubgroupTestData) (x y z) :
    (channelOfFA T).W x y z = 0 ∨
    (channelOfFA T).W x y z = 1 / (2 : ℚ) ^ (u T * F T + 1 + (b T + 2 * u T)) := by
  have he : Fintype.card (Noise T) = 2 ^ (u T * F T + 1 + (b T + 2 * u T)) := by
    rw [card_noise, noiseSize, xSize, qSize, pow_add, pow_add, pow_one, pow_add,
      pow_mul 2 2 (u T), show (2 : ℕ) ^ 2 = 4 by decide]
  have hw : (channelOfFA T).W x y z =
      if (y, z) = (spec T).out x ((spec T).seed (y, z)) then 1 / (Fintype.card (Noise T) : ℚ)
      else 0 := rfl
  rw [hw, he, Nat.cast_pow, Nat.cast_ofNat]
  split <;> simp

theorem channel_flatDyadic (T : SubgroupTestData) : (channelOfFA T).FlatDyadic :=
  ⟨_, channel_dyadic T⟩

theorem W_pos_iff (T : SubgroupTestData) (a : In T) (y : Out1 T) (z : Out2 T) :
    0 < (channelOfFA T).W (inEquiv T a) (out1Equiv T y) (out2Equiv T z) ↔
      (y, z) = respond T a (y.1, z.1) := by
  refine ((spec T).W_pos_iff _ _ _).trans ?_
  simp only [spec, Equiv.symm_apply_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  exact ⟨fun e => Prod.ext e.1 e.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩

namespace MatrixLock

open Relay.Budget (condH condH_message)

variable {Ω : Type} [Fintype Ω] {T : SubgroupTestData} {n M₁ M₂ : ℕ}
    (C : FeedbackBCCode (channelOfFA T) n M₁ M₂) (i : Fin M₁) (x : Fin n → X T)
    (j : Ω → Fin M₂) (q : Ω → Fin n → Q T)

def inputPair (k : Fin n → Bool) (u : Ω) (t : Fin n) : X T × X T :=
  let a := (inEquiv T).symm ((spec T).encAt C i (j u) (fun s => ((x s, k s), q u s)) t)
  (a.2.2.2.2.1, a.2.2.2.1)

omit [Fintype Ω] in
theorem observed_eq :
    observed binary (inputPair C i x j q) = fun k u t =>
      ((out1Equiv T).symm ((spec T).first C i (j u) (fun s => ((x s, k s), q u s)) t)).2 := by
  funext k u t
  rw [VisibleSpec.first, VisibleSpec.run_eq]
  simp only [spec, Equiv.symm_apply_apply]
  rfl

/-- Fix the first message and unmasked tape. The private trial may still
determine both the second message and all challenges and selectors. -/
theorem channel [Nonempty Ω] :
    let f := inputPair C i x j q
    let e := givenTape (fun k u t => (f k u t).2)
    let h := givenTape (observed binary f)
    e / 2 ≤ pairCost binary f ∧ pairCost binary f ≤ 2 * h ∧ e ≤ 2 * h := by
  classical
  have hc : Causal (inputPair C i x j q) := by
    intro k k' u t hk
    unfold inputPair
    rw [(spec T).encAt_congr C i (j u) (e' := fun s => ((x s, k' s), q u s)) t
      (fun s hs => by rw [hk s hs])]
  exact chronological binary Equiv.boolNot binary_sep _ hc Prod.snd

/-- Average the fiberwise lock over the entire first-message and noise space. -/
theorem channel_lock [Nonempty Ω] :
    let f := fun p : ((Fin M₁ × (Fin n → Bool)) × (Fin n → X T)) × Ω =>
      inputPair C p.1.1.1 p.1.2 j q p.1.1.2 p.2
    condH (fun p t => (f p t).2) Prod.fst ≤
      2 * condH (fun p t => binary (p.1.1.2 t) (f p t)) Prod.fst := by
  let S := (Fin M₁ × (Fin n → Bool)) × (Fin n → X T)
  have split (g : Fin M₁ → (Fin n → X T) → (Fin n → Bool) → Ω → Fin n → X T) :
      condH (fun p : S × Ω => g p.1.1.1 p.1.2 p.1.1.2 p.2) Prod.fst =
        𝔼 i, 𝔼 x, givenTape (g i x) := by
    rw [condH_message (fun p : S => g p.1.1 p.2 p.1.2)]
    unfold S
    rw [← univ_product_univ, expect_product, ← univ_product_univ, expect_product]
    refine expect_congr rfl fun i _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun x _ => (condH_message (g i x)).symm
  dsimp only
  rw [split (fun i x k u t => (inputPair C i x j q k u t).2),
    split (fun i x k u t => binary (k t) (inputPair C i x j q k u t)), mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [mul_expect]
  exact expect_le_expect fun x _ => (channel C i x j q).2.2

end MatrixLock

#print axioms VisibleSpec.avgJointError_eq
#print axioms VisibleSpec.encAt_congr
#print axioms uniform_matrix_lock
#print axioms two_fresh_matrix_lock
#print axioms MatrixLock.rectangular
#print axioms MatrixLock.observed_eq
#print axioms MatrixLock.channel
#print axioms MatrixLock.channel_lock
#print axioms channel_dyadic
#print axioms channel_flatDyadic
#print axioms W_pos_iff

/-! ## From the typed response to an algorithm printing the rational table -/

namespace Printer

open IC.Probe (testBitNat packBits xorBitsNat primrec_testBitNat primrec_packBits
  primrec_xorBitsNat primrec_nat_pow)
open Primrec

theorem primrec_xSize : Primrec xSize :=
  primrec_nat_pow.comp (const 2) (nat_mul.comp primrec_u primrec_F)
theorem primrec_uSize : Primrec uSize :=
  primrec_nat_pow.comp (const 2) (nat_mul.comp primrec_u primrec_h)
theorem primrec_qSize : Primrec qSize :=
  nat_mul.comp (primrec_nat_pow.comp (const 2) primrec_b) (primrec_nat_pow.comp (const 4) primrec_u)
theorem primrec_aSize : Primrec aSize :=
  nat_mul.comp (primrec_nat_pow.comp (const 2) primrec_b)
    (nat_mul.comp (IC.Registry.primrec_cardR.comp primrec_clockTest primrec_b)
      (nat_mul.comp (primrec_nat_pow.comp (const 4) primrec_u)
        (nat_mul.comp primrec_xSize (nat_mul.comp primrec_xSize primrec_uSize))))
theorem primrec_bSize : Primrec bSize :=
  nat_mul.comp (nat_mul.comp primrec_xSize (const 2)) primrec_xSize
theorem primrec_cSize : Primrec cSize :=
  nat_mul.comp primrec_qSize (nat_mul.comp primrec_uSize primrec_uSize)
theorem primrec_noiseSize : Primrec noiseSize :=
  nat_mul.comp (nat_mul.comp primrec_xSize (const 2)) primrec_qSize

theorem left {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) (x : A) (y : B) :
    (pairFin f g (x, y)).val / b = (f x).val :=
  congrArg (fun p : Fin a × Fin b => p.1.val) (finProdFinEquiv.symm_apply_apply (f x, g y))

theorem right {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) (x : A) (y : B) :
    (pairFin f g (x, y)).val % b = (g y).val :=
  congrArg (fun p : Fin a × Fin b => p.2.val) (finProdFinEquiv.symm_apply_apply (f x, g y))

theorem pairVal {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) (x : A) (y : B) :
    (pairFin f g (x, y)).val = (g y).val + b * (f x).val := rfl

theorem digit {n : ℕ} (S : Word n) (p : Fin n) :
    (finFunctionFinEquiv S).val / 4 ^ p.val % 4 = (S p).val :=
  congrArg (fun v : Word n => (v p).val) (finFunctionFinEquiv.symm_apply_apply S)

theorem test {A : Type} {d : ℕ} (e : A ≃ Fin d) (x : A → Bool) (p : A) :
    testBitNat (bitsFin e x).val (e p).val = x p := by
  change ((bitsFin e).symm (bitsFin e x)) p = _
  rw [Equiv.symm_apply_apply]

theorem pack {A : Type} {d : ℕ} (e : A ≃ Fin d) (x : A → Bool) (f : ℕ → Bool)
    (hf : ∀ p, f (e p).val = x p) : packBits d f = (bitsFin e x).val := by
  rw [IC.Probe.packBits_eq_bitsToNat]
  change IC.Probe.bitsToNat _ = IC.Probe.bitsToNat (fun i => x (e.symm i))
  apply congrArg IC.Probe.bitsToNat
  funext i
  obtain ⟨p, rfl⟩ := e.surjective i
  rw [Equiv.symm_apply_apply]
  exact hf p

def rawPos (m J l a i : ℕ) :=
  if i < J * m then i + J * m * a else
    let k := i - J * m
    let side := if k < J * l then (if a = 1 ∨ a = 3 then 1 else 0)
      else (if a = 1 ∨ a = 2 then 1 else 0)
    4 * (J * m) + (side + 2 * k)

theorem rawPos_eq (m w J l : ℕ) (a : Fin 4) (i : Slot m w J) :
    rawPos m J l a.val (slotEquiv m w J i).val =
      (posEquiv m w J (Relay.Budget.position l a i)).val := by
  cases i with
  | inl k =>
    change rawPos m J l a.val k.val = k.val + J * m * a.val
    rw [rawPos, ite_eq_left k.isLt]
  | inr k =>
    change rawPos m J l a.val (J * m + k.val) =
      4 * (J * m) + ((finTwoEquiv.symm (Relay.Budget.shared J l a k)).val + 2 * k.val)
    have hn : ¬ J * m + k.val < J * m := by omega
    simp only [rawPos, ite_eq_right hn, Nat.add_sub_cancel_left, Relay.Budget.shared]
    split <;> fin_cases a <;> rfl

variable {A : Type} [Primcodable A]

theorem primrec_rawPos {m J l a i : A → ℕ} (hm : Primrec m) (hJ : Primrec J)
    (hl : Primrec l) (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => rawPos (m x) (J x) (l x) (a x) (i x) := by
  have hd := nat_mul.comp hJ hm
  have hk := nat_sub.comp hi hd
  have hside (k : ℕ) := Primrec.ite
    ((Primrec.eq.comp ha (const 1)).or (Primrec.eq.comp ha (const k))) (const 1) (const 0)
  exact Primrec.ite (nat_lt.comp hi hd) (nat_add.comp hi (nat_mul.comp hd ha))
    (nat_add.comp (nat_mul.comp (const 4) hd)
      (nat_add.comp (Primrec.ite (nat_lt.comp hk (nat_mul.comp hJ hl)) (hside 3) (hside 2))
        (nat_mul.comp (const 2) hk)))

def rawLabel (neg : Bool) (T : SubgroupTestData) (z r fresh p : ℕ) :=
  let a := p / P T
  if a < g T then 1 + IC.Registry.rawLabel (clockTest T) (b T) z r a neg
  else 1 + ordinaryCount T + (if neg then z else fresh)

theorem rawLabel_eq (neg : Bool) (T : SubgroupTestData) (z : Z T) (r : Reg T)
    (fresh : Z T) (p : Fin (u T)) :
    rawLabel neg T z.val r.val fresh.val p.val = portLabel T z r fresh neg p := by
  have he : ((port T).symm p).1.val = p.val / P T := rfl
  unfold rawLabel portLabel
  dsimp only
  simp only [he]
  split <;> rfl

theorem primrec_rawLabel (neg : Bool) {T : A → SubgroupTestData} {z r fresh p : A → ℕ}
    (hT : Primrec T) (hz : Primrec z) (hr : Primrec r) (hf : Primrec fresh) (hp : Primrec p) :
    Primrec fun x => rawLabel neg (T x) (z x) (r x) (fresh x) (p x) := by
  have ha := nat_div.comp hp (primrec_P.comp hT)
  have hc : Primrec fun x => if neg then z x else fresh x := by cases neg <;> assumption
  exact Primrec.ite (nat_lt.comp ha (primrec_g.comp hT))
    (nat_add.comp (const 1) (IC.Registry.primrec_rawLabel neg
      (primrec_clockTest.comp hT) (primrec_b.comp hT) hz hr ha))
    (nat_add.comp (nat_add.comp (const 1) (primrec_ordinaryCount.comp hT)) hc)

def rawRead (neg : Bool) (T : SubgroupTestData) (z r fresh sel x : ℕ) :=
  packBits (u T * h T) fun i =>
    let p := i / h T
    let l := rawLabel neg T z r fresh p
    let a := sel / 4 ^ p % 4
    testBitNat x (rawPos (m T) (J T) l a (i % h T) + F T * p)

theorem rawRead_eq (neg : Bool) (T : SubgroupTestData) (z : Z T) (r : Reg T)
    (fresh : Z T) (S : Word (u T)) (x : X T) :
    rawRead neg T z.val r.val fresh.val (finFunctionFinEquiv S).val (xEquiv T x).val =
      (uEquiv T (read (portLabel T z r fresh neg) S x)).val := by
  refine pack (uIndex T) (fun p => read (portLabel T z r fresh neg) S x p.1 p.2) _ ?_
  rintro ⟨p, k⟩
  have h₁ : (uIndex T (p, k)).val / h T = p.val := left (Equiv.refl _) (slotEquiv ..) p k
  have h₂ : (uIndex T (p, k)).val % h T = (slotEquiv (m T) (w T) (J T) k).val :=
    right (Equiv.refl _) _ _ _
  simp only [h₁, h₂, digit, rawLabel_eq, rawPos_eq]
  exact test (xIndex T) x (p, Relay.Budget.position (portLabel T z r fresh neg p) (S p) k)

theorem primrec_rawRead (neg : Bool) {T : A → SubgroupTestData} {z r fresh sel x : A → ℕ}
    (hT : Primrec T) (hz : Primrec z) (hr : Primrec r) (hf : Primrec fresh)
    (hsel : Primrec sel) (hx : Primrec x) :
    Primrec fun a => rawRead neg (T a) (z a) (r a) (fresh a) (sel a) (x a) := by
  have ht : Primrec fun p : A × ℕ => T p.1 := hT.comp Primrec.fst
  have hp := nat_div.comp snd (primrec_h.comp ht)
  have hl := primrec_rawLabel neg ht (hz.comp fst) (hr.comp fst) (hf.comp fst) hp
  have ha := nat_mod.comp (nat_div.comp (hsel.comp fst) (primrec_nat_pow.comp (const 4) hp)) (const 4)
  have hi := primrec_rawPos (primrec_m.comp ht) (primrec_J.comp ht) hl ha
    (nat_mod.comp snd (primrec_h.comp ht))
  exact primrec_packBits (nat_mul.comp (primrec_u.comp hT) (primrec_h.comp hT))
    (primrec_testBitNat.comp (hx.comp fst)
      (nat_add.comp hi (nat_mul.comp (primrec_F.comp ht) hp))).to₂

def rawBody (T : SubgroupTestData) (a x k fresh sel : ℕ) : ℕ × ℕ :=
  let d₄ := xSize T * uSize T
  let d₃ := xSize T * d₄
  let d₂ := 4 ^ u T * d₃
  let d₁ := IC.Registry.cardR (clockTest T) (b T) * d₂
  let z := a / d₁
  let r := a % d₁ / d₂
  let R := a % d₁ % d₂ / d₃
  let xhat := a % d₁ % d₂ % d₃ / d₄
  let t := a % d₁ % d₂ % d₃ % d₄ / uSize T
  let v := a % d₁ % d₂ % d₃ % d₄ % uSize T
  let A := rawRead false T z r fresh sel x
  let D := rawRead true T z r fresh R xhat
  (if k = 1 then xorBitsNat (u T * F T) t xhat else t,
    xorBitsNat (u T * h T) v A + uSize T * D)

private theorem xorBitsFin {I : Type} {d : ℕ} (e : I ≃ Fin d) (x y : I → Bool) :
    xorBitsNat d (bitsFin e x).val (bitsFin e y).val = (bitsFin e (fun p => x p ^^ y p)).val := by
  change xorBitsNat d (IC.Probe.bitsToNat (x ∘ e.symm)) (IC.Probe.bitsToNat (y ∘ e.symm)) =
    IC.Probe.bitsToNat (IC.Probe.xorBits (x ∘ e.symm) (y ∘ e.symm))
  exact IC.Probe.xorBitsNat_eq _ _

theorem xorX (T : SubgroupTestData) (x y : X T) :
    xorBitsNat (u T * F T) (xEquiv T x).val (xEquiv T y).val =
      (xEquiv T (fun p => x p ^^ y p)).val := by
  unfold xEquiv
  exact xorBitsFin (xIndex T) x y

theorem xorU (T : SubgroupTestData) (x y : U T) :
    xorBitsNat (u T * h T) (uEquiv T x).val (uEquiv T y).val =
      (uEquiv T (fun p l => x p l ^^ y p l)).val := by
  unfold uEquiv
  exact xorBitsFin (uIndex T) (Function.uncurry x) (Function.uncurry y)

theorem rawBody_eq (T : SubgroupTestData) (a : In T) (x : X T) (k : Bool) (fresh : Z T)
    (sel : Word (u T)) :
    rawBody T (inEquiv T a).val (xEquiv T x).val (finTwoEquiv.symm k).val fresh.val
        (finFunctionFinEquiv sel).val =
      let o := respond T a ((x, k), fresh, sel)
      ((xEquiv T o.1.2).val, (pairFin (uEquiv T) (uEquiv T) o.2.2).val) := by
  rcases a with ⟨z, r, R, xhat, t, v⟩
  simp only [rawBody, inEquiv, left, right, Equiv.refl_apply, rawRead_eq, xorX, xorU]
  simp only [respond, pairVal]
  cases k <;> rfl

theorem primrec_rawBody {T : A → SubgroupTestData} {a x k fresh sel : A → ℕ}
    (hT : Primrec T) (ha : Primrec a) (hx : Primrec x) (hk : Primrec k)
    (hf : Primrec fresh) (hs : Primrec sel) :
    Primrec fun i => rawBody (T i) (a i) (x i) (k i) (fresh i) (sel i) := by
  have hX := primrec_xSize.comp hT
  have hU := primrec_uSize.comp hT
  have hu := primrec_u.comp hT
  have d₄ := nat_mul.comp hX hU
  have d₃ := nat_mul.comp hX d₄
  have d₂ := nat_mul.comp (primrec_nat_pow.comp (const 4) hu) d₃
  have d₁ := nat_mul.comp (IC.Registry.primrec_cardR.comp
    (primrec_clockTest.comp hT) (primrec_b.comp hT)) d₂
  have a₁ := nat_mod.comp ha d₁
  have a₂ := nat_mod.comp a₁ d₂
  have a₃ := nat_mod.comp a₂ d₃
  have a₄ := nat_mod.comp a₃ d₄
  have hz := nat_div.comp ha d₁
  have hr := nat_div.comp a₁ d₂
  have hR := nat_div.comp a₂ d₃
  have hx' := nat_div.comp a₃ d₄
  have ht := nat_div.comp a₄ hU
  have hv := nat_mod.comp a₄ hU
  have hA := primrec_rawRead false hT hz hr hf hs hx
  have hD := primrec_rawRead true hT hz hr hf hR hx'
  exact (Primrec.ite (Primrec.eq.comp hk (const 1))
      (primrec_xorBitsNat (nat_mul.comp hu (primrec_F.comp hT)) ht hx') ht).pair
    (nat_add.comp (primrec_xorBitsNat (nat_mul.comp hu (primrec_h.comp hT)) hv hA)
      (nat_mul.comp hU hD))

/-- Parse the visible part of each output and check the other fields. The
singleton input of the reusable rational-table format is ignored. -/
def entry (T : SubgroupTestData) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let y := p.2.2.1
  let z := p.2.2.2
  let r := y / xSize T
  let q := z / (uSize T * uSize T)
  if (y % xSize T, z % (uSize T * uSize T)) =
    rawBody T p.1 (r / 2) (r % 2) (q / 4 ^ u T) (q % 4 ^ u T)
  then (1, noiseSize T) else (0, 1)

theorem primrec_entry : Primrec₂ entry := by
  have ht : Primrec fun p : SubgroupTestData × ℕ × ℕ × ℕ × ℕ => p.1 := .fst
  have ha : Primrec fun p : SubgroupTestData × ℕ × ℕ × ℕ × ℕ => p.2.1 := fst.comp snd
  have hy : Primrec fun p : SubgroupTestData × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have hz : Primrec fun p : SubgroupTestData × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have hb := primrec_xSize.comp ht
  have hc := nat_mul.comp (primrec_uSize.comp ht) (primrec_uSize.comp ht)
  have hd := primrec_nat_pow.comp (const 4) (primrec_u.comp ht)
  have hr := nat_div.comp hy hb
  have hq := nat_div.comp hz hc
  have he := primrec_rawBody ht ha (nat_div.comp hr (const 2)) (nat_mod.comp hr (const 2))
    (nat_div.comp hq hd) (nat_mod.comp hq hd)
  exact Primrec.ite (Primrec.eq.comp ((nat_mod.comp hy hb).pair (nat_mod.comp hz hc)) he)
    ((const 1).pair (primrec_noiseSize.comp ht)) (const (0, 1))

private theorem ratPair {d : ℕ} (hd : 0 < d) :
    Relay.RationalRelayChannel.ratToPair (1 / (d : ℚ)) = (1, d) := by
  simpa [Relay.RationalRelayChannel.pairToRat] using
    Relay.RationalRelayChannel.ratToPair_pairToRat (1, d) ⟨hd, Nat.coprime_one_left _⟩

private theorem visibleEntry {E : Type} [Fintype E] [Nonempty E] (S : VisibleSpec E)
    {d : ℕ} (hd : Fintype.card E = d) (a : Fin S.a) (y : Fin S.b) (z : Fin S.c)
    {p : Prop} [Decidable p] (hp : p ↔ 0 < S.channel.W a y z) :
    (if p then (1, d) else (0, 1)) = Relay.RationalRelayChannel.ratToPair (S.channel.W a y z) := by
  subst d
  rw [S.W_pos_iff] at hp
  change _ = Relay.RationalRelayChannel.ratToPair
    (if (y, z) = S.out a (S.seed (y, z)) then 1 / (Fintype.card E : ℚ) else 0)
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
    exact (ratPair Fintype.card_pos).symm
  · rw [ite_eq_right h, ite_eq_right (mt hp.mpr h)]
    rfl

theorem entry_eq (T : SubgroupTestData) (a : Fin (aSize T)) (i : ℕ) (y : Fin (bSize T))
    (z : Fin (cSize T)) :
    entry T (a.val, i, y.val, z.val) =
      Relay.RationalRelayChannel.ratToPair ((channelOfFA T).W a y z) := by
  unfold entry
  refine visibleEntry (spec T) (card_noise T) a y z ?_
  obtain ⟨a, rfl⟩ := (inEquiv T).surjective a
  obtain ⟨⟨⟨x, k⟩, H⟩, rfl⟩ := (out1Equiv T).surjective y
  obtain ⟨⟨⟨fresh, sel⟩, D, V⟩, rfl⟩ := (out2Equiv T).surjective z
  rw [W_pos_iff]
  simp only [out1Equiv, out2Equiv, qEquiv, left, right, Equiv.refl_apply, rawBody_eq,
    Prod.mk.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq]
  rcases a with ⟨z, r, R, xhat, t, v⟩
  simp only [respond, Prod.mk.injEq, true_and]

end Printer

theorem computable_channelOfFA : Computable channelOfFA := by
  apply (FeedbackDMBC.computable_iff channelOfFA).mpr
  refine Relay.RationalRelayChannel.computable_of_table _ ?_ Printer.primrec_entry.to_comp ?_
  · exact (Printer.primrec_aSize.pair ((Primrec.const 1).pair
      (Printer.primrec_bSize.pair Printer.primrec_cSize))).to_comp
  · exact fun T a i y z => Printer.entry_eq T a i.val y z

#print axioms computable_channelOfFA

/-! ## Delay-safe zero-error codes -/

/-- Each active time carries all the second user's chunks. For each port the
matching is a permutation of times, fixed before the fresh tape is sampled. -/
structure Routing (n d u : ℕ) (Z R : Type) (label : Z → R → Z → Bool → Fin u → ℕ) where
  send : Fin d ↪ Fin n
  next : Fin u → Equiv.Perm (Fin n)
  site : (Fin n → Z) → Fin n → Z × R
  causal : ∀ z z' t, (∀ i < t, z i = z' i) → site z t = site z' t
  forward : ∀ a p, send a < next p (send a)
  agree : ∀ z a p,
    label (site z (send a)).1 (site z (send a)).2 (z (send a)) false p =
    label (site z (next p (send a))).1 (site z (next p (send a))).2
      (z (next p (send a))) true p

abbrev Schedule (T : SubgroupTestData) (n d : ℕ) :=
  Routing n d (u T) (Z T) (Reg T) (portLabel T)

namespace Schedule

variable {T : SubgroupTestData} {n d : ℕ} (D : Schedule T n d)

def copyX (x : Fin n → X T) (t : Fin n) : X T := fun p =>
  let i := (D.next p.1).symm t
  if i < t then x i p else false

def copyR (q : Fin n → Q T) (t : Fin n) : Word (u T) := fun p =>
  let i := (D.next p).symm t
  if i < t then (q i).2 p else 0

def labels (q : Fin n → Q T) (t : Fin n) (neg : Bool) : Fin (u T) → ℕ :=
  let c := D.site (fun i => (q i).1) t
  portLabel T c.1 c.2 (q t).1 neg

def symbol (v₁ : Fin n → X T) (v₂ : Fin d → U T) (x : Fin n → X T) (q : Fin n → Q T)
    (t : Fin n) : In T :=
  let c := D.site (fun i => (q i).1) t
  (c.1, c.2, D.copyR q t, D.copyX x t, v₁ t, Function.extend D.send v₂ (fun _ _ _ => false) t)

theorem symbol_congr (v₁ v₂) {x x' : Fin n → X T} {q q' : Fin n → Q T} (t : Fin n)
    (hx : ∀ i < t, x i = x' i) (hq : ∀ i < t, q i = q' i) :
    D.symbol v₁ v₂ x q t = D.symbol v₁ v₂ x' q' t := by
  have hs := D.causal (fun i => (q i).1) (fun i => (q' i).1) t
    (fun i hi => congrArg Prod.fst (hq i hi))
  have hr : D.copyR q t = D.copyR q' t := by
    funext p
    unfold copyR
    dsimp only
    split
    · rename_i hi
      rw [hq _ hi]
    · rfl
  have he : D.copyX x t = D.copyX x' t := by
    funext p
    unfold copyX
    dsimp only
    split
    · rename_i hi
      rw [hx _ hi]
    · rfl
  simp only [symbol, hs, hr, he]

theorem matched (x : Fin n → X T) (q : Fin n → Q T) (a : Fin d) (p : Fin (u T)) :
    let t := D.send a
    let t' := D.next p t
    read (D.labels q t' true) (D.copyR q t') (D.copyX x t') p =
      read (D.labels q t false) (q t).2 (x t) p := by
  have hl : D.labels q (D.send a) false p = D.labels q (D.next p (D.send a)) true p :=
    D.agree (fun i => (q i).1) a p
  simp only [Relay.Budget.read, hl, copyR, copyX, Equiv.symm_apply_apply,
    ite_eq_left (D.forward a p)]

def msg1 (T : SubgroupTestData) (n : ℕ) : (Fin n → X T) ≃ Fin (xSize T ^ n) :=
  ((Equiv.refl _).arrowCongr (xEquiv T)).trans finFunctionFinEquiv

def msg2 (T : SubgroupTestData) (d : ℕ) : (Fin d → U T) ≃ Fin (uSize T ^ d) :=
  ((Equiv.refl _).arrowCongr (uEquiv T)).trans finFunctionFinEquiv

def decode1 (y : Fin n → Out1 T) (t : Fin n) : X T :=
  mask (y t).1.2 (y t).2 (D.copyX (fun i => (y i).1.1) t)

def decode2 (z : Fin n → Out2 T) (a : Fin d) : U T :=
  fun p l => (z (D.send a)).2.2 p l ^^ (z (D.next p (D.send a))).2.1 p l

def code : FeedbackBCCode (channelOfFA T) n (xSize T ^ n) (uSize T ^ d) where
  enc t i j y z :=
    let Y := FeedbackBCCode.extend ⟨0, (spec T).b_pos⟩ t y
    let Z' := FeedbackBCCode.extend ⟨0, (spec T).c_pos⟩ t z
    inEquiv T (D.symbol ((msg1 T n).symm i) ((msg2 T d).symm j)
      (fun r => ((out1Equiv T).symm (Y r)).1.1) (fun r => ((out2Equiv T).symm (Z' r)).1) t)
  dec1 y := msg1 T n (D.decode1 ((out1Equiv T).symm ∘ y))
  dec2 z := msg2 T d (D.decode2 ((out2Equiv T).symm ∘ z))

theorem code_input (i j y z t) : D.code.input i j y z t =
    inEquiv T (D.symbol ((msg1 T n).symm i) ((msg2 T d).symm j)
      (fun r => ((out1Equiv T).symm (y r)).1.1) (fun r => ((out2Equiv T).symm (z r)).1) t) := by
  unfold FeedbackBCCode.input code
  apply congrArg (inEquiv T)
  apply D.symbol_congr <;> intro r hr <;> rw [FeedbackBCCode.extend_past _ _ hr]

theorem correct (v₁ : Fin n → X T) (v₂ : Fin d → U T) (y : Fin n → Out1 T) (z : Fin n → Out2 T)
    (ho : ∀ t, (y t, z t) = respond T
      (D.symbol v₁ v₂ (fun i => (y i).1.1) (fun i => (z i).1) t) ((y t).1, (z t).1)) :
    D.decode1 y = v₁ ∧ D.decode2 z = v₂ := by
  let x := fun i => (y i).1.1
  let q := fun i => (z i).1
  constructor
  · funext t
    have ht : (y t).2 = mask (y t).1.2 (v₁ t) (D.copyX x t) :=
      congrArg (fun o : Out1 T × Out2 T => o.1.2) (ho t)
    change mask (y t).1.2 (y t).2 (D.copyX x t) = v₁ t
    rw [ht, unmask]
  · have hd (t) : (z t).2.1 = read (D.labels q t true) (D.copyR q t) (D.copyX x t) :=
      congrArg (fun o : Out1 T × Out2 T => o.2.2.1) (ho t)
    have hv (t) : (z t).2.2 = fun p l =>
        Function.extend D.send v₂ (fun _ _ _ => false) t p l ^^
          read (D.labels q t false) (q t).2 (x t) p l :=
      congrArg (fun o : Out1 T × Out2 T => o.2.2.2) (ho t)
    funext a p l
    unfold decode2
    rw [hv, hd, D.send.injective.extend_apply, D.matched x q a p]
    simp

theorem zeroError : D.code.ZeroError := by
  intro i j y z hp
  let Y := (out1Equiv T).symm ∘ y
  let Z' := (out2Equiv T).symm ∘ z
  have ho (t) := (D.code.blockProb_pos_iff ..).mp hp t
  have hc := D.correct ((msg1 T n).symm i) ((msg2 T d).symm j) Y Z' (by
    intro t
    apply (W_pos_iff ..).mp
    simpa only [Y, Z', Function.comp_apply, Equiv.apply_symm_apply, D.code_input] using ho t)
  exact ⟨(msg1 T n).eq_symm_apply.mp hc.1, (msg2 T d).eq_symm_apply.mp hc.2⟩

end Schedule

#print axioms Schedule.zeroError

section Layers

variable {T : SubgroupTestData} {σ : FiniteAction T.nGen}

private theorem block_lt {k n : ℕ} {a a' : Fin k} (ha : a < a') (t t' : Fin n) :
    finProdFinEquiv (a, t) < finProdFinEquiv (a', t') := by
  have hh := Nat.mul_le_mul_left n (show a.val + 1 ≤ a'.val from ha)
  rw [Nat.mul_succ] at hh
  change t.val + n * a.val < t'.val + n * a'.val
  omega

private theorem rotate_lt {k : ℕ} (a : Fin k) : a.castSucc < finRotate (k + 1) a.castSucc := by
  rw [← Fin.val_fin_lt, coe_finRotate_of_ne_last (Fin.castSucc_lt_last a).ne]
  exact Nat.lt_succ_self _

private def active (k N : ℕ) : Fin (k * (k * N)) ↪ Fin ((k + 1) * ((k + 1) * N)) where
  toFun a :=
    let p := finProdFinEquiv.symm a
    finProdFinEquiv (p.1.castSucc, p.2.castLE (Nat.mul_le_mul_right N (Nat.le_succ k)))
  inj' := by
    intro a a' he
    have hp := Prod.mk.inj (finProdFinEquiv.injective he)
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.castSucc_injective _ hp.1)
      (Fin.castLE_injective _ hp.2))

private theorem active_apply (k N : ℕ) (a : Fin k) (t : Fin (k * N)) :
    active k N (finProdFinEquiv (a, t)) =
      finProdFinEquiv (a.castSucc, t.castLE (Nat.mul_le_mul_right N (Nat.le_succ k))) := by
  let p := finProdFinEquiv.symm (finProdFinEquiv (a, t))
  change finProdFinEquiv (p.1.castSucc, p.2.castLE (Nat.mul_le_mul_right N (Nat.le_succ k))) = _
  simp only [p, Equiv.symm_apply_apply]

def previous {n : ℕ} (k : ℕ) (z : Fin ((k + 1) * n) → Z T) (a : Fin (k + 1)) : Fin n → Z T :=
  let a' := (finRotate (k + 1)).symm a
  if a' < a then fun t => z (finProdFinEquiv (a', t)) else fun _ => ⟨0, Nat.two_pow_pos _⟩

theorem previous_congr {n : ℕ} (k : ℕ) (z z' : Fin ((k + 1) * n) → Z T) (a : Fin (k + 1))
    (t : Fin n) (hz : ∀ i < finProdFinEquiv (a, t), z i = z' i) :
    previous k z a = previous k z' a := by
  unfold previous
  dsimp only
  split
  · rename_i ha
    exact funext fun r => hz _ (block_lt ha r t)
  · rfl

theorem previous_next {n : ℕ} (k : ℕ) (z : Fin ((k + 1) * n) → Z T) (a : Fin k)
    (t : Fin n) : previous k z (finRotate (k + 1) a.castSucc) t =
      z (finProdFinEquiv (a.castSucc, t)) := by
  simp only [previous, Equiv.symm_apply_apply, ite_eq_left (rotate_lt a)]

private def routes (T : SubgroupTestData) {n : ℕ} (τ : Fin (g T) → Equiv.Perm (Fin n))
    (k : ℕ) (p : Fin (u T)) : Equiv.Perm (Fin ((k + 1) * n)) :=
  let i := ((port T).symm p).1
  if hi : i.val < g T then
    finProdFinEquiv.permCongr ((Equiv.refl _).prodCongr (τ ⟨i.val, hi⟩))
  else finProdFinEquiv.permCongr ((finRotate (k + 1)).prodCongr (Equiv.refl _))

private theorem routes_ord {n : ℕ} (τ : Fin (g T) → Equiv.Perm (Fin n)) (k : ℕ)
    (p : Fin (u T)) (hi : ((port T).symm p).1.val < g T) (a : Fin (k + 1)) (t : Fin n) :
    routes T τ k p (finProdFinEquiv (a, t)) =
      finProdFinEquiv (a, τ ⟨_, hi⟩ t) := by
  simp only [routes, dite_eq_left hi, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem routes_extra {n : ℕ} (τ : Fin (g T) → Equiv.Perm (Fin n)) (k : ℕ)
    (p : Fin (u T)) (hi : ¬ ((port T).symm p).1.val < g T) (a : Fin (k + 1)) (t : Fin n) :
    routes T τ k p (finProdFinEquiv (a, t)) =
      finProdFinEquiv (finRotate (k + 1) a, t) := by
  simp only [routes, dite_eq_right hi, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Use `k+1` superblocks of `k+1` layers. Dropping all second-user chunks
in the last layer or last superblock (even those not needed for padding)
avoids any wrap-around dependence and costs a vanishing fraction. -/
theorem schedule_exists (hy : K2.FA.Perfect T σ) (k : ℕ) :
    Nonempty (Schedule T ((k + 1) * ((k + 1) * σ.N)) (k * (k * σ.N))) := by
  let n := (k + 1) * σ.N
  let τ := Relay.Clock.layered σ (Nat.succ_pos k)
  have hτ : K2.FA.Perfect (clockTest T) τ := Relay.Clock.yes hy _
  choose reg hreg using fun z : Fin n → Z T =>
    IC.Registry.yes_model (T := clockTest T) τ hτ (b T) z
  let site (z : Fin ((k + 1) * n) → Z T) (t : Fin ((k + 1) * n)) :=
    let p := finProdFinEquiv.symm t
    let old := previous k z p.1
    (old p.2, reg old p.2)
  refine ⟨⟨active k σ.N, routes T τ.σ k, site, ?_, ?_, ?_⟩⟩
  · intro z z' t
    obtain ⟨⟨a, r⟩, rfl⟩ := (finProdFinEquiv (m := k + 1) (n := n)).surjective t
    intro hz
    simp only [site, Equiv.symm_apply_apply, previous_congr k z z' a r hz]
  · intro j p
    obtain ⟨⟨a, t⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := k * σ.N)).surjective j
    let r : Fin n := t.castLE (Nat.mul_le_mul_right σ.N (Nat.le_succ k))
    rw [active_apply]
    change finProdFinEquiv (a.castSucc, r) < routes T τ.σ k p (finProdFinEquiv (a.castSucc, r))
    by_cases hi : ((port T).symm p).1.val < g T
    · rw [routes_ord τ.σ k p hi a.castSucc r]
      have hr : r < τ.σ ⟨_, hi⟩ r := Relay.Clock.layered_forward σ (Nat.succ_pos k) _ r t.isLt
      exact Nat.add_lt_add_right hr _
    · rw [routes_extra τ.σ k p hi a.castSucc r]
      exact block_lt (rotate_lt a) r r
  · intro z j p
    obtain ⟨⟨a, t⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := k * σ.N)).surjective j
    let r : Fin n := t.castLE (Nat.mul_le_mul_right σ.N (Nat.le_succ k))
    rw [active_apply]
    by_cases hi : ((port T).symm p).1.val < g T
    · rw [routes_ord τ.σ k p hi a.castSucc r]
      simp only [site, Equiv.symm_apply_apply, portLabel, dite_eq_left hi]
      exact congrArg (fun l => 1 + Fin.val l) (hreg (previous k z a.castSucc) (r, ⟨_, hi⟩))
    · rw [routes_extra τ.σ k p hi a.castSucc r]
      simp only [site, Equiv.symm_apply_apply, portLabel, dite_eq_right hi, previous_next,
        Bool.false_eq_true, ↓reduceIte, r]

theorem yes_zeroErrorCode (hy : K2.FA.Perfect T σ) (k : ℕ) :
    ∃ C : FeedbackBCCode (channelOfFA T) ((k + 1) * ((k + 1) * σ.N))
      (xSize T ^ ((k + 1) * ((k + 1) * σ.N))) (uSize T ^ (k * (k * σ.N))), C.ZeroError := by
  obtain ⟨D⟩ := schedule_exists hy k
  exact ⟨D.code, D.zeroError⟩

private theorem yes_rate {x v N k : ℕ} (hn : 0 < N) {ε : ℝ} (he : 0 < ε)
    (hk : 2 * (v : ℝ) / ε < k) :
    let n := (k + 1) * ((k + 1) * N)
    let d := k * (k * N)
    ((x + v : ℕ) : ℝ) ≤
      Real.logb 2 ((↑((2 ^ x : ℕ) ^ n) : ℝ) * ↑((2 ^ v : ℕ) ^ d)) / n + ε := by
  dsimp only
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have hh : 2 * (v : ℝ) ≤ ε * (k + 1) := by linarith [(div_lt_iff₀ he).mp hk]
  have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((k : ℝ) + 1) * N by positivity)
  linarith only [hm, show (0 : ℝ) ≤ (v : ℝ) * N by positivity]

theorem yes_zero_error_capacity (hy : ∃ σ, K2.FA.Perfect T σ) :
    (benchB T : ℝ) ≤ FeedbackBCZeroErrorSumCapacity (channelOfFA T) := by
  obtain ⟨σ, hσ⟩ := hy
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((u T * h T : ℕ) : ℝ) / ε)
  obtain ⟨C, hC⟩ := yes_zeroErrorCode hσ k
  have hn := Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (Nat.succ_pos k) σ.N_pos)
  have hrate := yes_rate (x := u T * F T) (v := u T * h T) σ.N_pos he hk
  exact hrate.trans (add_le_add
    (le_csSup (feedbackBCZeroErrorSumRates_bddAbove (channelOfFA T)) ⟨_, _, _, C, hn, hC, rfl⟩)
    le_rfl)

end Layers

#print axioms yes_zeroErrorCode
#print axioms yes_zero_error_capacity

/-! ## Finite-block cuts for both receivers, including arbitrary feedback -/

namespace Cut

/-- Augment one receiver's observation by enough hidden bits to recover
the noise for each fixed input. On successful trials the other message and
the augmented word then determine both messages, and hence the noise tape
by strict causality. The augmentation need not be available to the decoder. -/
theorem count {E A : Type} [Fintype E] [Nonempty E] [Fintype A]
    (S : VisibleSpec E) {n M1 M2 K d : ℕ} (C : FeedbackBCCode S.channel n M1 M2)
    (side : Fin M1 → Fin M2 → Fin K) (aug : Fin S.a → E → A)
    (hinj : ∀ x, Function.Injective (aug x)) (hsize : Fintype.card A = Fintype.card E * d)
    (decode : Fin K → (Fin n → A) → Fin M1 × Fin M2)
    (hdec : ∀ i j e, C.dec1 (S.first C i j e) = i ∧ C.dec2 (S.second C i j e) = j →
      decode (side i j) (fun t => aug (S.encAt C i j e t) (e t)) = (i, j)) :
    (1 - C.avgJointError) * ((M1 : ℝ) * M2) ≤ K * (d : ℝ) ^ n := by
  classical
  let : NeZero M1 := ⟨C.M1_pos.ne'⟩
  let : NeZero M2 := ⟨C.M2_pos.ne'⟩
  let Ω := Fin M1 × Fin M2 × (Fin n → E)
  let ok (p : Ω) := C.dec1 (S.first C p.1 p.2.1 p.2.2) = p.1 ∧
    C.dec2 (S.second C p.1 p.2.1 p.2.2) = p.2.1
  let good := univ.filter ok
  let f (p : Ω) := (side p.1 p.2.1, fun t => aug (S.encAt C p.1 p.2.1 p.2.2 t) (p.2.2 t))
  have hi : Set.InjOn f ↑good := by
    rintro ⟨i, j, e⟩ hp ⟨i', j', e'⟩ hq h
    have he := (hdec i j e (mem_filter.mp hp).2).symm.trans
      ((congrArg (Function.uncurry decode) h).trans (hdec i' j' e' (mem_filter.mp hq).2))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hx : e = e' := by
      funext t
      induction t using WellFoundedLT.induction with
      | ind t ih =>
        have ht : aug (S.encAt C i j e t) (e t) = aug (S.encAt C i j e' t) (e' t) :=
          congrFun (congrArg Prod.snd h) t
        rw [S.encAt_congr C i j t ih] at ht
        exact hinj _ ht
    rw [hx]
  have hk := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi
  rw [card_univ] at hk
  have hs : 1 - C.avgJointError = (good.card : ℝ) / Fintype.card Ω := by
    have ho : (good.card : ℝ) = ∑ p : Ω, if ok p then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [good]
    rw [ho, ← Fintype.expect_eq_sum_div_card, S.avgJointError_eq, sub_eq_iff_eq_add,
      ← expect_add_distrib]
    refine (Fintype.expect_const (ι := Ω) (1 : ℝ)).symm.trans (expect_congr rfl fun p _ => ?_)
    dsimp only [ok]
    split <;> simp_all only [zero_add, add_zero]
  have hm := ((eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mp hs).le.trans
    (Nat.cast_le.mpr hk)
  simp only [Ω, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, hsize, Nat.cast_mul,
    Nat.cast_pow, mul_pow] at hm
  apply le_of_mul_le_mul_right _ (pow_pos
    (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card E) n)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hm

open Relay.Budget (positions card_positions splitRead card_pos_type)

abbrev Rest (T : SubgroupTestData) := Fin (u T * F T - u T * h T) → Bool

def split (T : SubgroupTestData) (l : Fin (u T) → ℕ) (s : Word (u T)) :
    X T ≃ U T × Rest T := by
  classical
  let e : {k // k ∉ positions (m T) (w T) (J T) l s} ≃ Fin (u T * F T - u T * h T) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_positions,
        Fintype.card_prod, Fintype.card_fin, card_pos_type, Fintype.card_fin]
      rfl)
  exact (splitRead (m T) (w T) (J T) l s).trans
    ((Equiv.refl _).prodCongr (e.arrowCongr (Equiv.refl Bool)))

def second (T : SubgroupTestData) (a : In T) (e : Noise T) : Out2 T × Bool × Rest T :=
  ((respond T a e).2, e.1.2,
    (split T (portLabel T a.1 a.2.1 e.2.1 false) e.2.2 e.1.1).2)

theorem second_inj (T : SubgroupTestData) (a : In T) : Function.Injective (second T a) := by
  rcases a with ⟨z, r, R, xhat, t, v⟩
  rintro ⟨⟨x, k⟩, q⟩ ⟨⟨x', k'⟩, q'⟩ h
  have hq : q = q' := congrArg (fun p : Out2 T × Bool × Rest T => p.1.1) h
  subst q'
  have hx : x = x' := by
    apply (split T (portLabel T z r q.1 false) q.2).injective
    refine Prod.ext ?_ (congrArg (fun p : Out2 T × Bool × Rest T => p.2.2) h)
    funext i j
    have hv : (v i j ^^ read (portLabel T z r q.1 false) q.2 x i j) =
        (v i j ^^ read (portLabel T z r q.1 false) q.2 x' i j) :=
      congrArg (fun p : Out2 T × Bool × Rest T => p.1.2.2 i j) h
    have hr := Bool.xor_right_inj.mp hv
    exact hr
  exact Prod.ext (Prod.ext hx (congrArg (fun p : Out2 T × Bool × Rest T => p.2.1) h)) rfl

theorem second_size (T : SubgroupTestData) :
    Fintype.card (Out2 T × Bool × Rest T) = Fintype.card (Noise T) * uSize T := by
  have hx := Fintype.card_congr (split T (fun _ => 0) (fun _ => 0))
  have hu : Fintype.card (U T) = uSize T :=
    (Fintype.card_congr (uEquiv T)).trans (Fintype.card_fin _)
  rw [Fintype.card_prod] at hx
  simp only [Out2, Noise, Fintype.card_prod, hx, hu]
  ring

end Cut

set_option maxHeartbeats 800000 in
theorem finite_cut {T : SubgroupTestData} {n M1 M2 : ℕ}
    (C : FeedbackBCCode (channelOfFA T) n M1 M2) :
    (1 - C.avgJointError) * M1 ≤ (xSize T : ℝ) ^ n ∧
    (1 - C.avgJointError) * M2 ≤ (uSize T : ℝ) ^ n := by
  constructor
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr C.M2_pos : (0 : ℝ) < M2)
    rw [mul_assoc, mul_comm ((xSize T : ℝ) ^ n)]
    refine Cut.count (spec T) C (fun _ j => j)
      (fun x e => (e, (respond T ((inEquiv T).symm x) e).1.2)) ?_ ?_
      (fun j w => (C.dec1 (fun t => out1Equiv T ((w t).1.1, (w t).2)), j)) ?_
    · exact fun _ _ _ he => (Prod.mk.inj he).1
    · rw [Fintype.card_prod, Fintype.card_congr (xEquiv T), Fintype.card_fin]
    · intro i j e h
      exact Prod.ext ((congrArg C.dec1 (funext fun t =>
        congrArg Prod.fst ((spec T).run_eq C i j e t).symm)).trans h.1) rfl
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr C.M1_pos : (0 : ℝ) < M1)
    rw [mul_assoc, mul_comm (M2 : ℝ), mul_comm ((uSize T : ℝ) ^ n)]
    refine Cut.count (spec T) C (fun i _ => i)
      (fun x => Cut.second T ((inEquiv T).symm x)) (fun _ => Cut.second_inj _ _)
      (Cut.second_size T) (fun i w => (i, C.dec2 (fun t => out2Equiv T (w t).1))) ?_
    intro i j e h
    exact Prod.ext rfl ((congrArg C.dec2 (funext fun t =>
      congrArg Prod.snd ((spec T).run_eq C i j e t).symm)).trans h.2)

private theorem cut_log {M d n : ℕ} {e : ℝ} (hm : 0 < M) (he : e ≤ 1 / 2)
    (hv : (1 - e) * M ≤ ((2 ^ d : ℕ) : ℝ) ^ n) :
    Real.logb 2 M ≤ n * (d : ℝ) + 1 := by
  have h : (M : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) ^ n * 2 := by
    linarith only [hv, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M)]
  refine (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) h).trans_eq ?_
  rw [Real.logb_mul (by positivity) two_ne_zero, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem capacity_cut (T : SubgroupTestData) :
    FeedbackBCSumCapacity (channelOfFA T) ≤ benchB T := by
  refine csSup_le ⟨0, zero_feedbackBCSumAchievable _⟩ ?_
  intro R hr
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε / 2))
  obtain ⟨n, M1, M2, C, hnN, hn, rate, err⟩ :=
    (show FeedbackBCSumAchievable _ R from hr).2 (min (ε / 2) (1 / 2))
      (lt_min (half_pos he) (by norm_num)) N
  obtain ⟨h1, h2⟩ := finite_cut C
  have hE := err.trans (min_le_right _ _)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := (div_lt_iff₀ (half_pos he)).mp (hN.trans_le (Nat.cast_le.mpr hnN))
  rw [Real.logb_mul (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne'),
    le_div_iff₀ hn'] at rate
  apply le_of_mul_le_mul_right _ hn'
  rw [benchB, Nat.cast_add]
  linarith only [rate, hs, mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (1 / 2)) hn'.le,
    cut_log C.M1_pos hE h1, cut_log C.M2_pos hE h2]

theorem yes_capacities {T : SubgroupTestData} (hy : ∃ σ, K2.FA.Perfect T σ) :
    FeedbackBCZeroErrorSumCapacity (channelOfFA T) = benchB T ∧
    FeedbackBCSumCapacity (channelOfFA T) = benchB T := by
  have lo := yes_zero_error_capacity hy
  have mid := feedbackBCZeroErrorSumCapacity_le_sumCapacity (channelOfFA T)
  have hi := capacity_cut T
  exact ⟨le_antisymm (mid.trans hi) lo, le_antisymm hi (lo.trans mid)⟩

#print axioms Cut.count
#print axioms finite_cut
#print axioms capacity_cut
#print axioms yes_capacities

/-! ## The extra port and an adaptive registry lower bound -/

def blockLabel (T : SubgroupTestData) {n : ℕ} (z : Fin n → Z T) (r : Fin n → Reg T)
    (fresh : Fin n → Z T) (neg : Bool) (j : Fin (n * u T)) : ℕ :=
  let p := finProdFinEquiv.symm j
  portLabel T (z p.1) (r p.1) (fresh p.1) neg p.2

namespace Transport

open IC.Registry (uniform uniform_sum uniform_pos err err_le_of_eq dH labels)
open Relay.Budget (H condH condH_le_score H_le_of_factors)
open Relay.Replication (mismatch)

variable {T : SubgroupTestData} {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- A flag and, on disagreement only, a literal challenge suffice to recover
the fresh word from the claims. This linear charge works on every fiber. -/
private theorem transport_cost {d : ℕ} (fresh z : Ω → Fin n → Challenge d)
    (π : Equiv.Perm (Fin n)) :
    H fresh ≤ H z + n + (d : ℝ) * 𝔼 i, dH (fresh i) (z i ∘ π) := by
  let p := fun x y : Challenge d =>
    (if x = y then (1 / 2 : ℝ) else 0) + ((2 : ℝ) ^ (d + 1))⁻¹
  have hp (x y) : 0 < p x y := by unfold p; split <;> positivity
  have hsum (y) : ∑ x, p x y = 1 := by
    simp only [p, sum_add_distrib, Fintype.sum_ite_eq', sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
    ring
  have hcost (x y) : -Real.logb 2 (p x y) ≤ 1 + d * err x y := by
    by_cases h : x = y
    · simp only [err, h, ↓reduceIte, mul_zero, add_zero]
      have hhalf : (2 : ℝ)⁻¹ ≤ p y y := by
        simp only [p, ↓reduceIte, one_div]
        exact le_add_of_nonneg_right (by positivity)
      have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hhalf
      rw [Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hb
      linarith
    · simp [p, err, h, Real.logb_inv, Real.logb_pow, add_comm]
  let q := fun y x : Fin n → Challenge d => ∏ j, p (x j) (y (π j))
  have hq (y x) : 0 < q y x := prod_pos fun _ _ => hp _ _
  have hs (y) : ∑ x, q y x = 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun j x => p x (y (π j)))]
    simp [hsum]
  have hc := condH_le_score fresh z q (fun _ _ => (hq _ _).le) (fun _ => hs _)
    (fun _ => hq _ _)
  have hb : condH fresh z ≤ (n : ℝ) + d * 𝔼 i, dH (fresh i) (z i ∘ π) := by
    rw [mul_expect, ← Fintype.expect_const (ι := Ω) (n : ℝ), ← expect_add_distrib]
    refine hc.trans (expect_le_expect fun i _ => ?_)
    rw [neg_div]
    change -Real.logb 2 (∏ j, p (fresh i j) (z i (π j))) ≤ _
    rw [Real.logb_prod _ _ (fun _ _ => (hp _ _).ne'), ← sum_neg_distrib]
    refine (sum_le_sum fun j _ => hcost (fresh i j) (z i (π j))).trans_eq ?_
    simp [dH, sum_add_distrib, mul_sum]
  have hl := H_le_of_factors fresh (fun i => (fresh i, z i)) fun _ _ e => congrArg Prod.fst e
  unfold condH at hb
  linarith only [hl, hb]

abbrev Ports (T : SubgroupTestData) (n : ℕ) := IC.Registry.Port (clockTest T) n ⊕ Fin n

def tag (z : Fin n → Z T) (r : Fin n → Reg T) (fresh : Fin n → Z T)
    (neg : Bool) : Ports T n → ℕ
  | .inl p => 1 + (labels z r neg p).val
  | .inr i => 1 + ordinaryCount T + (if neg then (z i).val else (fresh i).val)

private def join (T : SubgroupTestData) (n : ℕ) : Ports T n ≃ Fin n × Fin (G T) where
  toFun
    | .inl p => (p.1, p.2.castSucc)
    | .inr i => (i, Fin.last (g T))
  invFun p := if h : p.2.val < g T then .inl (p.1, ⟨p.2.val, h⟩) else .inr p.1
  left_inv := by
    rintro (⟨i, a⟩ | i)
    · simp only [Fin.val_castSucc, dite_eq_left (show a.val < g T from a.isLt)]
    · simp
  right_inv := by
    rintro ⟨i, a⟩
    dsimp only
    by_cases ha : a.val < g T
    · rw [dite_eq_left ha]
      rfl
    · rw [dite_eq_right ha]
      change (i, Fin.last (g T)) = (i, a)
      refine Prod.ext rfl (Fin.ext ?_)
      have hl : a.val < g T + 1 := a.isLt
      change g T = a.val
      omega

private def flat (T : SubgroupTestData) (n : ℕ) : Ports T n × Fin (P T) ≃ Fin (n * u T) :=
  ((join T n).prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (port T)).trans finProdFinEquiv))

private theorem blockLabel_flat (z : Fin n → Z T) (r : Fin n → Reg T) (fresh : Fin n → Z T)
    (neg : Bool) (p : Ports T n × Fin (P T)) :
    blockLabel T z r fresh neg (flat T n p) = tag z r fresh neg p.1 := by
  rcases p with ⟨⟨i, a⟩ | i, k⟩
  · change blockLabel T z r fresh neg (finProdFinEquiv (i, port T (a.castSucc, k))) = _
    simp only [blockLabel, portLabel, Equiv.symm_apply_apply, Fin.val_castSucc,
      dite_eq_left (show a.val < g T from a.isLt)]
    rfl
  · change blockLabel T z r fresh neg (finProdFinEquiv (i, port T (Fin.last (g T), k))) = _
    simp only [blockLabel, portLabel, Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte]
    rfl

private theorem extend_part {A B : Type} [Fintype A] (M : Equiv.Perm B)
    (f : A → B) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm A, ∀ i j, M (f i) = f j → e i = j := by
  let S := {p : A × A // M (f p.1) = f p.2}
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (fun p : S => p.val.1)
    (fun p => p.val.2)
    (fun p q h => Subtype.ext (Prod.ext h (hf (p.prop.symm.trans
      ((congrArg (fun i => M (f i)) h).trans q.prop)))))
    (fun p q h => Subtype.ext (Prod.ext (hf (M.injective
      (p.prop.trans ((congrArg f h).trans q.prop.symm)))) h))
  exact ⟨e, fun i j h => he ⟨(i, j), h⟩⟩

private theorem split_matching (M : Equiv.Perm (Ports T n)) :
    ∃ (A : Equiv.Perm (IC.Registry.Port (clockTest T) n)) (π : Equiv.Perm (Fin n)),
      ∀ (z : Fin n → Z T) (r : Fin n → Reg T) (fresh : Fin n → Z T),
        IC.Registry.mismatch A z r + dH fresh (z ∘ π) ≤
          mismatch M (tag z r fresh false) (tag z r fresh true) := by
  obtain ⟨A, hA⟩ := extend_part M Sum.inl Sum.inl_injective
  obtain ⟨π, hπ⟩ := extend_part M Sum.inr Sum.inr_injective
  refine ⟨A, π, fun z r fresh => ?_⟩
  change _ ≤ ∑ p, err (tag z r fresh false p) (tag z r fresh true (M p))
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · refine sum_le_sum fun p _ => err_le_of_eq ?_
    intro he
    cases h : M (.inl p) with
    | inl q =>
      rw [hA _ _ h]
      rw [h] at he
      exact Fin.ext (Nat.add_left_cancel he)
    | inr j =>
      have hp : (labels z r false p).val < ordinaryCount T := Fin.isLt _
      rw [h] at he
      simp only [tag, ↓reduceIte] at he
      omega
  · refine sum_le_sum fun i _ => err_le_of_eq ?_
    intro he
    cases h : M (.inr i) with
    | inl q =>
      have hq : (labels z r true q).val < ordinaryCount T := Fin.isLt _
      rw [h] at he
      simp only [tag, Bool.false_eq_true, ↓reduceIte] at he
      omega
    | inr j =>
      rw [Function.comp_apply, hπ _ _ h]
      rw [h] at he
      exact Fin.ext (Nat.add_left_cancel he)

omit [Nonempty Ω] in
private theorem uniform_expect (f : Ω → ℝ) : (∑ i, uniform Ω i * f i) = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  rfl

private theorem ordinary_charge (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) (z : Ω → Fin n → Z T) (r : Ω → Fin n → Reg T)
    (A : Equiv.Perm (IC.Registry.Port (clockTest T) n)) :
    (1 / 2 : ℝ) * n - (n * ((b T : ℝ) + 1) - H z) / 16 ≤
      (𝔼 i, IC.Registry.mismatch A (z i) (r i)) * s T := by
  have hw' : 0 < (clockTest T).totalWeight := (Relay.Clock.totalWeight T).symm ▸ hw
  have h := Relay.Replication.registry_linear (T := clockTest T) (g_pos T) hw' hn
    (fun σ _ => Relay.Clock.no hno σ) (le_refl (b T)) (uniform Ω)
    (fun i => (uniform_pos i).le) (uniform_sum Ω) z r (A.prodCongr (Equiv.refl (Fin 1)))
  have he : IC.Registry.entropy (IC.Registry.law (uniform Ω) z) = H z :=
    (Relay.Budget.H_law z).symm
  have hm (i : Ω) : mismatch (A.prodCongr (Equiv.refl (Fin 1)))
      (labels (z i) (r i) false ∘ Prod.fst) (labels (z i) (r i) true ∘ Prod.fst) =
        IC.Registry.mismatch A (z i) (r i) := by
    rw [mismatch, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rfl
  simp only [he, hm, Nat.cast_one, mul_one, uniform_expect] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr (s_pos T) : (0 : ℝ) < s T)).mp h

private theorem lower_one (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) (fresh z : Ω → Fin n → Z T)
    (r : Ω → Fin n → Reg T) (M : Equiv.Perm (Ports T n)) :
    (6 * n - (n * (b T : ℝ) - H fresh)) / (16 * s T) ≤
      ∑ i, uniform Ω i * mismatch M (tag (z i) (r i) (fresh i) false)
        (tag (z i) (r i) (fresh i) true) := by
  obtain ⟨A, π, hsplit⟩ := split_matching M
  rw [uniform_expect]
  refine le_trans ?_ (expect_le_expect fun i _ => hsplit (z i) (r i) (fresh i))
  have hs : (0 : ℝ) < s T := Nat.cast_pos.mpr (s_pos T)
  have hcost := transport_cost fresh z π
  have hb : (b T : ℝ) = 16 * (s T : ℝ) := by
    change ((16 * s T : ℕ) : ℝ) = _
    push_cast
    rfl
  rw [hb] at hcost
  rw [div_le_iff₀ (by positivity), expect_add_distrib]
  have ho := ordinary_charge hw hn hno z r A
  rw [hb] at ho ⊢
  linarith only [ho, hcost]

def loss (fresh z : Fin n → Z T) (r : Fin n → Reg T) (I : Equiv.Perm (Fin (n * u T))) : ℝ :=
  ∑ j, if blockLabel T z r fresh false (I j) = blockLabel T z r fresh true j then 0 else 1

private theorem lower_copies (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) (fresh z : Ω → Fin n → Z T)
    (r : Ω → Fin n → Reg T) (I : Equiv.Perm (Fin (n * u T))) :
    (6 * n - (n * (b T : ℝ) - H fresh)) / (16 * s T) * P T ≤
      𝔼 i, loss (fresh i) (z i) (r i) I := by
  let e := (flat T n).symm
  let pos i := tag (z i) (r i) (fresh i) false
  let neg i := tag (z i) (r i) (fresh i) true
  have h := Relay.Replication.replicated_lower_bound (uniform Ω) pos neg
    (lower_one hw hn hno fresh z r) (e.permCongr I.symm)
  rw [uniform_expect] at h
  refine h.trans_eq (expect_congr rfl fun i _ => ?_)
  rw [Relay.Replication.mismatch_indexed e (Function.Embedding.refl ℕ) I (pos i) (neg i)]
  have he (j : Fin (n * u T)) (neg : Bool) :
      tag (z i) (r i) (fresh i) neg (e j).1 = blockLabel T (z i) (r i) (fresh i) neg j := by
    rw [← blockLabel_flat]
    exact congrArg (blockLabel T (z i) (r i) (fresh i) neg) ((flat T n).apply_symm_apply j)
  simp only [pos, neg, Function.Embedding.refl_apply, he, loss]

omit [Fintype Ω] [Nonempty Ω] in
private theorem restricted_expect (S : Finset Ω) (f : Ω → ℝ) :
    (𝔼 i : ↥S, f i.val) = 𝔼 i ∈ S, f i := by
  rw [Fintype.expect_eq_sum_div_card, expect_eq_sum_div_card S,
    Fintype.card_coe, ← attach_eq_univ, sum_attach]

omit [Nonempty Ω] in
private theorem restricted_entropy {A B : Type} [Fintype A] (X : Ω → A) (W : Ω → B) (i : Ω) :
    H (fun j : ↥(Relay.Budget.fiber W (W i)) => X j.val) =
      (∑ x, Real.negMulLog (Relay.Budget.law X W (W i) x)) / Real.log 2 := by
  let : Nonempty ↥(Relay.Budget.fiber W (W i)) := ⟨⟨i, Relay.Budget.mem_fiber.mpr rfl⟩⟩
  rw [Relay.Budget.H_law]
  congr 1
  refine sum_congr rfl fun x _ => congrArg Real.negMulLog ?_
  rw [Relay.Budget.law, ← restricted_expect, Fintype.expect_eq_sum_div_card, sum_div]
  exact sum_congr rfl fun j _ => by split <;> simp

private theorem lower_scale {g s : ℕ} (n p : ℕ) (hg : 0 < g) (hs : 0 < s) :
    16 * (1 / ((128 * g * s : ℕ) : ℝ)) * ((n * (g * p) : ℕ) : ℝ) =
      2 * (n : ℝ) / (16 * s) * p := by
  push_cast
  field_simp
  ring

end Transport

open Transport in
/-- The matching can be selected from the entire side information `W` but
not from the remaining private randomness. Claims and registries are arbitrary. -/
theorem registry_lower {T : SubgroupTestData} {n : ℕ} {Ω B : Type} [Fintype Ω] [Nonempty Ω]
    (hw : 0 < T.totalWeight) (hn : 0 < n) (hno : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (W : Ω → B) (fresh z : Ω → Fin n → Z T) (r : Ω → Fin n → Reg T)
    (hf : n * (b T : ℝ) - n ≤ Relay.Budget.condH fresh W)
    (I : B → Equiv.Perm (Fin (n * u T))) :
    16 * (1 / (alphaDen T : ℝ)) * ((n * u T : ℕ) : ℝ) ≤
      𝔼 i, ∑ j, if blockLabel T (z i) (r i) (fresh i) false (I (W i) j) =
        blockLabel T (z i) (r i) (fresh i) true j then (0 : ℝ) else 1 := by
  let f i := loss (fresh i) (z i) (r i) (I (W i))
  have he (i : Ω) :
      (6 * n - (n * (b T : ℝ) -
        (∑ x, Real.negMulLog (Relay.Budget.law fresh W (W i) x)) / Real.log 2)) /
          (16 * s T) * P T ≤ 𝔼 j ∈ Relay.Budget.fiber W (W i), f j := by
    let S := Relay.Budget.fiber W (W i)
    let : Nonempty ↥S := ⟨⟨i, Relay.Budget.mem_fiber.mpr rfl⟩⟩
    rw [← restricted_entropy]
    refine (lower_copies (Ω := ↥S) hw hn hno (fun j => fresh j.val) (fun j => z j.val)
      (fun j => r j.val) (I (W i))).trans_eq ?_
    rw [restricted_expect S (fun j => loss (fresh j) (z j) (r j) (I (W i)))]
    exact expect_congr rfl fun j hj => by simp only [f, Relay.Budget.mem_fiber.mp hj]
  have hl := expect_le_expect (s := univ) fun i _ => he i
  rw [Relay.Budget.expect_condition, ← expect_mul, ← expect_div, expect_sub_distrib,
    expect_sub_distrib, Fintype.expect_const, Fintype.expect_const, ← Relay.Budget.condH_law] at hl
  have hs : (0 : ℝ) < s T := Nat.cast_pos.mpr (s_pos T)
  refine le_trans ?_ hl
  calc
    _ = 2 * (n : ℝ) / (16 * s T) * P T := lower_scale n (P T) (G_pos T) (s_pos T)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [hf, Nat.cast_nonneg (α := ℝ) n]) (by positivity)) (Nat.cast_nonneg _)

#print axioms registry_lower

/-! ## Operational limit and the effective reduction -/

theorem capacity_le_of_finite (W : FeedbackDMBC) (bound : ℝ)
    (h : ∀ {n M1 M2 : ℕ} (C : FeedbackBCCode W n M1 M2), 0 < n →
      (1 - C.avgJointError) * Real.logb 2 ((M1 : ℝ) * M2) ≤ n * bound + 2) :
    FeedbackBCSumCapacity W ≤ bound := by
  refine csSup_le ⟨0, zero_feedbackBCSumAchievable W⟩ ?_
  intro R hR
  obtain ⟨hr, codes⟩ := (show FeedbackBCSumAchievable W R from hR)
  refine le_of_forall_pos_le_add fun ε he => ?_
  let δ := ε / 2 / (R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * (R + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε / 2))
  obtain ⟨n, M1, M2, C, hnN, hn, rate, err⟩ := codes δ hd N
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 2 < (n : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (half_pos he)).mp (hN.trans_le (Nat.cast_le.mpr hnN))
  have hrate := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr C.avgJointError_le_one)
  rw [← mul_div_assoc, le_div_iff₀ hn'] at hrate
  have hlo : R - ε / 2 ≤ (1 - C.avgJointError) * (R - δ) := by
    linarith only [hδ, mul_le_mul_of_nonneg_right err hr, mul_nonneg C.avgJointError_nonneg hd.le]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hs, (mul_le_mul_of_nonneg_right hlo hn'.le).trans (hrate.trans (h C hn))]

def NoBound : Prop :=
  ∀ T : SubgroupTestData, 0 < T.totalWeight → (∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ) →
    FeedbackBCSumCapacity (channelOfFA T) ≤ (benchB T : ℝ) - 1 / epsDen T

open Nat.Partrec (Code)

/-- One computable table and integer benchmark work simultaneously for every
error criterion between zero error and vanishing average error. -/
def GapReduction (P : FeedbackDMBC → Prop) (k : ℕ) : Prop :=
  ∃ f : Code → FeedbackDMBC × ℕ, Computable f ∧ ∀ c,
    P (f c).1 ∧
    ((c.eval 0).Dom → FeedbackBCZeroErrorSumCapacity (f c).1 = (f c).2 ∧
      FeedbackBCSumCapacity (f c).1 = (f c).2) ∧
    (¬ (c.eval 0).Dom → FeedbackBCSumCapacity (f c).1 ≤ ((f c).2 : ℝ) - k)

/-- The estimator can be partial outside the promise. Only its composition
with the gap compiler is total; that is enough to decide halting. -/
theorem not_partrec_of_gap {P : FeedbackDMBC → Prop}
    (gap : ∀ k : ℕ, 0 < k → GapReduction P k)
    (cap : FeedbackDMBC → ℝ)
    (lower : ∀ W, FeedbackBCZeroErrorSumCapacity W ≤ cap W)
    (upper : ∀ W, cap W ≤ FeedbackBCSumCapacity W) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC →. ℕ, Partrec f ∧
      ∀ W, P W → ∃ q : Relay.RatRep, Encodable.encode q ∈ f W ∧ |q.toReal - cap W| ≤ ε := by
  rintro ε _ ⟨f, hf, happ⟩
  let a := Nat.ceil ε
  have ha : ε ≤ (a : ℝ) := Nat.le_ceil _
  obtain ⟨g, hg, hs⟩ := gap (2 * a + 1) (Nat.succ_pos _)
  choose q hq herr using fun c => happ (g c).1 (hs c).1
  have hc : Computable q :=
    Computable.encode_iff.mp ((hf.comp (Computable.fst.comp hg)).of_eq_tot hq)
  let r := fun c => K2.RatRep.equivTriple.symm (Relay.RatRep.equivTriple (q c))
  have hr : Computable r := K2.RatRep.primrec_mk.to_comp.comp
    ((Primrec.of_equiv (e := Relay.RatRep.equivTriple)).to_comp.comp hc)
  let dec := fun c => ((r c).add (K2.RatRep.ofNat a)).geNatSubHalf (g c).2
  have hd : Computable dec := K2.RatRep.primrec₂_geNatSubHalf.to_comp.comp
    (K2.RatRep.primrec₂_add.to_comp.comp hr (.const _)) (Computable.snd.comp hg)
  have he (c : Code) : dec c = true ↔ (c.eval 0).Dom := by
    obtain ⟨_, hy, hn⟩ := hs c
    have hq' : |(r c).toReal - cap (g c).1| ≤ ε := herr c
    obtain ⟨hl, hu⟩ := abs_le.mp hq'
    simp only [dec, K2.RatRep.geNatSubHalf_eq_true_iff, K2.RatRep.toReal_add,
      K2.RatRep.toReal_ofNat]
    constructor
    · intro hge
      by_contra hnh
      have bound := (upper _).trans (hn hnh)
      push_cast at bound
      linarith only [bound, hu, hge, ha]
    · intro hh
      linarith only [(hy hh).1.symm.trans_le (lower _), hl, ha]
  exact ComputablePred.halting_problem 0 ((Computable.computablePred (p := fun c => dec c = true)
    (hd.of_eq fun c => by cases dec c <;> rfl)).of_eq he)

/-- A machine need only halt on flat dyadic joint tables, not even on
every valid rational table. -/
def NoFlatDyadicProgram (cap : FeedbackDMBC → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ c : Code, ∀ W : FeedbackDMBC, W.FlatDyadic → ∃ q : Relay.RatRep,
    Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧ |q.toReal - cap W| ≤ ε

section Amplification

variable (par : FeedbackDMBC → ℕ → FeedbackDMBC) (hp : Computable₂ par)
    (ha : ∀ W {t : ℕ}, 0 < t →
      FeedbackBCSumCapacity (par W t) = (t : ℝ) * FeedbackBCSumCapacity W)
    (hz : ∀ W {t : ℕ}, 0 < t →
      FeedbackBCZeroErrorSumCapacity (par W t) = (t : ℝ) * FeedbackBCZeroErrorSumCapacity W)

include hp ha hz

/-- The channel and benchmark depend on the printed test, never on a
witness or its cardinality. Multiplying by `k * epsDen` clears the gap. -/
theorem gapReduction_of_no {P : FeedbackDMBC → Prop}
    (hdy : ∀ (W : FeedbackDMBC) {t : ℕ}, W.FlatDyadic → 0 < t → P (par W t))
    (hno : NoBound) (k : ℕ) (hk : 0 < k) : GapReduction P k := by
  obtain ⟨compile, hc, hred⟩ := K2.FA.halting_reduction
  let t := fun c => k * epsDen (compile c)
  have ht : Computable t :=
    Primrec.nat_mul.to_comp.comp (Computable.const k) (computable_epsDen.comp hc)
  refine ⟨fun c => (par (channelOfFA (compile c)) (t c), t c * benchB (compile c)),
    (hp.comp (computable_channelOfFA.comp hc) ht).pair
      (Primrec.nat_mul.to_comp.comp ht (computable_benchB.comp hc)), fun c => ?_⟩
  obtain ⟨_, hw, hy, hn⟩ := hred c
  have ht' : 0 < t c := Nat.mul_pos hk (epsDen_pos _)
  refine ⟨hdy _ (channel_flatDyadic _) ht', fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨h₀, hav⟩ := yes_capacities (hy hh)
    simp only [hz _ ht', ha _ ht', h₀, hav, Nat.cast_mul, and_self]
  · have he : (t c : ℝ) * (1 / epsDen (compile c) : ℝ) = k := by
      have hd : (0 : ℝ) < epsDen (compile c) := Nat.cast_pos.mpr (epsDen_pos _)
      unfold t
      rw [Nat.cast_mul]
      field_simp
    rw [ha _ ht', Nat.cast_mul (t c) (benchB (compile c)), ← he, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hno _ hw (hn hh)) (Nat.cast_nonneg _)

theorem noFlatDyadicProgram_of_no
    (hdy : ∀ (W : FeedbackDMBC) {t : ℕ}, W.FlatDyadic → 0 < t → (par W t).FlatDyadic)
    (hno : NoBound) (cap : FeedbackDMBC → ℝ)
    (lower : ∀ W, FeedbackBCZeroErrorSumCapacity W ≤ cap W)
    (upper : ∀ W, cap W ≤ FeedbackBCSumCapacity W) : NoFlatDyadicProgram cap := by
  rintro ε hε ⟨c, hc⟩
  have hgap := gapReduction_of_no par hp ha hz (P := FeedbackDMBC.FlatDyadic) hdy hno
  exact not_partrec_of_gap hgap cap lower upper ε hε ⟨_, Code.eval_part.comp
    (Computable.const c) (Computable.encode.comp FeedbackDMBC.primrec_toRaw.to_comp), hc⟩

theorem uncomputable_of_no (hno : NoBound) :
    FeedbackBCSumCapacityUncomputable ∧ FeedbackBCZeroErrorSumCapacityUncomputable := by
  have gap := gapReduction_of_no par hp ha hz (P := fun _ => True) (fun _ {_} _ _ => trivial) hno
  have hard (cap : FeedbackDMBC → ℝ)
      (lower : ∀ W, FeedbackBCZeroErrorSumCapacity W ≤ cap W)
      (upper : ∀ W, cap W ≤ FeedbackBCSumCapacity W) :
      ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC → Relay.RatRep, Computable f ∧
        ∀ W, |(f W).toReal - cap W| ≤ ε := by
    rintro ε hε ⟨f, hf, herr⟩
    exact not_partrec_of_gap gap cap lower upper ε hε
      ⟨_, (Computable.encode.comp hf).partrec, fun W _ => ⟨f W, by simp, herr W⟩⟩
  exact ⟨hard _ feedbackBCZeroErrorSumCapacity_le_sumCapacity (fun _ => le_rfl),
    hard _ (fun _ => le_rfl) feedbackBCZeroErrorSumCapacity_le_sumCapacity⟩

end Amplification

/-- The machine only has to halt on valid tables. Its output encodes the
sign, numerator and denominator minus one of a rational estimate. -/
def NoProgram (cap : FeedbackDMBC → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ c : Nat.Partrec.Code, ∀ W : FeedbackDMBC, ∃ q : Relay.RatRep,
    Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧ |q.toReal - cap W| ≤ ε

theorem NoFlatDyadicProgram.noProgram {cap : FeedbackDMBC → ℝ} (h : NoFlatDyadicProgram cap) :
    NoProgram cap := by
  rintro ε hε ⟨c, hc⟩
  exact h ε hε ⟨c, fun W _ => hc W⟩

theorem noProgram_iff (cap : FeedbackDMBC → ℝ) :
    NoProgram cap ↔ ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC → Relay.RatRep, Computable f ∧
      ∀ W, |(f W).toReal - cap W| ≤ ε := by
  constructor
  · rintro h ε he ⟨f, hf, herr⟩
    obtain ⟨c, hc⟩ := (FeedbackDMBC.computable_iff_program f).mp hf
    exact h ε he ⟨c, fun W => ⟨f W, hc W, herr W⟩⟩
  · rintro h ε he ⟨c, hc⟩
    choose f hf herr using hc
    exact h ε he ⟨f, (FeedbackDMBC.computable_iff_program f).mpr ⟨c, hf⟩, herr⟩

/-- The impossibility is unchanged if the machine prints Mathlib's
canonical encoding of a rational rather than a signed fraction. -/
theorem noProgram_iff_rat (cap : FeedbackDMBC → ℝ) :
    NoProgram cap ↔ ∀ ε : ℝ, 0 < ε → ¬ ∃ c : Code, ∀ W : FeedbackDMBC, ∃ q : ℚ,
      Encodable.encode q ∈ c.eval (Encodable.encode W.toRaw) ∧ |(q : ℝ) - cap W| ≤ ε := by
  rw [noProgram_iff]
  constructor
  · rintro h ε he ⟨c, hc⟩
    choose f hf herr using hc
    have hcomp : Computable fun W => Encodable.encode (f W) :=
      (FeedbackDMBC.computable_iff_program _).mpr ⟨c, hf⟩
    refine h ε he ⟨_, (Relay.RatRep.computable_ofRat_iff f).mpr hcomp, fun W => ?_⟩
    simpa only [Relay.RatRep.toReal, Relay.RatRep.toRat_ofRat] using herr W
  · rintro h ε he ⟨f, hf, herr⟩
    obtain ⟨c, hc⟩ := (FeedbackDMBC.computable_iff_program _).mp
      (Relay.RatRep.primrec_encode_toRat.to_comp.comp hf)
    exact h ε he ⟨c, fun W => ⟨(f W).toRat, hc W, herr W⟩⟩

#print axioms capacity_le_of_finite
#print axioms gapReduction_of_no
#print axioms not_partrec_of_gap
#print axioms noFlatDyadicProgram_of_no
#print axioms uncomputable_of_no
#print axioms noProgram_iff
#print axioms noProgram_iff_rat

end ExtraChannels.FeedbackBC
