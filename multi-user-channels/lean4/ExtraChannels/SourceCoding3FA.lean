module

public import ExtraChannels.SourceCoding3Model
public import ExtraChannels.SourceCoding3Group
public import ExtraChannels.SourceCoding3Rounding

/-! # From finite actions to a one-bit operational source-coding gap -/

@[expose] public section
noncomputable section
namespace ExtraChannels.SC3

open Relay.Budget Finset
open scoped BigOperators Classical
open SubgroupTestValue (SubgroupTestData FiniteAction)

set_option synthInstance.maxSize 4096

namespace Gadget
variable (G : Gadget) (n : ℕ)

theorem binary : G.source.Binary := by
  intro u o
  rw [G.loss_eq u o]
  split <;> simp

theorem perfect (π : Equiv.Perm (Fin (G.ports n))) (a : G.TZ n → G.TR n)
    (hm : G.Matches n π a) : G.source.PerfectAt n G.bench :=
  ⟨_,_,_,inferInstance,inferInstance,inferInstance,G.exactCode n π a,
    (G.budget_eq n).le,G.exactCode_zero n π a hm⟩

theorem sum_bound {i k l : ℝ} (hs : i + k + l ≤ n * ((G.bench : ℝ) + 1)) :
    i + k + l ≤ 2 * (Size (G.ports n) G.m G.w G.J : ℝ) +
      Len (G.ports n) G.m G.w G.J + 4 * G.ports n := by
  have hq := G.query_small n
  have hn : (n : ℝ) ≤ G.ports n := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ G.u_pos)
  rw [mul_add, ← G.budget_eq, width_prod, G.width_TX, G.width_TD] at hs
  rw [G.size_eq, show Len (G.ports n) G.m G.w G.J = G.ports n * G.h from rfl,
    Nat.cast_mul (G.ports n) G.F, Nat.cast_mul (G.ports n) G.h]
  linarith only [hs, hq, hn]

theorem independent_challenge :
    IC.Registry.entropy (IC.Registry.law (IC.Registry.uniform (G.TQ n)) Prod.snd) =
      (n : ℝ) * G.z := by
  rw [← G.width_TZ n]
  have he : H (fun q : G.TQ n => q.2) = width (G.TZ n) := by
    rw [← H_equiv (Equiv.prodComm (G.TZ n) (Word (G.ports n)))]
    exact (H_fst (@id (G.TZ n))).trans H_id
  rw [H_law] at he
  exact he

theorem selectors (Λ : G.TQ n → G.TB n) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hp : (G.z + (G.r : ℝ)) ≤ ζ^2 * G.u) :
    ∃ K : G.TQ n → Word (G.ports n) → ℝ, ProductKernel Λ K ∧
      (𝔼 q, ∑ v, K q v * Round.dist q.1 v) ≤ ζ * G.ports n := by
  have hh : H (fun q : G.TQ n => q.1) = 2 * (G.ports n : ℝ) :=
    (H_fst (@id (Word (G.ports n)))).trans (H_id.trans (width_word _))
  have hl := (Hwidth Λ).trans (G.width_TB n)
  have hsize : 0 + n * (G.z + (G.r : ℝ)) ≤ ζ^2 * G.ports n := by
    rw [zero_add, ports, Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
  exact conditional_coupling (N := G.ports n) (fun q : G.TQ n => q.1) Λ (δ := 0)
    (by rw [sub_zero,hh]) hl hζ hsize

structure Tuning (α ρ τ ζ : ℝ) : Prop where
  hj : 0 < G.J
  hm : 0 < G.m
  hbudget : (54 : ℝ) ≤ α * G.J
  hρ : ρ ≤ τ
  ht : 2 ^ 32 * Real.sqrt ρ ≤ τ
  hmass : (G.w : ℝ) + α ≤ G.m * ρ
  hsmall : 8 * G.w * τ ≤ α
  hz : 2 * ((G.m : ℝ) + 2 * G.w) * ζ ≤ α
  hζ : 0 ≤ ζ
  hp : (G.z + (G.r : ℝ)) ≤ ζ^2 * G.u

theorem extract {α ρ τ ζ : ℝ} (ht : G.Tuning α ρ τ ζ)
    (hl : ∀ l i j, 0 < G.lab n false l i ∧ 0 < G.lab n true l j ∧
      G.lab n false l i + G.lab n true l j < G.w)
    (hn : 0 < n) {I K L : Type} [Fintype I] [Fintype K] [Fintype L]
    (C : G.source.Code n I K L)
    (hd : C.distortion ≤ G.δ)
    (hs : width I + width K + width L ≤ n * ((G.bench : ℝ) + 1)) :
    ∃ (r : G.TQ n → G.TR n) (π : Equiv.Perm (Fin (G.ports n))),
      (𝔼 q, ∑ j, if G.lab n false (q.2,r q) (π j) = G.lab n true (q.2,r q) j
        then (0 : ℝ) else 1) ≤ 3 * α * G.ports n := by
  let F := G.expmt n C
  have hn' : (n : ℝ) ≤ G.ports n := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ G.u_pos)
  obtain ⟨t,b,hb,hp⟩ := F.comparison (G.correct n C) (G.sum_bound n hs)
    (G.query_small n) (G.ctrl_small n)
    ((G.H_correction n C hn hd).trans (mul_le_mul_of_nonneg_left hn' two_pos.le))
  let Λ (q : G.TQ n) := F.labels (t,q)
  obtain ⟨k,hk,hk'⟩ := G.selectors n Λ ht.hζ ht.hp
  have hb' : (𝔼 q, b q) / G.J ≤ α * G.ports n / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr ht.hj)]
    linarith only [hb,mul_le_mul_of_nonneg_right ht.hbudget (Nat.cast_nonneg (G.ports n))]
  obtain ⟨π,hπ⟩ := Round.rounded (Nat.mul_pos hn G.u_pos) ht.hm ht.hj
    (fun q => F.sel (t,q)) b Λ (G.lab n false) (G.lab n true) hl hp hb'
    ht.hρ ht.ht ht.hmass ht.hsmall ht.hz k hk hk'
  exact ⟨fun q => (Λ q).2,π,hπ⟩

end Gadget

namespace FA
open IC.Registry (challengeWidth cardR cardLabel label s)

variable (T : SubgroupTestData)

abbrev test := Relay.Clock.test T
def gen := (test T).nGen
def z := challengeWidth (test T)
def reg := cardR (test T) (z T)
def w := 4 * cardLabel (test T) (z T)
def aden := 64 * gen T * s (test T)
def tden := 8 * w T * aden T
def rden := 2 ^ 64 * (tden T)^2
def m := (w T + 1) * rden T
def J := 64 * aden T
def zden := 2 * (m T + 2 * w T) * aden T
def copies := (z T + reg T) * (zden T)^2
def u := gen T * copies T

theorem gen_pos : 0 < gen T := Nat.succ_pos _
theorem reg_pos : 0 < reg T := IC.Registry.cardR_pos ..
theorem w_pos : 0 < w T := Nat.mul_pos (by decide)
  (lt_of_lt_of_le (by decide : 0 < 2) (IC.Registry.cardLabel_ge_two ..))
theorem aden_pos : 0 < aden T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (gen_pos T)) (IC.Registry.s_pos _)
theorem tden_pos : 0 < tden T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (w_pos T)) (aden_pos T)
theorem rden_pos : 0 < rden T := Nat.mul_pos (by decide) (pow_pos (tden_pos T) _)
theorem m_pos : 0 < m T := Nat.mul_pos (Nat.succ_pos _) (rden_pos T)
theorem zden_pos : 0 < zden T := Nat.mul_pos
  (Nat.mul_pos (by decide) (Nat.add_pos_left (m_pos T) _)) (aden_pos T)
theorem copies_pos : 0 < copies T :=
  Nat.mul_pos (Nat.add_pos_right _ (reg_pos T)) (pow_pos (zden_pos T) _)

def gadget : Gadget where
  u := u T
  z := z T
  r := reg T
  m := m T
  w := w T
  J := J T
  u_pos := Nat.mul_pos (gen_pos T) (copies_pos T)
  r_pos := reg_pos T
  small := (Nat.le_mul_of_pos_right _ (pow_pos (zden_pos T) 2)).trans
    (Nat.le_mul_of_pos_left _ (gen_pos T))
  label v r b k := (label v r (finProdFinEquiv.symm k).1 b).val + 1

def port (n : ℕ) : Fin ((gadget T).ports n) ≃ IC.Registry.Port (test T) n × Fin (copies T) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)).trans
    (Equiv.prodAssoc _ _ _).symm

theorem label_def (n : ℕ) (l : (gadget T).TB n) (b : Bool) (i : Fin ((gadget T).ports n)) :
    (gadget T).lab n b l i =
    (IC.Registry.labels l.1 l.2 b (port T n i).1).val + 1 := rfl

theorem lab_bounds (n : ℕ) (l : (gadget T).TB n) (i j : Fin ((gadget T).ports n)) :
    0 < (gadget T).lab n false l i ∧ 0 < (gadget T).lab n true l j ∧
      (gadget T).lab n false l i + (gadget T).lab n true l j < (gadget T).w := by
  rw [label_def, label_def]
  refine ⟨Nat.succ_pos _,Nat.succ_pos _,?_⟩
  have h (b k) : (IC.Registry.labels l.1 l.2 b k).val < cardLabel (test T) (z T) := Fin.isLt _
  change _ < 4 * cardLabel (test T) (z T)
  have h₁ := h false (port T n i).1
  have h₂ := h true (port T n j).1
  omega

def α := (aden T : ℝ)⁻¹
def τ := (tden T : ℝ)⁻¹
def ρ := (rden T : ℝ)⁻¹
def ζ := (zden T : ℝ)⁻¹

theorem alpha_eq : IC.Registry.alpha (test T) (1/2) = α T := by
  have hg : (0 : ℝ) < gen T := Nat.cast_pos.mpr (gen_pos T)
  have hs : (0 : ℝ) < s (test T) := Nat.cast_pos.mpr (IC.Registry.s_pos _)
  unfold IC.Registry.alpha α aden
  change 1 / 2 / (32 * (gen T : ℝ) * s (test T)) = _
  push_cast
  field_simp
  ring

private theorem cancel_scale {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x * (x * y)⁻¹ = y⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

private theorem sqrt_scale {x : ℝ} (hx : 0 < x) :
    2 ^ 32 * Real.sqrt ((2 ^ 64 * x ^ 2)⁻¹) ≤ x⁻¹ := by
  have hpow : (2 : ℝ) ^ 64 = ((2 : ℝ) ^ 32) ^ 2 := pow_mul _ 32 2
  rw [hpow, ← mul_pow, Real.sqrt_inv, Real.sqrt_sq (by positivity), cancel_scale (by positivity)]

theorem tuned : (gadget T).Tuning (α T) (ρ T) (τ T) (ζ T) := by
  have ha : (0 : ℝ) < aden T := Nat.cast_pos.mpr (aden_pos T)
  have ht : (0 : ℝ) < tden T := Nat.cast_pos.mpr (tden_pos T)
  have hr : (0 : ℝ) < rden T := Nat.cast_pos.mpr (rden_pos T)
  have hz : (0 : ℝ) < zden T := Nat.cast_pos.mpr (zden_pos T)
  have hw : (0 : ℝ) < w T := Nat.cast_pos.mpr (w_pos T)
  have hm : (0 : ℝ) < m T := Nat.cast_pos.mpr (m_pos T)
  refine ⟨Nat.mul_pos (by decide : 0 < 64) (aden_pos T),m_pos T,?_,?_,?_,?_,?_,?_,inv_nonneg.mpr hz.le,?_⟩
  · change 54 ≤ (aden T : ℝ)⁻¹ * (J T : ℝ)
    rw [J]; push_cast; field_simp; norm_num
  · refine inv_anti₀ ht (Nat.cast_le.mpr ?_)
    exact (le_self_pow₀ (tden_pos T) (by decide : 2 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 64))
  · rw [ρ,τ,rden, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact sqrt_scale ht
  · change (w T : ℝ) + (aden T : ℝ)⁻¹ ≤ (m T : ℝ) * (rden T : ℝ)⁻¹
    rw [m]; push_cast
    rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    exact add_le_add le_rfl (inv_le_one_of_one_le₀ (by exact_mod_cast aden_pos T))
  · change 8 * (w T : ℝ) * (tden T : ℝ)⁻¹ ≤ (aden T : ℝ)⁻¹
    rw [tden]; push_cast
    exact (cancel_scale (mul_pos (by norm_num : (0 : ℝ) < 8) hw) (aden T)).le
  · change 2 * ((m T : ℝ) + 2 * w T) * (zden T : ℝ)⁻¹ ≤ (aden T : ℝ)⁻¹
    rw [zden]; push_cast
    exact (cancel_scale (mul_pos two_pos (add_pos hm (mul_pos two_pos hw))) (aden T)).le
  · change (z T : ℝ) + reg T ≤ (zden T : ℝ)⁻¹ ^ 2 * u T
    have ht' : (copies T : ℝ) ≤ u T := by
      exact_mod_cast Nat.le_mul_of_pos_left (copies T) (gen_pos T)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
    rw [copies]; push_cast
    rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_pos hz 2).ne', mul_one]

theorem no_strict (hw : 0 < T.totalWeight) (hgap : ∀ σ, (1/2 : ℝ) ≤ 1 - T.value σ) :
    (gadget T).source.StrictConverse (gadget T).δ ((gadget T).bench + (1 : ℝ)) := by
  let G := gadget T
  intro n I K L _ _ _ C hn hd
  by_contra! hs
  obtain ⟨r,π,hπ⟩ := G.extract n (tuned T) (lab_bounds T n) hn C hd hs
  have hz := G.independent_challenge n
  have lower := Relay.Clock.no_ports hw hn hgap (fun q : G.TQ n => q.2) r
    (hz.ge.trans' (sub_le_self _ (by positivity))) (port T n) π
  rw [alpha_eq] at lower
  have h := lower.trans hπ
  have hp : 0 < α T * G.ports n :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (aden_pos T))) (Nat.cast_pos.mpr (Nat.mul_pos hn G.u_pos))
  linarith only [h,hp]

theorem no (hw : 0 < T.totalWeight) (hgap : ∀ σ, (1/2 : ℝ) ≤ 1 - T.value σ) :
    (gadget T).source.Converse ((gadget T).bench + (1 : ℝ)) :=
  (no_strict T hw hgap).weaken ((gadget T).δ_pos (tuned T).hj (tuned T).hm)

theorem yes {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ) (q : ℕ) (hq : 0 < q) :
    (gadget T).source.PerfectAt (q * σ.N) (gadget T).bench := by
  obtain ⟨M,_,_,_,hm⟩ := Relay.Clock.yes_ports hy hq (copies T)
  choose a ha using hm (z T)
  let f := port T (q * σ.N)
  refine (gadget T).perfect _ (f.trans (M.trans f.symm)) a ?_
  intro z' i
  simp only [label_def, Equiv.trans_apply, f, Equiv.apply_symm_apply]
  exact congrArg (fun v : IC.Registry.Label (test T) (z T) => v.val + 1) (ha z' (f i))

theorem amplified_perfect {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ)
    {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ n, N ≤ n ∧ 0 < n ∧
      ((gadget T).source.group k).PerfectAt n (k * ((gadget T).bench : ℝ)) := by
  refine ⟨(N+1)*σ.N,(Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ σ.N_pos),
    Nat.mul_pos N.succ_pos σ.N_pos, DistSource3.parallel_perfect _ ?_⟩
  rw [mul_right_comm]
  exact yes T hy _ (Nat.mul_pos N.succ_pos hk)

theorem amplified_yes {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ) {k : ℕ} (hk : 0 < k) :
    let G := gadget T
    (G.source.group k).minSumRate 0 ≤ k * (G.bench : ℝ) ∧
      (G.source.group k).zeroSumRate ≤ k * (G.bench : ℝ) :=
  DistSource3.upper _ (by positivity) (amplified_perfect T hy hk)

theorem amplified_no (hw : 0 < T.totalWeight) (hgap : ∀ σ, (1/2 : ℝ) ≤ 1 - T.value σ)
    {k : ℕ} (hk : 0 < k) :
    let G := gadget T
    k * ((G.bench : ℝ) + 1) ≤ (G.source.group k).minSumRate 0 ∧
      k * ((G.bench : ℝ) + 1) ≤ (G.source.group k).zeroSumRate := by
  let G := gadget T
  exact DistSource3.lower _ (G.source.group_feasible k G.feasible)
    (G.source.parallel_converse hk G.binary (no T hw hgap))

#print axioms yes
#print axioms no_strict
#print axioms no
#print axioms amplified_perfect
#print axioms amplified_yes
#print axioms amplified_no

end FA
end ExtraChannels.SC3
end
