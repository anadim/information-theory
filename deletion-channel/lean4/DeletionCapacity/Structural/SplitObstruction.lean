import DeletionCapacity.Structural.Part1Theorem
import DeletionCapacity.Structural.RenewalBackground

/-!
# A positive information cost at a disclosed raw seam

For each fixed finite raw cylinder, a bounded, finite-prefix test on the
unmarked trace reproduces its indicator in expectation to arbitrary uniform
accuracy. This is an approximation, not a bounded inverse on all functions.
It lets us transfer a single witness against raw independence to both sides
of an arbitrarily long cut. Part 1 rules out the exceptional iid case.
-/

namespace DeletionCapacity.Structural.SplitObstruction

open BDCFormal Information Finset Real Trace
open Filter hiding join

noncomputable section
set_option autoImplicit false

variable {q : DeletionRate} {μ : StationaryLaw} {k m n : ℕ}
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def Local (k : ℕ) (f : Word → ℝ) : Prop :=
  ∀ x y : Word, k ≤ x.length → f (x ++ y) = f x

theorem Local.take {f : Word → ℝ} (hf : Local k f) (x : Word) : f (x.take k) = f x := by
  by_cases hx : k ≤ x.length
  · simpa using (hf (x.take k) (x.drop k) (by simp [hx])).symm
  · rw [List.take_of_length_le (not_le.mp hx).le]

theorem Local.bound {f : Word → ℝ} (hf : Local k f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  let B := ∑ x ∈ gaps (k+1), |f x|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+1,by linarith,fun x => ?_⟩
  rw [← hf.take x]
  have hm : x.take k ∈ gaps (k+1) := by simp
  exact (single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) hm).trans
    (le_add_of_nonneg_right zero_le_one)

def Recover (q : DeletionRate) : Prop :=
  ∀ (k : ℕ) (f : Word → ℝ), Local k f → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (g : Word → ℝ), Local m g ∧ ∀ x, |E q x g - f x| ≤ ε

private def inverse (q : DeletionRate) (v : ℝ) (h : Bool → Word → ℝ) : Word → ℝ
  | [] => v
  | a::x => (1/q.s) * h a x - q.r * inverse q v h x

private theorem inverse_step (q : DeletionRate) (v : ℝ) (h : Bool → Word → ℝ)
    (a : Bool) (x : Word) :
    E q (a::x) (inverse q v h) = E q x (h a) := by
  rw [E_cons]
  simp only [inverse, E_sub, E_mul]
  have hr : q.s * q.r = q.d := (mul_comm ..).trans q.r_mul_s
  have hs : q.s * (1/q.s) = 1 := mul_div_cancel₀ _ q.s_pos.ne'
  rw [mul_sub, ← mul_assoc, hs, ← mul_assoc, hr]
  ring

private theorem inverse_local (q : DeletionRate) (hr : q.r < 1) (v : ℝ)
    (h : Bool → Word → ℝ) (hl : ∀ a, Local m (h a)) {ε : ℝ} (he : 0 < ε) :
    ∃ (l : ℕ) (g : Word → ℝ), Local l g ∧ ∀ x, |g x - inverse q v h x| ≤ ε := by
  choose M hp hM using fun a => (hl a).bound
  let D := max (M false) (M true)
  have hd : 0 < D := (hp false).trans_le (le_max_left ..)
  have hs := q.s_pos
  have hh := sub_pos.mpr hr
  let B := max |v| ((1/q.s * D)/(1-q.r))
  have hb : 0 < B := (show 0 < (1/q.s * D)/(1-q.r) by positivity).trans_le (le_max_right ..)
  have hu (x : Word) : |inverse q v h x| ≤ B := by
    induction x with
    | nil => exact le_max_left ..
    | cons a x ih =>
      rw [inverse]
      refine (abs_sub ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/q.s), abs_of_pos q.r_pos]
      have ha : M a ≤ D := by cases a; exact le_max_left ..; exact le_max_right ..
      have ht := (div_le_iff₀ hh).mp (show (1/q.s * D)/(1-q.r) ≤ B from le_max_right ..)
      linarith only [ht, mul_le_mul_of_nonneg_left ((hM a x).trans ha) (by positivity : 0 ≤ 1/q.s),
        mul_le_mul_of_nonneg_left ih q.r_pos.le]
  have hw (i : ℕ) (x y : Word) (hx : m+i ≤ x.length) :
      |inverse q v h (x++y) - inverse q v h x| ≤ q.r^i * (2*B) := by
    induction i generalizing x with
    | zero =>
      rw [pow_zero, one_mul]
      exact (abs_sub ..).trans (by linarith only [hu (x++y), hu x])
    | succ i ih =>
      cases x with
      | nil => simp at hx
      | cons a x =>
        simp only [List.length_cons] at hx
        rw [List.cons_append, inverse, inverse, hl a x y (by omega), sub_sub_sub_cancel_left,
          ← mul_sub, abs_mul, abs_of_pos q.r_pos, abs_sub_comm, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih x (by omega)) q.r_pos.le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one q.r_pos.le hr).mul_const (2*B)
  rw [zero_mul] at ht
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨m+i,fun x => inverse q v h (x.take (m+i)),fun x y hx => ?_,fun x => ?_⟩
  · exact congrArg (inverse q v h) (List.take_append_of_le_length hx)
  · by_cases hx : m+i ≤ x.length
    · rw [abs_sub_comm]
      simpa using (hw i (x.take (m+i)) (x.drop (m+i)) (by simp [hx])).trans hi.le
    · simp [List.take_of_length_le (not_le.mp hx).le, he.le]

private theorem E_close (q : DeletionRate) {f g : Word → ℝ} {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ ε) (x : Word) : |E q x f - E q x g| ≤ ε := by
  rw [← E_sub]
  exact (E_abs ..).trans ((E_mono q x h).trans_eq (E_const ..))

private theorem small_recover (q : DeletionRate) (hr : q.r < 1) : Recover q := by
  intro k
  induction k with
  | zero =>
    intro f hf ε he
    refine ⟨0,fun _ => f [],fun _ _ _ => rfl,fun x => ?_⟩
    have h : f x = f [] := hf [] x le_rfl
    simp [E_const, h, he.le]
  | succ k ih =>
    intro f hf ε he
    have hl (a : Bool) : Local k (fun x => f (a::x)) :=
      fun x y hx => hf (a::x) y (Nat.succ_le_succ hx)
    choose m h hm hh using fun a => ih _ (hl a) (ε/2) (half_pos he)
    have hc (a : Bool) : Local (max (m false) (m true)) (h a) := by
      intro x y hx
      exact hm a x y (le_trans (by cases a; exact le_max_left ..; exact le_max_right ..) hx)
    obtain ⟨l,g,hg,hu⟩ := inverse_local q hr (f []) h hc (half_pos he)
    refine ⟨l,g,hg,fun x => ?_⟩
    refine (abs_sub_le _ (E q x (inverse q (f []) h)) _).trans ?_
    refine (add_le_add (E_close q hu x) ?_).trans_eq (add_halves ε)
    cases x with
    | nil => simpa [inverse] using (half_pos he).le
    | cons a x => rw [inverse_step]; exact hh a x

theorem E_twice {p r : DeletionRate} (hs : p.s*r.s = q.s) (x : Word) (g : Word → ℝ) :
    E p x (fun y => E r y g) = E q x g := by
  induction x generalizing g with
  | nil => simp
  | cons a x ih =>
    rw [E_cons, E_cons]
    simp only [E_cons, E_add, E_mul, ih]
    have hd : p.d + p.s*r.d = q.d := by unfold DeletionRate.s at *; linarith
    rw [mul_add, ← mul_assoc p.s r.s, hs, ← add_assoc, ← mul_assoc p.s r.d, ← add_mul, hd]

private theorem compose {p r : DeletionRate} (hp : Recover p) (hr : Recover r)
    (hs : p.s*r.s = q.s) : Recover q := by
  intro k f hf ε he
  obtain ⟨m,g,hg,hu⟩ := hp k f hf _ (half_pos he)
  obtain ⟨l,b,hb,hv⟩ := hr m g hg _ (half_pos he)
  refine ⟨l,b,hb,fun x => ?_⟩
  rw [← E_twice hs]
  exact (abs_sub_le _ (E p x g) _).trans ((add_le_add (E_close p hv x) (hu x)).trans_eq
    (add_halves ε))

/-- Uniform even over nonstationary deterministic words, including shortages.
The depth and the test bound depend on the cylinder, channel and tolerance. -/
theorem recover (q : DeletionRate) : Recover q := by
  suffices ∀ n : ℕ, ∀ p : DeletionRate, p.d < n * (p.s/2) → Recover p by
    obtain ⟨n, hn⟩ := exists_nat_gt (q.d / (q.s/2))
    exact this n q ((div_lt_iff₀ (half_pos q.s_pos)).mp hn)
  intro n
  induction n with
  | zero =>
    intro p hp
    simp only [Nat.cast_zero, zero_mul] at hp
    exact (p.pos.not_gt hp).elim
  | succ n ih =>
    intro p hp
    by_cases h : p.d < p.s
    · exact small_recover p ((div_lt_one p.s_pos).mpr h)
    let r : DeletionRate := ⟨1/3,by norm_num,by norm_num⟩
    have hs := p.s_pos
    let t : DeletionRate := ⟨p.d - p.s/2, by linarith, by linarith [p.lt_one]⟩
    have ht : t.d < n * (t.s/2) := by
      rw [Nat.cast_succ, add_mul, one_mul] at hp
      have hle : p.s ≤ t.s := by change 1 - p.d ≤ 1 - (p.d - p.s/2); linarith
      exact lt_of_lt_of_le (show p.d - p.s/2 < n * (p.s/2) by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    exact compose (ih t ht) (small_recover r (by norm_num [r, DeletionRate.r, DeletionRate.s]))
      (by simp only [t, r, DeletionRate.s]; ring)

/-! ## The two charges at a raw cut -/

abbrev B (q : DeletionRate) := blockMax q.d q.pos.le q.lt_one.le

def U_split (q : DeletionRate) (L : ℕ) := B q L / L

theorem subadditive (q : DeletionRate) : Subadditive (B q) :=
  Information.subadditive q.d q.pos.le q.lt_one.le

theorem sandwich (q : DeletionRate) (hn : 0 < n) :
    operationalCapacity q.d q.pos.le q.lt_one.le ≤ U_split q n ∧
    U_split q n ≤ operationalCapacity q.d q.pos.le q.lt_one.le + log (1+n) / log 2 / n := by
  rw [operational_eq_infoRate, U_split, le_div_iff₀ (Nat.cast_pos.mpr hn),
    div_le_iff₀ (Nat.cast_pos.mpr hn), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
    mul_comm]
  exact Information.sandwich _ _ _ hn

theorem limit (q : DeletionRate) :
    Tendsto (U_split q) atTop (nhds (operationalCapacity q.d q.pos.le q.lt_one.le)) := by
  rw [operational_eq_infoRate]
  exact Information.converges ..

private theorem recode [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ)
    (hf : Function.Injective f) :
    mutualInformation P (fun x => (K x).map f) = mutualInformation P K := by
  simp only [mutualInformation, ← Law.map_mix, Law.entropy_map_injective _ f hf]

private def flipX (x : BitWord n) : BitWord n := Bool.not ∘ x

private def flipY (y : Output n) : Output n :=
  ⟨y.val.map Bool.not, by simpa using y.property⟩

private theorem twice (x : BitWord n) : flipX (flipX x) = x := by
  funext i; simp [flipX]

private theorem flip_info (q : DeletionRate) (P : Law (BitWord n)) :
    I q (P.map flipX) = I q P := by
  have h : Function.Involutive (@flipY n) := by
    intro y
    exact Subtype.ext (by simp [flipY, List.map_map, Function.comp_def])
  have hr (x : BitWord n) : row q (flipX x) = (row q x).map flipY := by
    unfold row deletionChannel
    rw [Law.map_comp]
    congr 1
    funext e
    exact Subtype.ext (by simp [delete, flipX, flipY, List.map_map])
  change mutualInformation (P.map flipX) (row q) / log 2 =
    mutualInformation P (row q) / log 2
  rw [mutualInformation, Law.mix_map, Law.map_expectation P flipX (fun x => (row q x).entropy)]
  simp only [hr]
  exact congrArg (· / log 2) (recode P (row q) flipY h.injective)

def symmetric (μ : StationaryLaw) : StationaryLaw where
  mass w := (μ w + μ (w.map Bool.not))/2
  nonneg w := div_nonneg (add_nonneg (μ.nonneg _) (μ.nonneg _)) zero_le_two
  empty := by norm_num [μ.empty]
  left w := by
    simp only [List.map_cons, Bool.not_false, Bool.not_true]
    linarith only [μ.left w, μ.left (w.map Bool.not)]
  right w := by
    simp only [List.map_append, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]
    linarith only [μ.right w, μ.right (w.map Bool.not)]

theorem symmetric_info (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    μ.blockInfo q n ≤ (symmetric μ).blockInfo q n := by
  let U : Law Bool := ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩
  let P := μ.block n
  let K : Bool → Law (BitWord n) := fun b => if b then P.map flipX else P
  have he : U.mix K = (symmetric μ).block n := by
    ext x
    have h : Function.Involutive (@flipX n) := twice
    have hx := P.map_mass_injective _ h.injective (flipX x)
    rw [twice] at hx
    simp [Law.mix, U, K, hx]
    simp only [P, StationaryLaw.block, symmetric, flipX, List.map_ofFn]
    ring
  have h := I_mix q U K
  rw [he] at h
  simp [U, K, flip_info] at h
  change I q P ≤ I q ((symmetric μ).block n)
  linarith only [h]

theorem symmetric_witness (q : DeletionRate) :
    ∃ μ : StationaryLaw, (∀ w : Word, μ (w.map Bool.not) = μ w) ∧
      ∀ n : ℕ, n * C q ≤ μ.blockInfo q n := by
  obtain ⟨μ,ho⟩ := exists_optimal q
  refine ⟨symmetric μ,fun w => ?_,fun n => ?_⟩
  · simp [symmetric, List.map_map, Function.comp_def, add_comm]
  · have h := μ.block_lower q n
    rw [ho] at h
    exact h.trans (symmetric_info ..)

def output (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) := (μ.block n).mix (row q)

def separate (q : DeletionRate) (n : ℕ) (x : BitWord (n+n)) :=
  pair (row q (front n n x)) (row q (back n n x))

def seam (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :=
  (μ.block (n+n)).mix (separate q n)

def product (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :=
  pair (output q μ n) (output q μ n)

theorem marginals (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    (seam q μ n).map Prod.fst = output q μ n ∧
    (seam q μ n).map Prod.snd = output q μ n := by
  have h (P Q : Law (Output n)) : (pair P Q).map Prod.fst = P := by
    ext a
    simp only [pair, Law.map, Law.joint, Fintype.sum_prod_type]
    rw [sum_comm]
    simp [← mul_sum, Q.total]
  have h' (P Q : Law (Output n)) : (pair P Q).map Prod.snd = Q := by
    rw [pair, Law.map_joint_snd, Law.mix_const]
  constructor
  · simp only [seam, Law.map_mix, separate, h, ← Law.mix_map _ (front n n) (row q),
      μ.block_front, output]
  · simp only [seam, Law.map_mix, separate, h', ← Law.mix_map _ (back n n) (row q),
      μ.block_back, output]

theorem seam_support (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (z) :
    (product q μ n).mass z = 0 → (seam q μ n).mass z = 0 := by
  intro hz
  obtain ⟨h₁,h₂⟩ := marginals q μ n
  apply le_antisymm _ ((seam q μ n).nonneg _)
  rcases mul_eq_zero.mp hz with h|h
  · exact ((seam q μ n).map_mass_ge Prod.fst z).trans_eq (by rw [h₁]; exact h)
  · exact ((seam q μ n).map_mass_ge Prod.snd z).trans_eq (by rw [h₂]; exact h)

def traceMI (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :=
  (seam q μ n).divergence (product q μ n) / log 2

theorem traceMI_eq (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    traceMI q μ n * log 2 = 2 * (output q μ n).entropy - (seam q μ n).entropy := by
  let P := seam q μ n
  let Q := output q μ n
  have ht (z) : P.mass z * log ((product q μ n).mass z) =
      P.mass z * log (Q.mass z.1) + P.mass z * log (Q.mass z.2) := by
    by_cases hz : P.mass z = 0
    · simp [hz]
    have h : Q.mass z.1 * Q.mass z.2 ≠ 0 := mt (seam_support q μ n z) hz
    change P.mass z * log (Q.mass z.1 * Q.mass z.2) = _
    rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), mul_add]
  rw [traceMI, div_mul_cancel₀ _ log_two.ne', Law.divergence_eq, Law.crossEntropy]
  change -(∑ z, P.mass z * _) - P.entropy = 2*Q.entropy - P.entropy
  simp_rw [ht, sum_add_distrib]
  rw [← Law.map_expectation P Prod.fst (fun z => log (Q.mass z)),
    ← Law.map_expectation P Prod.snd (fun z => log (Q.mass z)),
    (marginals q μ n).1, (marginals q μ n).2]
  unfold Q Law.entropy
  ring

private theorem joined (q : DeletionRate) (n : ℕ) :
    (row q : BitWord (n+n) → Law (Output (n+n))) =
      fun x => (separate q n x).map join := by
  funext x
  exact (congrArg (row q) (show Fin.append (front n n x) (back n n x) = x from
    Fin.append_castAdd_natAdd)).symm.trans (channel_append _ _ _ _ _)

/-- `I(X;J | Y)` in bits: `(Y,J)` and the ordered pair of traces
are injective recodings of one another (`join_count_injective`). -/
def splitCMI (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :=
  mutualInformation (μ.block (n+n)) (separate q n) / log 2 - μ.blockInfo q (n+n)

theorem splitCMI_eq (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    splitCMI q μ n =
      mutualInformation (μ.block (n+n))
        (fun x => (separate q n x).map (fun p => (join p, Information.count p))) / log 2 -
        μ.blockInfo q (n+n) := by
  rw [recode _ _ _ join_count_injective, splitCMI]

private theorem process [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ) :
    mutualInformation P (fun x => (K x).map f) ≤ mutualInformation P K := by
  let Q := P.mix K
  have h (x) : P.mass x * ((K x).map f).divergence (Q.map f) ≤
      P.mass x * (K x).divergence Q := by
    by_cases hx : P.mass x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left (Law.divergence_map_le (K x) Q f ?_) (P.nonneg x)
    intro b hb
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg b))).mp hb x (mem_univ x))).resolve_left hx
  have hb := sum_le_sum (s := univ) fun x _ => h x
  have e {T : Type} [Fintype T] (R : Law T) : R.divergence R = 0 := by simp [Law.divergence]
  unfold Q at hb
  rwa [dual_identity, dual_identity, Law.map_mix, e, e, add_zero, add_zero] at hb

theorem splitCMI_nonneg (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    0 ≤ splitCMI q μ n := by
  rw [splitCMI, sub_nonneg, StationaryLaw.blockInfo, I, deletionInformation,
    div_le_div_iff_of_pos_right log_two]
  rw [show deletionChannel (n+n) q.d q.pos.le q.lt_one.le = _ from joined q n]
  exact process _ (separate q n) join

theorem seam_identity (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) :
    2 * μ.blockInfo q n - μ.blockInfo q (n+n) = traceMI q μ n + splitCMI q μ n := by
  have hh : ∑ x, (μ.block (n+n)).mass x * (separate q n x).entropy =
      2 * ∑ x, (μ.block n).mass x * (row q x).entropy := by
    simp only [separate, Alignment.pair_entropy, mul_add, sum_add_distrib]
    rw [← Law.map_expectation (μ.block (n+n)) (front n n) (fun x => (row q x).entropy),
      ← Law.map_expectation (μ.block (n+n)) (back n n) (fun x => (row q x).entropy),
      μ.block_front, μ.block_back, two_mul]
  rw [splitCMI, ← add_sub_assoc, sub_left_inj]
  apply mul_right_cancel₀ log_two.ne'
  rw [add_mul, traceMI_eq, div_mul_cancel₀ _ log_two.ne', mul_assoc, StationaryLaw.blockInfo,
    I, deletionInformation, div_mul_cancel₀ _ log_two.ne', mutualInformation, mutualInformation, hh]
  unfold output seam row
  ring

theorem seam_bound (ho : Optimal q μ) (n : ℕ) :
    traceMI q μ n + splitCMI q μ n ≤ 2 * (B q n - n * C q) := by
  rw [← seam_identity]
  have h := μ.block_lower q (n+n)
  rw [Nat.cast_add, ho] at h
  have h' : μ.blockInfo q n ≤ B q n := le_blockMax _ _ _ _
  linarith

/-! ## Testing a joint law against the product of its marginals -/

private theorem tilt (P Q : Law α) (hs : ∀ z, Q.mass z = 0 → P.mass z = 0)
    (f : α → ℝ) {M t : ℝ} (hf : ∀ z, |f z| ≤ M) (ht : 0 < t) (hu : t*M ≤ 1) :
    t * ((∑ z, P.mass z * f z) - ∑ z, Q.mass z * f z) ≤ P.divergence Q + (t*M)^2 := by
  have step (z) : P.mass z - Q.mass z + t*(P.mass z * f z - Q.mass z * f z) ≤
      P.mass z * (log (P.mass z) - log (Q.mass z)) + Q.mass z * (t*M)^2 := by
    by_cases hz : Q.mass z = 0
    · simp [hz, hs z hz]
    have h := Law.gibbs_term _ _ (P.nonneg z)
      (mul_pos (lt_of_le_of_ne (Q.nonneg z) (Ne.symm hz)) (exp_pos (t*f z)))
    rw [log_mul hz (exp_pos _).ne', log_exp] at h
    have he : |t*f z| ≤ t*M := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hf z) ht.le
    have he' := (abs_le.mp (abs_exp_sub_one_sub_id_le (he.trans hu))).2
    have hb : (t*f z)^2 ≤ (t*M)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    linarith only [h, mul_le_mul_of_nonneg_left (he'.trans hb) (Q.nonneg z)]
  have h := sum_le_sum (s := univ) fun z _ => step z
  simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, P.total, Q.total,
    sub_self, zero_add, one_mul, Law.divergence] using h

private theorem test_bound (P Q : Law α) (hs : ∀ z, Q.mass z = 0 → P.mass z = 0)
    (f : α → ℝ) {M t : ℝ} (hf : ∀ z, |f z| ≤ M) (ht : 0 < t) (hu : t*M ≤ 1) :
    t * |(∑ z, P.mass z * f z) - ∑ z, Q.mass z * f z| ≤ P.divergence Q + (t*M)^2 := by
  rw [← abs_of_pos ht, ← abs_mul, abs_le, abs_of_pos ht]
  refine ⟨?_,tilt P Q hs f hf ht hu⟩
  have h := tilt P Q hs (fun z => -f z) (fun z => by simpa using hf z) ht hu
  simp only [mul_neg, sum_neg_distrib] at h
  linarith

private def cyl (u x : Word) : ℝ := if x.take u.length = u then 1 else 0

private theorem cyl_local (u : Word) : Local u.length (cyl u) :=
  fun x y hx => by rw [cyl, List.take_append_of_le_length hx, cyl]

private theorem cyl_le (u x : Word) : |cyl u x| ≤ 1 := by
  unfold cyl; split <;> norm_num

open Pads in
private theorem cyl_box {R : Word → Word → ℝ} (hR : Joint R) (u v : Word)
    (hm : u.length ≤ m) (hn : v.length ≤ n) :
    box R m n (fun x y => cyl u.reverse x.reverse * cyl v y) = R u v := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hn
  rw [ha, hb, Nat.add_comm u.length, box, sum_words_add]
  have hl (x z : Word) (hz : z ∈ words u.length) :
      cyl u.reverse (x++z).reverse = if z = u then 1 else 0 := by
    simp [cyl, ← mem_words.mp hz]
  have hr (y z : Word) (hz : z ∈ words v.length) :
      cyl v (z++y) = if z = v then 1 else 0 := by
    rw [cyl, ← mem_words.mp hz, List.take_left]
  rw [← left_sum hR a u v]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem u (mem_words.mpr rfl)]
  · rw [sum_words_add, sum_eq_single_of_mem v (mem_words.mpr rfl)]
    · simpa [hl x u (mem_words.mpr rfl), cyl, List.take_left] using right_sum hR b (x++u) v
    · intro z hz hne
      exact sum_eq_zero fun y _ => by rw [hr y z hz]; simp [hne]
  · intro z hz hne
    simp only [hl x z hz, ite_eq_right hne, zero_mul, mul_zero, sum_const_zero]

private theorem mul_close {a b x y ε : ℝ} (he : ε ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε) : |x*y-a*b| ≤ 3*ε := by
  have hx' : |x| ≤ 2 := by
    have h := abs_add_le (x-a) a
    rw [sub_add_cancel] at h
    linarith only [h, hx, ha, he]
  rw [show x*y-a*b = x*(y-b)+(x-a)*b by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul hx' hy (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)]

open Pads in
private theorem recover_box {R : Word → Word → ℝ} (hR : Joint R) (u v : Word)
    (hm : u.length ≤ n) (hn : v.length ≤ n) {f g : Word → ℝ} {ε : ℝ} (he : ε ≤ 1)
    (hf : ∀ x, |E q x f - cyl u.reverse x| ≤ ε) (hg : ∀ x, |E q x g - cyl v x| ≤ ε) :
    |box R n n (fun x y => E q x.reverse f * E q y g) - R u v| ≤ 3*ε := by
  rw [← cyl_box hR u v hm hn, ← box_sub, abs_le]
  have h (x y : Word) := abs_le.mp
    (mul_close he (cyl_le u.reverse x.reverse) (cyl_le v y) (hf x.reverse) (hg y))
  constructor
  · exact (box_const hR n n (-(3*ε))).symm.trans_le
      (box_mono hR fun x y _ _ => (h x y).1)
  · exact (box_mono hR (g := fun _ _ => 3*ε) fun x y _ _ => (h x y).2).trans_eq
      (box_const hR n n _)

def test (f g : Word → ℝ) (z : Output n × Output n) := f z.1.val.reverse * g z.2.val

private theorem pair_mean (P Q : Law (Output n)) (f g : Word → ℝ) :
    ∑ z, (pair P Q).mass z * test f g z =
      (∑ z, P.mass z * f z.val.reverse) * ∑ z, Q.mass z * g z.val := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [pair, Law.joint, test]; ring

open Pads in
theorem seam_mean (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (f g : Word → ℝ) :
    ∑ z, (seam q μ n).mass z * test f g z =
      box (fun x y => μ (x++y)) n n (fun x y => E q x.reverse f * E q y g) := by
  rw [seam, Law.mix_expectation, ← (Fin.appendEquiv (α := Bool) n n).sum_comp,
    Fintype.sum_prod_type]
  have hf (x y : BitWord n) : front n n (Fin.append x y) = x := by funext i; simp [front]
  have hg (x y : BitWord n) : back n n (Fin.append x y) = y := by
    funext i; simp only [back, Fin.append_right]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, separate, pair_mean, hf, hg, StationaryLaw.block,
    List.ofFn_fin_append]
  unfold box
  rw [← sum_words_fn n]
  apply sum_congr rfl
  intro x _
  rw [← sum_words_fn n]
  simp only [E_reverse, E_fn]

open Pads in
theorem product_mean (q : DeletionRate) (μ : StationaryLaw) (n : ℕ) (f g : Word → ℝ) :
    ∑ z, (product q μ n).mass z * test f g z =
      box (fun x y => μ x * μ y) n n (fun x y => E q x.reverse f * E q y g) := by
  rw [product, pair_mean, output, Law.mix_expectation, Law.mix_expectation, sum_mul_sum, box,
    ← sum_words_fn n]
  apply sum_congr rfl
  intro x _
  rw [← sum_words_fn n]
  exact sum_congr rfl fun _ _ => by simp only [E_reverse, E_fn, StationaryLaw.block]; ring

theorem dependence (ho : Optimal q μ) : ∃ u v : Word, μ (u++v) ≠ μ u * μ v := by
  by_contra! h
  apply no_finite_order_markov ho 0
  intro x t ht b
  have : t = [] := List.length_eq_zero_iff.mp ht
  simp [this, μ.empty, h]

theorem seam_positive (q : DeletionRate) (μ : StationaryLaw) {u v : Word}
    (h : μ (u++v) ≠ μ u * μ v) :
    ∃ η : ℝ, 0 < η ∧ ∀ n, u.length ≤ n → v.length ≤ n → η ≤ traceMI q μ n := by
  let δ := |μ (u++v) - μ u * μ v|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr h)
  let ε := min 1 (δ/12)
  have he : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨_,f,hf,hu⟩ := recover q _ _ (cyl_local u.reverse) _ he
  obtain ⟨_,g,hg,hv⟩ := recover q _ _ (cyl_local v) _ he
  obtain ⟨A,ha,hA⟩ := hf.bound
  obtain ⟨B,hb,hB⟩ := hg.bound
  let M := A * B
  have hm : 0 < M := mul_pos ha hb
  let t := min (1/M) (δ/4/M^2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have h1 : t*M ≤ 1 := (le_div_iff₀ hm).mp (min_le_left ..)
  have h2 : t*M^2 ≤ δ/4 := (le_div_iff₀ (sq_pos_of_pos hm)).mp (min_le_right ..)
  refine ⟨(t*δ/4)/log 2,div_pos (by positivity) log_two,fun n hn hn' => ?_⟩
  have hj : Joint (fun x y => μ (x++y)) :=
    ⟨μ.empty,fun _ _ => μ.nonneg _,fun x y => μ.left (x++y),
      fun x y => by simpa only [List.append_assoc] using μ.right (x++y)⟩
  have hi : Joint (fun x y => μ x * μ y) :=
    ⟨by simp [μ.empty],fun x y => mul_nonneg (μ.nonneg _) (μ.nonneg _),
      fun x y => by rw [← add_mul, μ.left],fun x y => by rw [← mul_add, μ.right]⟩
  have hj' := recover_box hj u v hn hn' (min_le_left ..) hu hv
  have hi' := recover_box hi u v hn hn' (min_le_left ..) hu hv
  rw [← seam_mean] at hj'
  rw [← product_mean] at hi'
  let a := ∑ z, (seam q μ n).mass z * test f g z
  let b := ∑ z, (product q μ n).mass z * test f g z
  have hd' : δ/2 ≤ |a-b| := by
    have ha' : |a-μ (u++v)| ≤ 3*ε := hj'
    have hb' : |b-μ u*μ v| ≤ 3*ε := hi'
    have e : ε ≤ δ/12 := min_le_right ..
    rw [abs_sub_comm] at ha'
    unfold δ at *
    linarith only [ha',hb',e,abs_sub_le (μ (u++v)) a (μ u * μ v), abs_sub_le a b (μ u * μ v)]
  have htest (z : Output n × Output n) : |test f g z| ≤ M := by
    rw [test, abs_mul]
    exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ha.le
  have hkl := test_bound _ _ (seam_support q μ n) _ htest ht h1
  rw [traceMI, div_le_div_iff_of_pos_right log_two]
  unfold a b at hd'
  linarith only [hkl, mul_le_mul_of_nonneg_left hd' ht.le, mul_le_mul_of_nonneg_left h2 ht.le]

theorem obstruction (q : DeletionRate) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop,
      η / L ≤ U_split q L - operationalCapacity q.d q.pos.le q.lt_one.le := by
  obtain ⟨μ,ho⟩ := exists_optimal q
  obtain ⟨u,v,h⟩ := dependence ho
  obtain ⟨η,he,hm⟩ := seam_positive q μ h
  refine ⟨η/2,half_pos he,?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop u.length,
    eventually_ge_atTop v.length] with L hL hu hv
  rw [operational_eq_infoRate, U_split, le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.mpr hL),
    add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hL).ne']
  linarith only [seam_bound ho L, splitCMI_nonneg q μ L, hm L hu hv]

end
end DeletionCapacity.Structural.SplitObstruction
