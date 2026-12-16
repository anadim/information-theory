import DeletionCapacity.Structural.FrameClosure
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # From finite marker frames to incompatible parity bills -/

namespace DeletionCapacity.Structural

open BDCFormal Information Real Filter Topology Finset Packet Periodic
open scoped Matrix.Norms.Operator Fin.CommRing

set_option autoImplicit false
noncomputable section

variable {μ : StationaryLaw} {z : Word} {r p : ℕ} {q : DeletionRate}

namespace MarkerFrame

private theorem outside (ho : Optimal q μ) [NeZero p] (u : Fin p → Bool) :
    ∃ w : Word, 0 < μ w ∧ (∀ b, b ∈ w) ∧ ¬ 0 < orbit u w := by
  classical
  have hC : 0 < C q := infoRate_pos q.d q.pos.le q.lt_one
  obtain ⟨n,hn⟩ := exists_nat_gt (log (p+2:ℝ)/(C q * log 2))
  rw [div_lt_iff₀ (mul_pos hC log_two),← mul_assoc] at hn
  let f (i : Fin p) (j : Fin n) := u (i + (j.val : Fin p))
  let S : Finset (BitWord n) := univ.image f ∪ {fun _ => false, fun _ => true}
  have he : ∃ x : BitWord n, 0 < (μ.block n).mass x ∧ x ∉ S := by
    by_contra! h
    have hc : S.card ≤ p+2 := by
      apply (card_union_le ..).trans
      apply Nat.add_le_add
      · exact card_image_le.trans_eq (by simp)
      · exact (card_insert_le ..).trans_eq (by simp)
    have hb := Trace.kraft_on (μ.block n) S
      (fun x hx => h x (((μ.block n).nonneg x).lt_of_ne hx.symm)) (fun _ => 0)
      (r := log (p+2:ℝ)) (by rw [exp_log (by positivity)]; simpa using
        (show (S.card:ℝ) ≤ p+2 by exact_mod_cast hc))
    simp only [mul_zero,sum_const_zero,zero_add] at hb
    have hl := μ.block_lower q n
    rw [show μ.infoRate q = C q from ho,StationaryLaw.blockInfo,I,deletionInformation,
      le_div_iff₀ log_two] at hl
    exact hn.not_ge (hl.trans ((mi_le_entropy ..).trans hb))
  obtain ⟨x,hx,hs⟩ := he
  refine ⟨List.ofFn x,hx,?_,?_⟩
  · intro b
    rw [List.mem_ofFn']
    by_contra h
    have e : x = fun _ => !b := by
      funext i
      have hi : x i ≠ b := fun e => h ⟨i,e⟩
      cases b <;> cases e : x i <;> simp [e] at hi ⊢
    apply hs
    rw [e]
    cases b <;> simp [S]
  · rw [orbit_pos]
    rintro ⟨i,hi⟩
    rw [List.length_ofFn,Periodic.read] at hi
    exact hs (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,List.ofFn_injective hi⟩))

private theorem link (he : μ.CesaroIndependent) {x y : Word} (hx : 0 < μ x) (hy : 0 < μ y) :
    ∃ a, 0 < μ (x ++ a ++ y) := by
  obtain ⟨N,hN⟩ := ((he x y).eventually (lt_mem_nhds (mul_pos hx hy))).exists
  by_contra! h
  exact hN.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun a _ => h a))

def Viable (μ : StationaryLaw) (z w : Word) : Prop :=
  Arc z w ∧ (∀ b, b ∈ w) ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c^j ≤ arcProb μ z (copies w j)

variable (F : MarkerFrame μ z r)

include F in
private theorem new_loop (ho : Optimal q μ) (he : μ.CesaroIndependent)
    [NeZero p] (u : Fin p → Bool) :
    ∃ w, Viable μ z w ∧ ¬ 0 < orbit u w := by
  obtain ⟨x,hx,hm,hout⟩ := outside ho u
  obtain ⟨a,ha⟩ := link he F.pos hx
  obtain ⟨b,hb⟩ := link he ha F.pos
  let v := a ++ x ++ b ++ z
  have hv : Arc z v := .inr ⟨_,rfl⟩
  have hp : 0 < arcProb μ z v := div_pos (by simpa only [v,List.append_assoc] using hb) F.pos
  obtain ⟨d,c,hc,hd⟩ := F.repeatable he hv hp
  have hK : 1 ≤ F.K := by unfold K; exact le_add_of_nonneg_left (by positivity)
  refine ⟨v ++ (d ++ z),⟨hv.append (.inr ⟨d,rfl⟩),fun i => by simp [v,hm],
    c/F.K,div_pos hc F.K_pos,?_⟩,?_⟩
  · rintro (_|j)
    · simp [copies,arcProb,div_self F.pos.ne']
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (by positivity) F.K_pos
      (le_self_pow₀ hK (by omega))).trans (hd _)
  · intro h
    apply hout
    exact (((h.trans_le ((orbit u).append_le_left ..)).trans_le
      ((orbit u).append_le_left ..)).trans_le ((orbit u).append_le_left ..)).trans_le
        ((orbit u).append_le_right ..)

theorem Viable.long {w : Word} (h : Viable μ z w) : 0 < w.length :=
  List.length_pos_of_mem (h.2.1 false)

theorem Viable.copies_of {w : Word} (h : Viable μ z w) {j : ℕ} (hj : 0 < j) :
    Viable μ z (copies w j) := by
  obtain ⟨ha,hm,c,hc,h⟩ := h
  refine ⟨ha.copies _, fun b => ?_, c^j, pow_pos hc _,fun k => ?_⟩
  · cases j with
    | zero => omega
    | succ j => simp [copies,hm]
  · rw [← copies_mul,← pow_mul]; exact h _

private theorem orbit_double [NeZero p] (u : Fin p → Bool) (i : Fin p) (ν : StationaryLaw)
    (h : 0 < ν (List.ofFn u ++ List.ofFn u)) : 0 < ν (Periodic.read u i p) := by
  have e (m k : ℕ) (j : Fin p) : Periodic.read u j (m+k) =
      Periodic.read u j m ++ Periodic.read u (j+(m:Fin p)) k := by
    induction k with
    | zero => simp [Periodic.read]
    | succ k ih =>
      rw [Nat.add_succ,read_snoc,ih,read_snoc u _ k,List.append_assoc,Nat.cast_add,add_assoc]
  have e₀ : Periodic.read u 0 (p+p) = List.ofFn u ++ List.ofFn u := by
    rw [e,Fin.natCast_self,add_zero,read_zero]
  rw [← e₀,show p+p = i.val + (p+(p-i.val)) by omega,e,zero_add,Fin.cast_val_eq_self,
    e _ _ i] at h
  exact (h.trans_le (ν.append_le_right ..)).trans_le (ν.append_le_left ..)

private theorem of_length {w : Word} {n : ℕ} (h : w.length = n) :
    ∃ u : Fin n → Bool, List.ofFn u = w := by
  subst n
  exact ⟨w.get,List.ofFn_get _⟩

include F in
theorem periods (ho : Optimal q μ) (he : μ.CesaroIndependent) :
    ∃ (p : ℕ) (_ : NeZero p) (u v : Fin p → Bool),
      Viable μ z (List.ofFn u) ∧ Viable μ z (List.ofFn v) ∧ Nonempty (Zone u v q) := by
  obtain ⟨x,hx,_⟩ := F.new_loop ho he (fun _ : Fin 1 => false)
  have : NeZero x.length := ⟨hx.long.ne'⟩
  obtain ⟨y,hy,hn⟩ := F.new_loop ho he (listWord x)
  let n := x.length*y.length
  have hn' : 0 < n := Nat.mul_pos hx.long hy.long
  have : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨u,hu⟩ := of_length (show (copies x y.length).length = n from length_copies ..)
  obtain ⟨v,hv⟩ := of_length (show (copies y x.length).length = n by
    rw [length_copies,Nat.mul_comm])
  have hU : Viable μ z (List.ofFn u) := by rw [hu]; exact hx.copies_of hy.long
  have hV : Viable μ z (List.ofFn v) := by rw [hv]; exact hy.copies_of hx.long
  refine ⟨n,‹NeZero n›,u,v,hU,hV,zone (fun b => (List.mem_ofFn' ..).mp (hU.2.1 b))
    (fun b => (List.mem_ofFn' ..).mp (hV.2.1 b)) ?_ q⟩
  intro heq
  have hp : 0 < orbit u (List.ofFn v) := by
    rw [← (orbit_eq_iff v u).mpr heq,orbit_pos,List.length_ofFn]
    exact ⟨0,read_zero _⟩
  rw [orbit_pos,List.length_ofFn] at hp
  obtain ⟨i,hi⟩ := hp
  have hs : 0 < orbit (listWord x) (List.ofFn u ++ List.ofFn u) := by
    rw [hu,← copies_add,orbit_pos,length_copies]
    refine ⟨0,?_⟩
    rw [read_copies,show List.ofFn (listWord x) = x from List.ofFn_get x]
  have ht := orbit_double u i _ hs
  rw [hi,hv] at ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hx.long.ne'
  rw [show copies y x.length = copies y j ++ y by rw [hj,copies]] at ht
  exact hn (ht.trans_le ((orbit (listWord x)).append_le_right ..))

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def D (w : Word) := (arcProb μ z w)⁻¹ • F.T w

theorem D_bound (w : Word) : ‖F.D w‖ ≤ F.K := by
  have h := arcProb_nonneg μ z w
  rw [D,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h)]
  rcases h.eq_or_lt with he | hp
  · rw [← he,inv_zero,zero_mul]; exact F.K_pos.le
  rw [inv_mul_le_iff₀ hp,mul_comm]
  exact F.norm_T _

def Ready (μ : StationaryLaw) (z : Word) (L : ℝ) (w : Word) :=
  Arc z w ∧ exp (-(L*w.length)) ≤ arcProb μ z w

theorem Ready.pos {L : ℝ} {w : Word} (h : Ready μ z L w) : 0 < arcProb μ z w :=
  (exp_pos _).trans_le h.2

theorem Viable.ready {x : Word} (hx : Viable μ z x) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ L ≥ a, ∀ j, Ready μ z L (copies x j) := by
  have hln := hx.long
  obtain ⟨ha,_,c,hc,h⟩ := hx
  refine ⟨|log c|,abs_nonneg _,fun L hL j => ⟨ha.copies _,?_⟩⟩
  apply le_trans _ (h j)
  conv_rhs => rw [← exp_log hc,← exp_nat_mul]
  rw [exp_le_exp,length_copies,Nat.cast_mul]
  have hh : -log c ≤ L * x.length :=
    (neg_le_abs _).trans (hL.trans (le_mul_of_one_le_right
      ((abs_nonneg _).trans hL) (by exact_mod_cast hln)))
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) j)]

structure Menu (μ : StationaryLaw) (z : Word) where
  set : Finset Word
  c : ℝ
  pos : 0 < c
  le : c ≤ 1
  arcs : ∀ b ∈ set, Arc z b
  join : ∀ v w, Arc z v → Arc z w → ∃ b ∈ set,
    c * (arcProb μ z v * arcProb μ z w) ≤ arcProb μ z (v ++ b ++ w)

def bound : ℕ → ℝ
  | 0 => F.K
  | k+1 => F.K*F.K*bound k

def err : ℕ → ℝ
  | 0 => 0
  | k+1 => F.K*F.bound k + F.K*F.K*err k

variable {k : ℕ} {x y w : Word} {a L δ : ℝ} {B : Menu μ z}

def Good (B : Menu μ z) (k : ℕ) (x : Word) (a : ℝ) : Prop :=
  Arc z x ∧ 0 ≤ a ∧ B.c^k ≤ a * arcProb μ z x ∧ ‖a • F.T x‖ ≤ F.bound k

def Near (L δ : ℝ) (k : ℕ) (x : Word) (a : ℝ) (y : Word) : Prop :=
  Arc z y ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ exp (L*y.length) ∧
    ‖a • F.T x - t • F.T y‖ ≤ δ * F.err k

theorem start (B : Menu μ z) (δ : ℝ) (hw : Ready μ z L w) :
    F.Good B 0 w (arcProb μ z w)⁻¹ ∧ F.Near L δ 0 w (arcProb μ z w)⁻¹ w := by
  have hp := inv_nonneg.mpr hw.pos.le
  refine ⟨⟨hw.1,hp,by rw [pow_zero,inv_mul_cancel₀ hw.pos.ne'],F.D_bound w⟩,
    hw.1,_,hp,?_,by rw [sub_self,norm_zero,err,mul_zero]⟩
  simpa only [one_div,exp_neg,inv_inv] using one_div_le_one_div_of_le (exp_pos _) hw.2

theorem scaled {b : Word} (hw : Arc z w) (hb : Arc z b) (a : ℝ) (x : Word) :
    ((arcProb μ z w)⁻¹*a) • F.T (w ++ b ++ x) = F.D w * F.T b * (a • F.T x) := by
  rw [F.T_append (hw.append hb),F.T_append hw,D,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]

theorem attach (hg : F.Good B k x a) (hL : 0 ≤ L) (δ : ℝ) (hw : Ready μ z L w) :
    ∃ b ∈ B.set, ∃ x' a', F.Good B (k+1) x' a' ∧
      ∀ w' y, Ready μ z L w' → ‖F.D w - F.D w'‖ ≤ δ → F.Near L δ k x a y →
        F.Near L δ (k+1) x' a' (w' ++ b ++ y) := by
  obtain ⟨hx,ha,hm,hn⟩ := hg
  obtain ⟨b,hb,h⟩ := B.join w x hw.1 hx
  have hb' := B.arcs b hb
  have hn' : ‖F.T b‖ ≤ F.K := by
    apply (F.norm_T b).trans
    exact mul_le_of_le_one_right F.K_pos.le ((div_le_one F.pos).mpr (μ.append_le_left ..))
  have hm' (M N : Mat r) {s t : ℝ} (hs : ‖M‖ ≤ s) (ht : ‖N‖ ≤ t) :
      ‖M * F.T b * N‖ ≤ s * F.K * t :=
    (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
      (mul_le_mul hs hn' (norm_nonneg _) ((norm_nonneg _).trans hs))) ht
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hs) F.K_pos.le))
  have hp := inv_nonneg.mpr hw.pos.le
  have hpos := mul_nonneg hp ha
  refine ⟨b,hb,w ++ b ++ x,(arcProb μ z w)⁻¹*a,⟨(hw.1.append hb').append hx,hpos,?_,?_⟩,?_⟩
  · rw [pow_succ']
    apply (mul_le_mul_of_nonneg_left hm B.pos.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h hpos)
    exact le_of_eq (by field_simp [hw.pos.ne'])
  · rw [F.scaled hw.1 hb',bound]
    exact hm' _ _ (F.D_bound _) hn
  rintro w' y hw' hd ⟨hy,t,ht,ht',he⟩
  refine ⟨(hw'.1.append hb').append hy,_,mul_nonneg (inv_nonneg.mpr hw'.pos.le) ht,?_,?_⟩
  · have hi : (arcProb μ z w')⁻¹ ≤ exp (L*w'.length) := by
      simpa only [one_div,exp_neg,inv_inv] using one_div_le_one_div_of_le (exp_pos _) hw'.2
    apply (mul_le_mul hi ht' ht (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hL
    simp only [List.length_append,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) b.length]
  · rw [F.scaled hw.1 hb',F.scaled hw'.1 hb']
    have e := (norm_add_le ..).trans (add_le_add (hm' _ _ hd hn) (hm' _ _ (F.D_bound w') he))
    rw [sub_mul,sub_mul,mul_sub,sub_add_sub_cancel] at e
    exact e.trans_eq (by rw [err]; ring)

private theorem colors (hd : 0 < δ) :
    ∃ (T : Finset (Mat r × Mat r)) (f : Word → Word → Mat r × Mat r),
      T.Nonempty ∧ (∀ x y, f x y ∈ T) ∧
      ∀ x y x' y', f x y = f x' y' → ‖F.D x - F.D x'‖ ≤ δ ∧ ‖F.D y - F.D y'‖ ≤ δ := by
  classical
  have : ProperSpace (Mat r × Mat r) := FiniteDimensional.proper ℝ _
  obtain ⟨S,_,hs,hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Mat r × Mat r) F.K) (half_pos hd)
  have h (x y) : ∃ t ∈ S, dist (F.D x,F.D y) t < δ/2 := by
    have hy : (F.D x,F.D y) ∈ Metric.closedBall 0 F.K := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le (F.D_bound _) (F.D_bound _)
    obtain ⟨t,ht,he⟩ := Set.mem_iUnion₂.mp (hc hy)
    exact ⟨t,ht,Metric.mem_ball.mp he⟩
  choose f hf hh using h
  refine ⟨hs.toFinset,f,⟨_,hs.mem_toFinset.mpr (hf [] [])⟩,
    fun x y => hs.mem_toFinset.mpr (hf x y),fun x y x' y' he => ?_⟩
  have ht := hh x y
  rw [he] at ht
  have he' := (dist_triangle_right (F.D x,F.D y) (F.D x',F.D y') (f x' y')).trans
    ((add_le_add ht.le (hh x' y').le).trans_eq (add_halves _))
  rw [dist_eq_norm,Prod.norm_def] at he'
  exact max_le_iff.mp he'

variable [NeZero p] {u v : Fin p → Bool} (A : Zone u v q)

def Aligned (δ : ℝ) (h n : ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  (‖F.D (power v n) - F.D (power v h)‖ ≤ δ) ∧
  (‖F.D (power u h) - F.D (power u n)‖ ≤ δ) ∧
  ∀ j ∈ S,
    ‖F.D (power u (A.front n i)) - F.D (power u (A.front n j))‖ ≤ δ ∧
    ‖F.D (power u (A.back n i)) - F.D (power u (A.back n j))‖ ≤ δ

theorem align (hd : 0 < δ) :
    ∃ (h : ℕ) (θ : ℝ), 0 < θ ∧ ∃ᶠ n : ℕ in atTop,
      ∃ S ⊆ A.band n, θ*A.b n ≤ S.card ∧ ∃ i, F.Aligned A δ h n S i := by
  classical
  obtain ⟨T,f,ht,hf,hc⟩ := F.colors hd
  let g (n : ℕ) := f (power v n) (power u n)
  have e : ∃ h, ∃ᶠ n in atTop, g n = g h := by
    by_contra! hn
    have ht' (t) (_ : t ∈ T) : ∀ᶠ n in atTop, g n ≠ t := by
      by_cases he : ∃ h, g h = t
      · obtain ⟨h,rfl⟩ := he
        exact hn h
      exact Eventually.of_forall fun n h => he ⟨n,h⟩
    obtain ⟨n,h⟩ := ((eventually_all_finset T).2 ht').exists
    exact h (g n) (hf ..) rfl
  obtain ⟨h,hh⟩ := e
  have ht' : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  refine ⟨h,_,inv_pos.mpr ht',hh.mono fun n hn => ?_⟩
  let l (i) := power u (A.front n i)
  let a (i) := power u (A.back n i)
  let b (i) := f (l i) (a i)
  have hb : T.card • ((T.card:ℝ)⁻¹*A.b n) ≤ ((A.band n).card:ℝ) := by
    rw [nsmul_eq_mul,mul_inv_cancel_left₀ ht'.ne',A.band_card]
  obtain ⟨t,_,hs⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := b) (fun i _ => hf ..) ht hb
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos (inv_pos.mpr ht')
    (Nat.cast_pos.mpr (A.bpos n))).trans_le hs))
  refine ⟨_,filter_subset ..,hs,i,(hc _ _ _ _ hn).1,(hc _ _ _ _ hn.symm).2,fun j hj => ?_⟩
  exact hc (l i) (a i) (l j) (a j) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

open scoped Classical in
def Menu.pattern (B : Menu μ z) : ℕ → Finset (List Links)
  | 0 => {[]}
  | m+1 => (B.set ×ˢ B.set ×ˢ B.set ×ˢ B.set ×ˢ pattern B m).image
    (fun (a,b,c,d,ls) => ⟨a,b,c,d⟩ :: ls)

theorem Menu.add {m : ℕ} {ls : List Links} (hl : ls ∈ B.pattern m)
    {a b c d : Word} (ha : a ∈ B.set) (hb : b ∈ B.set) (hc : c ∈ B.set) (hd : d ∈ B.set) :
    (⟨a,b,c,d⟩ :: ls) ∈ B.pattern (m+1) := by
  classical
  rw [Menu.pattern]
  exact mem_image.mpr ⟨(a,b,c,d,ls),by simp [ha,hb,hc,hd,hl],rfl⟩

variable {A} {h n : ℕ} {S : Finset ℕ} {i : ℕ}

theorem build_tail (B : Menu μ z) (hL : 0 ≤ L) (hd : 0 < δ)
    (hu : ∀ j, Ready μ z L (power u j)) (hv : ∀ j, Ready μ z L (power v j))
    (he : F.Aligned A δ h n S i) (m : ℕ) :
    ∃ ls ∈ B.pattern m, ls.length = m ∧ ∃ x a, F.Good B (4*m) x a ∧
      A.Every h n S ls (fun y _ => F.Near L δ (4*m) x a y) := by
  induction m with
  | zero =>
    have hs := F.start B δ (hu (A.N n))
    exact ⟨[],by simp [Menu.pattern],rfl,_,_,hs.1,hs.2⟩
  | succ m ih =>
    obtain ⟨ls,hl,hl',x,a,hx,ht⟩ := ih
    obtain ⟨d,hd',x₁,a₁,h₁,g₁⟩ := F.attach hx hL δ (hu (A.back n i))
    obtain ⟨c,hc,x₂,a₂,h₂,g₂⟩ := F.attach h₁ hL δ (hu h)
    obtain ⟨b,hb,x₃,a₃,h₃,g₃⟩ := F.attach h₂ hL δ (hv n)
    obtain ⟨a',ha,x₄,a₄,h₄,g₄⟩ := F.attach h₃ hL δ (hu (A.front n i))
    rw [Nat.mul_succ]
    refine ⟨_,Menu.add hl ha hb hc hd',by simp [hl'],x₄,a₄,h₄,?_⟩
    rw [Zone.Every]
    intro low j hj
    apply ht.mono
    intro y _ hy
    have e₁ := g₁ _ _ (hu (A.back n j)) (he.2.2 j hj).2 hy
    have e₂ : ‖F.D (power u h) - F.D (power u (if low then n else h))‖ ≤ δ := by
      cases low
      · simpa using hd.le
      · exact he.2.1
    have e₃ : ‖F.D (power v n) - F.D (power v (if low then h else n))‖ ≤ δ := by
      cases low
      · simpa using hd.le
      · exact he.1
    have e := g₄ _ _ (hu (A.front n j)) (he.2.2 j hj).1
      (g₃ _ _ (hv _) e₃ (g₂ _ _ (hu _) e₂ e₁))
    simpa only [Zone.unitWord,Zone.block,Zone.island,List.append_assoc] using e

theorem freeze (B : Menu μ z) (hL : 0 ≤ L) (hd : 0 < δ)
    (hu : ∀ j, Ready μ z L (power u j)) (hv : ∀ j, Ready μ z L (power v j))
    (he : F.Aligned A δ h n S i) (m : ℕ) (hs : S ⊆ A.band n)
    (herr : F.K * (δ * F.err (4*m+1)) ≤ B.c^(4*m+1)/2) :
    ∃ w ∈ B.set, ∃ ls ∈ B.pattern m, ls.length = m ∧
      ∃ x a, F.Good B (4*m+1) x a ∧
      A.Every h n S ls (fun y _ => F.Close x a (B.c^(4*m+1))
        (exp (L * A.size h n ls z w)) (A.headWord n z w ++ y)) := by
  obtain ⟨ls,hl,hl',x,a,hg,ht⟩ := F.build_tail B hL hd hu hv he m
  obtain ⟨w,hw,x',a',hg',g⟩ := F.attach hg hL δ (hu (A.N n))
  refine ⟨w,hw,ls,hl,hl',x',a',hg',?_⟩
  apply (ht.and (A.same_length h n ls hs)).mono
  rintro y _ ⟨hy,hy'⟩
  obtain ⟨ha,t,ht₀,ht₁,ht₂⟩ := g _ _ (hu (A.N n)) (by simpa using hd.le) hy
  refine ⟨_,by simp only [Zone.headWord,Zone.guard,List.append_assoc],ha,t,ht₀,ht₁.trans ?_,
    (mul_le_mul_of_nonneg_left ht₂ F.K_pos.le).trans herr⟩
  rw [exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hL
  simp only [Zone.size,Zone.headWord,Zone.guard,List.length_append,hy',Nat.cast_le]
  omega

omit [NeZero p] in
theorem close_weights (hL : 0 ≤ L) {P Q : Law (BitWord n)}
    (ht : gapTV q P Q * (n+1:ℝ) ≤ 1) :
    gapTV q P Q * lg (exp (L*n)) ≤ max 1 (L/log 2) := by
  have hn : 0 ≤ gapTV q P Q := div_nonneg (variation_nonneg _) zero_le_two
  rw [lg,log_exp,show gapTV q P Q * (L*n/log 2) =
    (L/log 2) * (gapTV q P Q * n) by ring]
  apply le_trans _ (le_max_right ..)
  exact mul_le_of_le_one_right (div_nonneg hL log_two.le) ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hn).trans ht)

include F in
theorem violate (hμ : Optimal q μ) (hg : GapBill q) (B : Menu μ z)
    (hu : Viable μ z (List.ofFn u)) (hv : Viable μ z (List.ofFn v))
    (A : Zone u v q) : False := by
  obtain ⟨L₁,hL₁,hU⟩ := hu.ready
  obtain ⟨L₂,_,hV⟩ := hv.ready
  let L := max L₁ L₂
  have hL : 0 ≤ L := hL₁.trans (le_max_left ..)
  obtain ⟨m,_,hm⟩ := A.strong
  let k := 4*m+1
  let γ := B.c^k
  have hγ : 0 < γ := pow_pos B.pos _
  let δ := (γ/2)/(F.K * (|F.err k|+1))
  have hd : 0 < δ := div_pos (half_pos hγ) (mul_pos F.K_pos (by positivity))
  have herr : F.K * (δ * F.err k) ≤ γ/2 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) F.K_pos.le) hd.le).trans_eq
      (div_mul_cancel₀ _ (mul_pos F.K_pos (by positivity)).ne')
  obtain ⟨h,θ,hθ,ha⟩ := F.align A hd
  obtain ⟨M,hM⟩ := F.bounded_bill hμ hg (b := F.K * F.bound k) hγ
    (pow_le_one₀ B.pos.le B.le) (max 1 (L/log 2))
  let test (w : Word) (ls : List Links) (n : ℕ) :=
    ls.length = m → ∀ S : Finset ℕ, S ⊆ A.band n → θ*A.b n ≤ S.card →
      ∃ P Q : Law (BitWord (A.size h n ls z w)),
        (∀ G : Word → Prop, A.Every h n S ls (fun y _ => G (A.headWord n z w ++ y)) →
          (∀ x, 0 < P.mass x → G (List.ofFn x)) ∧ (∀ x, 0 < Q.mass x → G (List.ofFn x))) ∧
        gapTV q P Q * (A.size h n ls z w+1:ℝ) ≤ 1 ∧ M < bill q Q - bill q P
  have ht (w ls) : ∀ᶠ n in atTop, test w ls n := by
    by_cases hl : ls.length = m
    · obtain ⟨c,C,hc,hc'⟩ := A.contrast (ls := ls) (by rw [hl]; exact hm) h z w hθ
      filter_upwards [hc',(Slope.const (M+C)).lt (Slope.line c) hc] with n hn hn'
      intro _ S hs hs'
      obtain ⟨P,Q,hpq,h₁,h₂⟩ := hn S hs hs'
      exact ⟨P,Q,hpq,h₁,by linarith only [hn',h₂]⟩
    exact Eventually.of_forall fun _ he => (hl he).elim
  have hall : ∀ᶠ n in atTop, ∀ w ∈ B.set, ∀ ls ∈ B.pattern m, test w ls n :=
    (eventually_all_finset _).2 fun w _ => (eventually_all_finset _).2 fun ls _ => ht w ls
  obtain ⟨n,⟨S,hs,hs',i,hi⟩,hn⟩ := (ha.and_eventually hall).exists
  obtain ⟨w,hw,ls,hl,hl',x,a,⟨hx,ha',hm',hb⟩,he⟩ :=
    F.freeze B hL hd (hU _ (le_max_left ..)) (hV _ (le_max_right ..)) hi m hs herr
  obtain ⟨P,Q,hpq,h₁,h₂⟩ := hn w hw ls hl hl' S hs hs'
  obtain ⟨hP,hQ⟩ := hpq _ he
  have hb' := hM P Q hx ha' hm' (mul_le_mul_of_nonneg_left hb F.K_pos.le)
    (one_le_exp_iff.mpr (mul_nonneg hL (Nat.cast_nonneg _))) hP hQ
    (h₁.trans (le_max_left ..)) (close_weights hL h₁)
  exact h₂.not_ge ((le_abs_self _).trans hb')

include F in
theorem impossible (hμ : Optimal q μ) (hg : GapBill q) (he : μ.CesaroIndependent) : False := by
  obtain ⟨s,c,hc,hc',ha,hb⟩ := F.bridges he
  obtain ⟨p,hp,u,v,hu,hv,⟨A⟩⟩ := F.periods hμ he
  exact F.violate hμ hg ⟨s,c,hc,hc',ha,hb⟩ hu hv A

end MarkerFrame

theorem infinite_marker_rank_of_gapBill (hg : GapBill q) (hμ : Optimal q μ) (hz : 0 < μ z) :
    InfiniteRank (markerHankel μ z) := by
  intro r hr
  obtain ⟨ν,hν,hz',hr',he⟩ := hr.cesaro_optimal hμ hz
  obtain ⟨_,_,⟨F⟩⟩ := hr'.frame hz'
  exact F.impossible hν hg he

theorem infinite_marker_rank_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ)
    (hz : 0 < μ z) : InfiniteRank (markerHankel μ z) :=
  infinite_marker_rank_of_gapBill hIn.gapBill hμ hz

def FiniteRank (K : Matrix Word Word ℝ) : Prop := ∃ n, RankLE K n

theorem not_finite_marker_rank_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ)
    (hz : 0 < μ z) : ¬ FiniteRank (markerHankel μ z) :=
  fun ⟨n,hn⟩ => infinite_marker_rank_of_inputs hIn hμ hz n hn

theorem no_finite_predictive_rank_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ) :
    InfiniteRank (hankel μ) :=
  (part1_reduction fun _ => infinite_marker_rank_of_inputs hIn hμ).1

theorem no_finite_markov_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ) :
    ∀ k, ¬ μ.MarkovOrderLE k :=
  (part1_reduction fun _ => infinite_marker_rank_of_inputs hIn hμ).2.1

theorem no_finite_hidden_state_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ) :
    ∀ S (H : HiddenMarkov S), μ ≠ H.law :=
  (part1_reduction fun _ => infinite_marker_rank_of_inputs hIn hμ).2.2.1

theorem no_finite_run_markov_of_inputs (hIn : Part1AnalyticInputs q) (hμ : Optimal q μ) :
    ∀ k S, ¬ Nonempty (RunLengthMarkov μ k S) :=
  (part1_reduction fun _ => infinite_marker_rank_of_inputs hIn hμ).2.2.2

theorem InfiniteRank.minor (hr : InfiniteRank (markerHankel μ z)) (hz : 0 < μ z) (n : ℕ) :
    ∃ X Y : Fin n → Word, ((markerHankel μ z).submatrix X Y).det ≠ 0 := by
  induction n with
  | zero => exact ⟨fun _ => [],fun _ => [],by simp⟩
  | succ n ih =>
    obtain ⟨X,Y,hu⟩ := ih
    by_contra! hd
    have hm (x y : Fin n ⊕ Unit → Word) : ((markerHankel μ z).submatrix x y).det = 0 := by
      let e : Fin (n+1) ≃ Fin n ⊕ Unit := (Fintype.equivFinOfCardEq (by simp)).symm
      have h := hd (x ∘ e) (y ∘ e)
      change (((markerHankel μ z).submatrix x y).submatrix e e).det = 0 at h
      rwa [Matrix.det_submatrix_equiv_self] at h
    let F : MarkerFrame μ z n := ⟨hz,X,Y,isUnit_iff_ne_zero.mpr hu,hm⟩
    exact hr n F.rows_self.rank

theorem InfiniteRank.persists (hr : InfiniteRank (markerHankel μ z)) (hz : 0 < μ z)
    {ν : ℕ → StationaryLaw} (hl : ∀ w, Tendsto (fun j => ν j w) atTop (𝓝 (μ w))) (r : ℕ) :
    ∀ᶠ j in atTop, ¬ RankLE (markerHankel (ν j) z) r := by
  obtain ⟨X,Y,h⟩ := hr.minor hz (r+1)
  have hc : Continuous (fun a : Word → ℝ =>
      (Matrix.of fun i j => a (X i ++ z ++ Y j)).det) :=
    Continuous.matrix_det (continuous_matrix fun _ _ => continuous_apply _)
  have ht : Tendsto (fun j => (ν j).mass) atTop (𝓝 μ.mass) := tendsto_pi_nhds.mpr hl
  have hd : Tendsto (fun j => ((markerHankel (ν j) z).submatrix X Y).det) atTop
      (𝓝 ((markerHankel μ z).submatrix X Y).det) := hc.continuousAt.tendsto.comp ht
  filter_upwards [hd.eventually_ne h] with j hj
  intro hb
  have he := hb X Y
  rw [Matrix.rank_of_det_ne_zero hj,Fintype.card_fin] at he
  exact Nat.not_succ_le_self r he

theorem marker_gap_of_inputs (hIn : Part1AnalyticInputs q) (z : Word) (r : ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : StationaryLaw, τ ≤ μ z ∧ RankLE (markerHankel μ z) r →
      μ.infoRate q ≤ C q - ε := by
  apply MarkerFrame.strict_gap
  intro μ hμ ν hl hv
  have hz := hτ.trans_le (ge_of_tendsto' (hl z) fun j => (hv j).1)
  obtain ⟨j,hj⟩ := ((infinite_marker_rank_of_inputs hIn hμ hz).persists hz hl r).exists
  exact hj (hv j).2

/-- Uniform in all kernels and in the (unbounded) distributions of the run lengths. -/
theorem run_gap_of_inputs (hIn : Part1AnalyticInputs q) (k S : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : StationaryLaw, Nonempty (RunLengthMarkov μ k S) →
      μ.infoRate q ≤ C q - ε := by
  apply MarkerFrame.strict_gap
  intro μ hμ ν hl hv
  have hs : 0 < Runs.intensity μ := by
    by_contra he
    exact no_finite_markov_of_inputs hIn hμ 1 (Runs.constant_of_no_switch he)
  obtain ⟨b,c,hc,hz⟩ := Runs.supported_context hs k
  obtain ⟨j,hj⟩ := ((infinite_marker_rank_of_inputs hIn hμ hz).persists hz hl S).exists
  obtain ⟨H⟩ := hv j
  exact hj (H.marker_rank_le b c hc.ge)

end
end DeletionCapacity.Structural
