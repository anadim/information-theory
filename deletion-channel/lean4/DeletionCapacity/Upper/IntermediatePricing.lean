import DeletionCapacity.Upper.SignedConverse
import DeletionCapacity.Upper.SmallDRouting

/-! An additional price on the intermediate word, after preliminary
thinning but before the channel at the Bellman anchor. The sign test
is unconditional in the length of this word. -/

namespace DeletionCapacity.Upper.IntermediatePricing
open BdcUpper BDCFormal Pressure
noncomputable section
set_option maxHeartbeats 1500000

variable {q p : Anchor}

def combined (q p : Anchor) : Anchor where
  d := combinedDeletion q.d p.d
  pos := add_pos q.pos (mul_pos q.spos p.pos)
  lt_one := by
    have h := mul_pos q.spos p.spos
    unfold combinedDeletion
    unfold Anchor.s at h
    linarith

theorem survival (q p : Anchor) : (combined q p).s = q.s * p.s := by
  unfold Anchor.s combined combinedDeletion
  ring

theorem cutoff (q p : Anchor) {H : ℝ} (hH : 0 < H) (h : q.s / q.d = 1/H) :
    (combined q p).d = 1 - p.s/(1+H) := by
  have s : q.s * (1+H) = 1 := by
    have a := (div_eq_div_iff q.pos.ne' hH.ne').mp h
    rw [mul_add,mul_one,a,one_mul]
    unfold Anchor.s
    ring
  have e := survival q p
  rw [show q.s = 1/(1+H) from (eq_div_iff (by positivity)).mpr s] at e
  change 1 - (combined q p).d = _ at e
  rw [one_div,inv_mul_eq_div] at e
  linarith

def sym (C : Word → ℝ) (y : Word) := (1/2 : ℝ) * (C y + C y.reverse)

def Admissible (q : Anchor) (C : Word → ℝ) : Prop :=
  ∀ x, 0 ≤ mean q x (sym C)

def skew (J : Word → ℝ) (y : Word) := J y - J y.reverse

theorem sym_skew (J : Word → ℝ) (y : Word) : sym (skew J) y = 0 := by
  simp only [sym,skew,List.reverse_reverse]
  ring

theorem reversal_and_gaps (J : Word → ℝ) {G : Word → ℝ} (h : ∀ x, 0 ≤ mean q x G) :
    Admissible q (fun y => skew J y + G y) := by
  intro x
  have a := h x
  have b := h x.reverse
  rw [Reverse.reverse_mean] at b
  simp only [sym,skew,List.reverse_reverse,mean,expect_add,expect_sub,expect_mul] at a b ⊢
  linarith only [a,b]

section Prefix

def front (f : Word → ℝ) : Word → Word → ℝ
  | [], y => f y
  | _::_, [] => 0
  | a::v, b::y => if a = b then front f v y else 0

def tally (f : Word → ℝ) : Word → ℝ
  | [] => 0
  | a::y => f (a::y) + tally f y

def hit (v y : Word) : ℝ := if v <+: y then 1 else 0

/-- If every priced prefix reaches some action `b`, prefix-freeness
ensures that its price is decided at every action `a`. -/
theorem hit_stable {v a b : Word} (hv : v <+: b) (free : a <+: b → a = b) (u : Word) :
    hit v (a ++ u) = hit v a := by
  have e : v <+: a ++ u ↔ v <+: a := by
    refine ⟨fun h => ?_,fun h => h.trans (List.prefix_append _ _)⟩
    by_cases le : v.length ≤ a.length
    · rw [List.prefix_iff_eq_take,List.take_append_of_le_length le] at h
      exact List.prefix_iff_eq_take.mpr h
    · have t := congrArg (List.take a.length) (List.prefix_iff_eq_take.mp h)
      have lt := (not_le.mp le).le
      simp only [List.take_take,Nat.min_eq_left lt,
        List.take_append_of_le_length le_rfl,List.take_length] at t
      rw [free ((List.prefix_iff_eq_take.mpr t.symm).trans hv)]
      exact hv
  simp only [hit,e]

private theorem tally_snoc (v y : Word) (b : Bool) :
    tally (hit v) (y ++ [b]) = tally (hit v) y + if v <:+ y ++ [b] then 1 else 0 := by
  induction y with
  | nil =>
    have h : v <+: ([] : Word) ++ [b] ↔ v <:+ [b] := by
      rw [List.prefix_concat_iff,List.suffix_cons_iff]
      simp
    rw [List.nil_append] at h ⊢
    simp only [tally,hit,h,add_zero,zero_add]
  | cons a y ih =>
    rw [List.cons_append,tally,ih,tally]
    by_cases e : v = a::(y ++ [b])
    · subst v
      have p : ¬ a::(y ++ [b]) <+: a::y := fun h => by simpa using h.length_le
      have s : ¬ a::(y ++ [b]) <:+ y ++ [b] := fun h => by simpa using h.length_le
      simp [hit,p,s,add_comm]
    · have p : v <+: a::(y ++ [b]) ↔ v <+: a::y := by
        rw [← List.cons_append,List.prefix_concat_iff,List.cons_append,or_iff_right e]
      simp only [hit,p,List.suffix_cons_iff,or_iff_right e,add_assoc]

theorem tally_reverse (v y : Word) : tally (hit v.reverse) y.reverse = tally (hit v) y := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.reverse_cons,tally_snoc,ih,← List.reverse_cons]
    simp only [List.reverse_suffix,tally,hit,add_comm]

theorem reversal_prefix (v : Word) (c : ℝ) :
    Admissible q (tally (fun y => c * (hit v y - hit v.reverse y))) := by
  have e : tally (fun y => c * (hit v y - hit v.reverse y)) =
      skew (fun y => c * tally (hit v) y) := by
    funext y
    have r := tally_reverse v.reverse y
    rw [List.reverse_reverse] at r
    rw [skew,r]
    clear r
    induction y with
    | nil => simp [tally]
    | cons b y ih => rw [tally,tally,tally,ih]; ring
  rw [e]
  intro x
  simp only [mean,sym_skew,expect_const,le_refl]

theorem prefix_sum {ι : Type*} (s : Finset ι) (F : ι → Word → ℝ)
    (ok : ∀ i ∈ s, Admissible q (tally (F i))) :
    Admissible q (tally (fun y => ∑ i ∈ s, F i y)) := by
  have add (y : Word) : tally (fun u => ∑ i ∈ s, F i u) y = ∑ i ∈ s, tally (F i) y := by
    induction y with
    | nil => simp [tally]
    | cons b y ih => simp only [tally,ih,Finset.sum_add_distrib]
  intro x
  simp only [mean,sym,add,← Finset.sum_add_distrib,expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun i hi => ok i hi x

private theorem front_nonneg {f : Word → ℝ} (hf : ∀ x, 0 ≤ mean q x f) (x v : Word) :
    0 ≤ mean q x (front f v) := by
  induction x generalizing v with
  | nil =>
    cases v
    · exact hf []
    · simp [mean_nil,front]
  | cons b x ih =>
    cases v with
    | nil => exact hf _
    | cons a v =>
      rw [mean_cons]
      refine add_nonneg (mul_nonneg q.pos.le (ih _)) (mul_nonneg q.spos.le ?_)
      by_cases e : a = b
      · simpa only [front,ite_eq_left e] using ih v
      · simp [front,e,mean,expect_const]

/-- Fix any nonempty retained left context before looking for the next
anchor. Its symbols are not part of the binomial gap experiment. -/
theorem tally_nonneg {f : Word → ℝ} (hf : ∀ x, 0 ≤ mean q x f)
    (v : Word) (hv : v ≠ []) (x : Word) : 0 ≤ mean q x (tally (front f v)) := by
  cases v with
  | nil => contradiction
  | cons a v =>
    induction x with
    | nil => simp [mean_nil,tally]
    | cons b x ih =>
      rw [mean_cons]
      refine add_nonneg (mul_nonneg q.pos.le ih) (mul_nonneg q.spos.le ?_)
      have e : 0 ≤ mean q x (fun y => front f (a::v) (b::y)) := by
        by_cases he : a = b
        · simpa only [front,ite_eq_left he] using front_nonneg hf x v
        · simp [front,he,mean,expect_const]
      simp only [mean,tally,expect_add]
      exact add_nonneg e ih

open PhysicalGap (seek cut)

theorem gap_nonneg {k M : ℕ} {r : ℝ} {F : ℕ → Word → ℝ}
    (odds : q.s / q.d ≤ r) (test : ∀ y, PhysicalGap.Test k M r (fun i => F i y))
    (v : Word) (a : Bool) (x : Word) :
    0 ≤ mean q x (tally (front (seek a (fun i y => cut k (fun j => F j y) i) 0)
      (v ++ [a]))) :=
  tally_nonneg (fun z => (PhysicalGap.tested odds test).seek a z 0) _ (by simp) x

end Prefix

section ThreeEntries

open PhysicalGap (walk seek cut)

def stencil (j : ℕ) (x y z : ℝ) (i : ℕ) :=
  if i = j then x else if i = j+1 then y else if i = j+2 then z else 0

def quad (H : ℝ) (j : ℕ) (x y z a : ℝ) :=
  (z*a + (H*(j+2)*y-z))*a + H^2*(j+1)*(j+2)*x

/-- The two bracketing integers of the minimum on the nonnegative ray.
The derivative on the left need not be negative when clipped at zero. -/
structure Vertex (H : ℝ) (j : ℕ) (x y z : ℝ) (t : ℕ) : Prop where
  leading : 0 ≤ z
  left : t = 0 ∨ 2*z*t + (H*(j+2)*y-z) ≤ 0
  right : 0 ≤ 2*z*(t+1) + (H*(j+2)*y-z)
  atLeft : 0 ≤ quad H j x y z t
  atRight : 0 ≤ quad H j x y z (t+1)

variable {H x y z : ℝ} {j t : ℕ}

theorem Vertex.nonneg (v : Vertex H j x y z t) (i : ℕ) : 0 ≤ quad H j x y z i := by
  have diff (a b : ℝ) : quad H j x y z a - quad H j x y z b =
      (a-b)*(z*(a+b)+(H*(j+2)*y-z)) := by unfold quad; ring
  rcases le_or_gt i t with le | gt
  · rcases v.left with h|h
    · rw [show i = t by omega]; exact v.atLeft
    have a : (i:ℝ) ≤ t := by exact_mod_cast le
    apply v.atLeft.trans
    rw [← sub_nonneg,diff]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
      (by linarith only [h,mul_le_mul_of_nonneg_left a v.leading])
  · have a : (t:ℝ)+1 ≤ i := by exact_mod_cast (show t+1 ≤ i from gt)
    apply v.atRight.trans
    rw [← sub_nonneg,diff]
    exact mul_nonneg (sub_nonneg.mpr a)
      (by linarith only [v.right,mul_le_mul_of_nonneg_left a v.leading])

private theorem choose_step (n i : ℕ) :
    (n.choose (i+1) : ℝ)*(i+1) = (n.choose i : ℝ)*((n:ℝ)-i) := by
  by_cases h : i ≤ n
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub h] at e
    exact e
  · simp [Nat.choose_eq_zero_of_lt (show n < i by omega),
      Nat.choose_eq_zero_of_lt (show n < i+1 by omega)]

theorem stencil_identity (hH : 0 < H) (n j : ℕ) (x y z : ℝ) :
    H^2*(j+1)*(j+2)*walk 1 (1/H) (cut (j+2) (stencil j x y z)) n 0 =
    (n.choose j : ℝ)*(1/H)^j * quad H j x y z ((n:ℝ)-j) := by
  have a := choose_step n j
  have b := choose_step n (j+1)
  rw [Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1 = j+2 by ring] at b
  have c : (n.choose (j+2) : ℝ)*(j+2)*(j+1) =
      (n.choose j : ℝ)*((n:ℝ)-j)*((n:ℝ)-j-1) := by
    rw [b,mul_right_comm,a,sub_sub]
  have e := PhysicalGap.jet_sum (j+2) n (1/H) (stencil j x y z)
  rw [PhysicalGap.jet_scaled,pow_zero,one_mul] at e
  have early : ∑ i ∈ Finset.range j, (n.choose i : ℝ)*(1/H)^i * stencil j x y z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have lt := Finset.mem_range.mp hi
    simp [stencil,lt.ne,show i ≠ j+1 by omega,show i ≠ j+2 by omega]
  rw [e,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,early,zero_add,
    show stencil j x y z j = x by simp [stencil],
    show stencil j x y z (j+1) = y by simp [stencil],
    show stencil j x y z (j+2) = z by simp [stencil],
    pow_succ (1/H) (j+1),pow_succ (1/H) j]
  generalize (1/H)^j = w
  calc
    _ = w * (H^2*(j+1)*(j+2)*(n.choose j : ℝ)*x +
        H*(j+2)*((n.choose (j+1) : ℝ)*(j+1))*y +
        ((n.choose (j+2) : ℝ)*(j+2)*(j+1))*z) := by field_simp
    _ = _ := by rw [a,c]; unfold quad; ring

theorem Vertex.binomial (v : Vertex H j x y z t) (hH : 0 < H) (odds : q.s/q.d ≤ 1/H)
    (m : ℕ) : 0 ≤ walk q.d q.s (cut (j+2) (stencil j x y z)) m 0 := by
  apply PhysicalGap.thinning (one_div_pos.mpr hH) q.spos.le
    (by rw [mul_comm]; exact (div_le_iff₀ q.pos).mp odds)
  intro n
  apply nonneg_of_mul_nonneg_right _ (show 0 < H^2*((j:ℝ)+1)*(j+2) by positivity)
  rw [stencil_identity hH]
  by_cases le : j ≤ n
  · rw [← Nat.cast_sub le]
    exact mul_nonneg (by positivity) (v.nonneg _)
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp le)]

/-- All three amounts can depend on the retained suffix past the second
anchor. In particular a failed right-context match can pay three zeros. -/
theorem shifted_gaps {X Y Z : Word → ℝ} (hH : 0 < H) (odds : q.s/q.d ≤ 1/H)
    (ok : ∀ u, ∃ t, Vertex H j (X u) (Y u) (Z u) t) (v : Word) (a : Bool) (w : Word) :
    0 ≤ mean q w (tally (front (seek a (fun i u =>
      cut (j+2) (stencil j (X u) (Y u) (Z u)) i) 0) (v ++ [a]))) := by
  have pos : PhysicalGap.Positive q (fun i u =>
      cut (j+2) (stencil j (X u) (Y u) (Z u)) i) := by
    intro l n
    apply (expect_const (traceLaw q l) (0:ℝ)).symm.trans_le
    apply expect_mono
    intro u
    obtain ⟨t,h⟩ := ok u.val
    exact h.binomial hH odds n
  exact tally_nonneg (fun u => pos.seek a u 0) _ (by simp) _

def gapWord (l : Word) (a : Bool) (r : Word) (j : ℕ) :=
  (l ++ [a]) ++ (List.replicate j (!a) ++ a::r)

private def remaining (a : Bool) (r : Word) (i j : ℕ) (u : Word) :=
  if i ≤ j then hit (List.replicate (j-i) (!a) ++ a::r) u else 0

private theorem remaining_cons (a : Bool) (r : Word) (i j : ℕ) (b : Bool) (u : Word) :
    remaining a r i j (b::u) =
      if b = a then (if i = j then hit r u else 0) else remaining a r (i+1) j u := by
  unfold remaining
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left (show i+1 ≤ j from h),ite_eq_right h.ne,
      show j-i = j-(i+1)+1 by omega,List.replicate_succ]
    cases a <;> cases b <;> simp [hit,List.cons_prefix_cons]
  · subst j
    cases a <;> cases b <;> simp [hit,List.cons_prefix_cons]
  · simp [not_le.mpr h,show ¬ i+1 ≤ j by omega,h.ne']

/-- The three literal prefix entries of a gap price. Missing the right
context pays zero, even at the end of a short trace. -/
theorem Vertex.gap_prefix (v : Vertex H j x y z t) (hH : 0 < H) (odds : q.s/q.d ≤ 1/H)
    (l : Word) (a : Bool) (r : Word) :
    Admissible q (tally (fun w => x * hit (gapWord l a r j) w +
      y * hit (gapWord l a r (j+1)) w + z * hit (gapWord l a r (j+2)) w)) := by
  let F := fun i u => cut (j+2) (stencil j (x * hit r u) (y * hit r u) (z * hit r u)) i
  have ok (u : Word) : ∃ t, Vertex H j (x * hit r u) (y * hit r u) (z * hit r u) t := by
    by_cases e : r <+: u
    · exact ⟨t,by simpa [hit,e] using v⟩
    · refine ⟨0,?_⟩
      constructor <;> simp [hit,e,quad]
  have sign (w : Word) : 0 ≤ mean q w (tally (front (seek a F 0) (l ++ [a]))) :=
    shifted_gaps hH odds ok l a w
  have scan (w : Word) (i : ℕ) : seek a F i w = x * remaining a r i j w +
      y * remaining a r i (j+1) w + z * remaining a r i (j+2) w := by
    induction w generalizing i with
    | nil => simp [seek,remaining,hit]
    | cons b w ih =>
      rw [seek,remaining_cons,remaining_cons,remaining_cons]
      by_cases e : b = a
      · simp only [e,ite_true,F,cut,stencil]
        split_ifs <;> first | omega | ring
      · simp only [e,ite_false,ih]
  have price (p w : Word) : front (seek a F 0) p w =
      x * hit (p ++ (List.replicate j (!a) ++ a::r)) w +
      y * hit (p ++ (List.replicate (j+1) (!a) ++ a::r)) w +
      z * hit (p ++ (List.replicate (j+2) (!a) ++ a::r)) w := by
    induction p generalizing w with
    | nil => simp [front,scan,remaining]
    | cons b p ih =>
      cases w with
      | nil => simp [front,hit]
      | cons c w =>
        by_cases e : b = c <;> simp [front,e,ih,hit,List.cons_prefix_cons]
  simpa only [skew,sub_self,zero_add,funext (price (l ++ [a])),gapWord] using
    reversal_and_gaps (fun _ => 0) sign

end ThreeEntries

variable {I W : Type*} {A : TailWindow I W} {C : Word → ℝ} {θ : ℝ}

/-- The deterministic action price majorizes the *sum* of prefix charges
on every continuation. The mark code can include a common log shift. -/
structure Invoice (p : Anchor) (A : TailWindow I W) (C : Word → ℝ) (θ : ℝ) where
  action : W → Bool → ℝ
  exterior : W → Bool → I → ℝ
  radius : ℝ
  depth : ℕ
  bounded : ∀ w i, |A.v w i| ≤ radius
  size : ∀ w, (A.raw w).length ≤ depth
  cover : ∀ w b u, C (b :: (A.raw w ++ u)) - C (A.raw w ++ u) ≤ action w b
  sign : SignedConverse.Exterior p A exterior
  rows : SignedConverse.Rows p A (fun _ _ => 0)
    (fun w b i => exterior w b i + action w b) θ

private theorem see_append (p : Anchor) (o : Observer I) (w x : Word) (f : I → ℝ) :
    see p o (w ++ x) f = see p o x (adj p o w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,see_cons,ih,adj]

private theorem Invoice.step (h : Invoice p A C θ) (w : W) (b : Bool) (u : Word) :
    see p A.obs u (adj p A.obs (A.raw w) (localCost p A.obs A.q (A.r w b) b)) +
    see p A.obs u (adj p A.obs (A.exitWord w b) (A.v (A.next w b))) -
    see p A.obs u (A.v w) + h.action w b ≤ θ := by
  have a := (expect_mono (traceLaw p u) (fun y => h.rows w b (A.obs.read y.val))).trans_eq
    (expect_const _ _)
  have s := h.sign w b u
  have zero : SignedConverse.charge p A (fun _ _ => 0) w b =
      localCost p A.obs A.q (A.r w b) b := by
    funext i
    simp only [SignedConverse.charge,mul_zero,sub_zero]
  simp only [zero,see,mean,expect_add,expect_sub,expect_const] at a s ⊢
  linarith only [a,s]

/-- Only the last `depth` symbols can be affected by the initial pad.
Bound the whole short word instead of assigning signs to padded hits. -/
theorem Invoice.word_bound (h : Invoice p A C θ) :
    ∃ R, ∀ x : Word, scoreAt p A.obs A.q x + C x ≤ θ*x.length + R := by
  let f := fun x : Word => scoreAt p A.obs A.q x + C x - θ*x.length
  have ne : (Finset.univ : Finset (Output h.depth)).Nonempty :=
    ⟨Output.empty _,Finset.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image (fun y : Output h.depth => f y.val) ne
  let R := f z.val + h.radius
  have short (y : Word) (hy : y.length ≤ h.depth) (u : Word) (w : W) :
      scoreAt p A.obs A.q y + C y + see p A.obs u (A.v w) ≤ θ*y.length + R := by
    have hi : see p A.obs u (A.v w) ≤ h.radius :=
      (expect_mono (traceLaw p u) (fun t => (abs_le.mp (h.bounded w (A.obs.read t.val))).2)).trans_eq
        (expect_const _ _)
    have g : f y ≤ f z.val := hz ⟨y,hy⟩ (Finset.mem_univ _)
    unfold R f at *
    linarith only [g,hi]
  have inv (y : Word) : ∃ (w : W) (u : Word),
      y ++ A.raw A.init = A.raw w ++ u ∧
      (∀ g, see p A.obs y g = see p A.obs (A.raw w ++ u) g) ∧
      scoreAt p A.obs A.q y + C y + see p A.obs u (A.v w) ≤ θ*y.length + R := by
    induction y with
    | nil =>
      refine ⟨A.init,[],by simp,fun g => ?_,short [] (Nat.zero_le _) _ _⟩
      rw [A.init_word,List.append_nil]
      generalize A.initLen = n
      induction n generalizing g with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,see_cons,← ih]
        exact see_peel p A.obs [] g
    | cons b y ih =>
      obtain ⟨w,u,e,eq,hy⟩ := ih
      refine ⟨A.next w b,A.exitWord w b ++ u,?_,fun g => ?_,?_⟩
      · rw [List.cons_append,e,← List.cons_append,A.closure,List.append_assoc]
      · rw [see_cons,eq,← see_cons,← List.cons_append,A.closure,List.append_assoc]
      by_cases k : h.depth ≤ y.length
      · have pre := congrArg (List.take (A.raw w).length) e
        rw [List.take_append_of_le_length ((h.size w).trans k),
          List.take_append_of_le_length le_rfl,List.take_length] at pre
        have rest := List.take_append_drop (A.raw w).length y
        rw [pre] at rest
        have cp := h.cover w b (y.drop (A.raw w).length)
        rw [rest] at cp
        have hs := score_cons p A.obs A.q b y (A.r w b)
        rw [eq,see_append] at hs
        rw [see_append,List.length_cons,Nat.cast_succ]
        linarith only [hy,hs,cp,h.step w b u]
      · exact short _ (by simp; omega) _ _
  refine ⟨R+h.radius,fun x => ?_⟩
  obtain ⟨w,u,_,_,hu⟩ := inv x
  have lo : -h.radius ≤ see p A.obs u (A.v w) :=
    (expect_const (traceLaw p u) (-h.radius)).symm.trans_le
      (expect_mono _ fun y => (abs_le.mp (h.bounded w (A.obs.read y.val))).1)
  linarith only [hu,lo]

variable {m : ℕ} {L K β : ℝ} {v G : Word → ℝ}

private def score (p : Anchor) (F : Word → ℝ) (x : Word) :=
  mean p x F - (traceLaw p x).entropy

private theorem Invoice.symmetric (h : Invoice p A C θ)
    (test : PhysicalGap.MarkTest A m L v G) :
    ∃ D, ∀ x : Word, score p (price A m L v) x + sym C x ≤
      (θ + p.s * Real.log L) * x.length + D := by
  obtain ⟨R,raw⟩ := h.word_bound
  obtain ⟨B,up⟩ := bounded_of_local test.window L v
  refine ⟨R+B,fun x => ?_⟩
  have a := raw x
  have b := raw x.reverse
  rw [scoreAt,Reverse.reverse_mean,Reverse.reverse_entropy,List.length_reverse] at b
  have e := expect_mono (traceLaw p x) (fun y => up y.val)
  have l := Reverse.length_mean p x
  simp only [scoreAt,score,sym,mean,Reverse.symmetric,cost,expect_add,expect_mul,expect_const]
    at a b e l ⊢
  linarith only [a,b,e,congrArg (Real.log L * ·) l]

private theorem mixture (q p : Anchor) (F : Word → ℝ) (x : Word) :
    score (combined q p) F x ≤ mean q x (score p F) := by
  let T := thinOutput x.length p.d p.pos.le p.lt_one.le
  let Q := wordLaw F x.length
  have le := Law.divergence_mix_const_le (traceLaw q x) T Q (wordLaw_pos F _)
  have eq : (traceLaw q x).mix T = traceLaw (combined q p) x :=
    deletionChannel_thinning x.length (listWord x) q.d p.d q.pos.le q.lt_one.le p.pos.le p.lt_one.le
  have cost (z : Output x.length) :
      (T z).divergence Q = score p F z.val + Real.log (partition (weight F) x.length) := by
    rw [show Q = wordLaw F x.length from rfl,wordLaw_div]
    simp only [T,thinOutput,expect,Law.map_expectation,
      Law.entropy_map_injective _ _ (Output.weaken_injective z.property)]
    rfl
  rw [eq] at le
  change (traceLaw (combined q p) x).divergence Q ≤
    expect (traceLaw q x) (fun z => (T z).divergence Q) at le
  simp only [cost,expect_add,expect_const] at le
  rw [show Q = wordLaw F x.length from rfl,wordLaw_div] at le
  exact le_of_add_le_add_right le

private theorem ambient_of_score {a : Anchor} {t D : ℝ}
    (test : PhysicalGap.MarkTest A m L v G)
    (up : ∀ x : Word, score a (price A m L v) x ≤ t*x.length + D)
    (credit : ∀ x, -K ≤ mean a x G) : AmbientEnvelope a t ((D+K)/2) := by
  let F := fun y => price A m L v y - G y
  intro n
  refine ⟨wordLaw F n,wordLaw_pos _ _,fun x => ?_⟩
  rw [wordLaw_div]
  simp only [thinOutput,expect,Law.map_expectation,
    Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
  change mean a x.val F - (traceLaw a x.val).entropy + Real.log (partition (weight F) n) ≤ _
  have z := Real.log_le_log (part_pos F n) (test.partition_bound n)
  have e : mean a x.val F = mean a x.val (price A m L v) - mean a x.val G :=
    expect_sub _ _ _
  have u := up x.val
  unfold score at u
  rw [e]
  linarith only [u,credit x.val,z]

/-- Reversal alone requires no preliminary thinning and incurs no new cutoff. -/
theorem Invoice.raw_ambient (h : Invoice p A C θ) (test : PhysicalGap.MarkTest A m L v G)
    (sign : ∀ y, 0 ≤ sym C y) (credit : ∀ x, -K ≤ mean p x G) :
    ∃ D, AmbientEnvelope p (θ + p.s * Real.log L) D := by
  obtain ⟨D,up⟩ := h.symmetric test
  exact ⟨_,ambient_of_score (D := D) test
    (fun x => (le_add_of_nonneg_right (sign x)).trans (up x)) credit⟩

theorem Invoice.raw_certified (h : Invoice p A C θ) (test : PhysicalGap.MarkTest A m L v G)
    (sign : ∀ y, 0 ≤ sym C y) (credit : ∀ x, -K ≤ mean p x G)
    (rate : θ + p.s * Real.log L ≤ p.s * β * Real.log 2) : Bounds.Certified p.d β := by
  obtain ⟨D,env⟩ := h.raw_ambient test sign credit
  exact ⟨p,_,D,rfl,env,rate⟩

/-- The intermediate price is tested at the first thinning, the partition
credit at the combined channel, and the exterior at the second thinning. -/
theorem Invoice.ambient (h : Invoice p A C θ) (test : PhysicalGap.MarkTest A m L v G)
    (sign : Admissible q C) (credit : ∀ x, -K ≤ mean (combined q p) x G) :
    ∃ D, AmbientEnvelope (combined q p) (q.s * (θ + p.s * Real.log L)) D := by
  obtain ⟨D,up⟩ := h.symmetric test
  refine ⟨_,ambient_of_score (D := D) test (fun x => ?_) credit⟩
  have e := expect_mono (traceLaw q x) (fun y => up y.val)
  have l := Reverse.length_mean q x
  have s := sign x
  apply (mixture q p _ x).trans
  simp only [mean,expect_add,expect_mul,expect_const] at e s l ⊢
  rw [l] at e
  linarith only [e,s]

theorem Invoice.certified (h : Invoice p A C θ) (test : PhysicalGap.MarkTest A m L v G)
    (sign : Admissible q C) (credit : ∀ x, -K ≤ mean (combined q p) x G)
    (rate : θ + p.s * Real.log L ≤ p.s * β * Real.log 2) :
    Bounds.Certified (combinedDeletion q.d p.d) β := by
  obtain ⟨D,env⟩ := h.ambient test sign credit
  refine ⟨combined q p,_,D,rfl,env,?_⟩
  rw [survival,mul_assoc q.s,mul_assoc q.s]
  exact mul_le_mul_of_nonneg_left rate q.spos.le

end
end DeletionCapacity.Upper.IntermediatePricing
