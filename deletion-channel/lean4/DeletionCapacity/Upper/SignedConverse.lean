import DeletionCapacity.Upper.PhysicalGap

/-! Signed output energies and a second, raw, exterior price. The latter
is priced *after* the adjoint, on the suffix beyond the whole raw leaf.
Only the posterior is required to be a code in the raw inequality. -/

namespace DeletionCapacity.Upper.SignedConverse
open BdcUpper BDCFormal Pressure
noncomputable section

variable {p : Anchor}

section Exterior
open PhysicalGap (walk seek thinning)

def polynomial (t : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then t*((t : ℝ)+1) else if j = 1 then -8*(t : ℝ) else if j = 2 then 32 else 0

theorem polynomial_identity (t m : ℕ) :
    walk 1 (1/4) (polynomial t) m 0 = ((m : ℝ)-t)*(m-t-1) := by
  let f := walk 1 (1/4) (polynomial t)
  have zero (n i : ℕ) (h : 2 < i) : f n i = 0 := by
    induction n generalizing i with
    | zero =>
      simp [f,walk,polynomial, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
    | succ n ih =>
      change 1 * f n i + 1/4 * f n (i+1) = _
      rw [ih i h, ih _ (by omega)]
      ring
  have pair (n : ℕ) : f n 2 = 32 ∧ f n 1 = 8*((n : ℝ)-t) := by
    induction n with
    | zero => norm_num [f,walk,polynomial]
    | succ n ih =>
      change 1*f n 2 + 1/4*f n 3 = 32 ∧ 1*f n 1 + 1/4*f n 2 = _
      rw [zero n 3 (by decide),ih.1,ih.2,Nat.cast_succ]
      constructor <;> ring
  induction m with
  | zero => norm_num [walk,polynomial]; ring
  | succ m ih =>
    rw [walk, ih, Nat.cast_succ]
    change 1 * _ + 1/4 * f m 1 = _
    rw [(pair m).2]
    ring

theorem polynomial_nonneg (hp : 4/5 ≤ p.d) (t m : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ walk p.d p.s (fun j => q * polynomial t j) m 0 := by
  apply thinning (by norm_num : (0:ℝ) < 1/4) p.spos.le
    (by unfold Anchor.s; linarith only [hp])
  intro n
  have e (i : ℕ) : walk 1 (1/4) (fun j => q * polynomial t j) n i =
      q * walk 1 (1/4) (polynomial t) n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [walk,walk,ih,ih]; ring
  rw [e,polynomial_identity]
  apply mul_nonneg hq
  rcases le_or_gt n t with h | h
  · have a : (n:ℝ) ≤ t := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) (by linarith)
  · have a : (t:ℝ)+1 ≤ n := by exact_mod_cast (show t+1 ≤ n from h)
    exact mul_nonneg (by linarith) (by linarith)

private theorem shift (p : Anchor) (f : ℕ → ℝ) (m i : ℕ) :
    walk p.d p.s (fun j => f (j+1)) m i = walk p.d p.s f m (i+1) := by
  induction m generalizing i <;> simp only [walk, *]

/-- The first fixed padding colour either terminates the search or is
never found. There is no per-site boundary loss, even at the empty suffix. -/
theorem seek_padded (a : Bool) (F : ℕ → Word → ℝ)
    (h : ∀ y n, 0 ≤ walk p.d p.s (fun i => F i y) n 0) (r : ℕ) (x : Word) :
    0 ≤ mean p x (fun y => seek a F 0 (y ++ List.replicate r false)) := by
  let pad := List.replicate r false
  let f := fun (y : Word) i => seek a F i (y ++ pad)
  suffices ∀ n, 0 ≤ mean p x (fun y => walk p.d p.s (f y) n 0) from this 0
  induction x with
  | nil =>
    intro n
    rw [mean_nil]
    have miss (k i : ℕ) : seek true F i (List.replicate k false) = 0 := by
      induction k generalizing i <;> simp [seek,List.replicate_succ, *]
    have zero (m i : ℕ) : walk p.d p.s (fun _ => 0) m i = 0 := by
      induction m generalizing i <;> simp [walk, *]
    cases a
    · cases r with
      | zero => simpa only [f,pad,List.nil_append,List.replicate_zero,seek] using (zero n 0).ge
      | succ r =>
        simpa only [f,pad,List.nil_append,List.replicate_succ,seek,ite_true]
          using h (List.replicate r false) n
    · simp only [f,pad,List.nil_append,miss,zero,le_refl]
  | cons b x ih =>
    intro n
    rw [mean_cons]
    by_cases e : b = a
    · apply add_nonneg (mul_nonneg p.pos.le (ih n))
      apply mul_nonneg p.spos.le
      apply (expect_const (traceLaw p x) (0:ℝ)).symm.trans_le
      apply expect_mono
      intro y
      simpa only [f,List.cons_append,seek,ite_eq_left e] using h (y.val ++ pad) n
    · have eq (y : Word) : f (b::y) = fun i => f y (i+1) := by
        funext i
        simp only [f,List.cons_append,seek,ite_eq_right e]
      simpa only [eq,shift,mean,walk,expect_add,expect_mul] using ih (n+1)

end Exterior

variable {I W : Type*} {A : TailWindow I W} {ψ : I → Bool → ℝ}
  {E : W → Bool → I → ℝ} {θ B K L : ℝ} {m : ℕ} {v G : Word → ℝ}

def Exterior (p : Anchor) (A : TailWindow I W) (E : W → Bool → I → ℝ) : Prop :=
  ∀ w b x, 0 ≤ see p A.obs x (E w b)

structure Panel (W : Type*) where
  pad : ℕ
  amount : W → Bool → Bool → Word → ℝ
  root : W → Bool → Bool → Word → ℕ
  nonneg : ∀ w b a y, 0 ≤ amount w b a y

def Panel.price (P : Panel W) (w : W) (b a : Bool) (y : Word) :=
  PhysicalGap.seek a (fun i z => P.amount w b a z * polynomial (P.root w b a z) i) 0
    (y ++ List.replicate P.pad false)

theorem Panel.exterior (P : Panel W) (hp : 4/5 ≤ p.d)
    (eq : ∀ w b y, E w b (A.obs.read y) = P.price w b false y + P.price w b true y) :
    Exterior p A E := by
  intro w b x
  have pos (a : Bool) : 0 ≤ mean p x (P.price w b a) :=
    seek_padded a _ (fun y n => polynomial_nonneg hp _ n (P.nonneg w b a y)) _ _
  simp only [see,mean,eq,expect_add]
  exact add_nonneg (pos false) (pos true)

def charge (p : Anchor) (A : TailWindow I W) (ψ : I → Bool → ℝ) (w : W) (b : Bool) (i : I) :=
  localCost p A.obs A.q (A.r w b) b i - p.s * ψ i b

def Rows (p : Anchor) (A : TailWindow I W) (ψ : I → Bool → ℝ)
    (E : W → Bool → I → ℝ) (θ : ℝ) : Prop :=
  ∀ w b i, adj p A.obs (A.raw w) (charge p A ψ w b) i +
    adj p A.obs (A.exitWord w b) (A.v (A.next w b)) i - A.v w i + E w b i ≤ θ

def energy (A : TailWindow I W) (ψ : I → Bool → ℝ) (m : ℕ) (u : Word) (b : Bool) :=
  (ψ (A.obs.read u) b + ψ (A.obs.read (advance m b u).reverse) ((b::u).reverse.headD false))/2

def term (A : TailWindow I W) (ψ : I → Bool → ℝ) (m : ℕ) (v G : Word → ℝ) (u : Word) (b : Bool) :=
  PhysicalGap.tilted A m v G u b * Real.exp (energy A ψ m u b)

structure Test (A : TailWindow I W) (ψ : I → Bool → ℝ) (m : ℕ) (L : ℝ)
    (v G : Word → ℝ) : Prop where
  window : localCode A m
  localEnergy : ∀ y : Word, ψ (A.obs.read y) = ψ (A.obs.read (y.take m))
  scale : 0 < L
  pos : ∀ u : Word, u.length = m → 0 < v u
  empty : G [] = 0
  memory : PhysicalGap.Local m G
  rows : ∀ u : Word, u.length = m →
    term A ψ m v G u false + term A ψ m v G u true ≤ L*v u

section Scaling

variable {c : ℝ} (hc : ∀ i b, ψ i b ≤ c)

private def scaled (A : TailWindow I W) (hc : ∀ i b, ψ i b ≤ c) : TailWindow I W :=
  { A with q := fun i => {
      prob := fun b => (A.q i).prob b * Real.exp (ψ i b - c)
      pos := fun b => mul_pos ((A.q i).pos b) (Real.exp_pos _)
      kraft := by
        have le (b : Bool) := mul_le_of_le_one_right ((A.q i).pos b).le
          (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hc i b)))
        exact (add_le_add (le false) (le true)).trans (A.q i).kraft } }

private theorem scaled_cost (i : I) (b : Bool) :
    ((scaled A hc).q i).cost b = (A.q i).cost b - ψ i b + c := by
  simp only [scaled,BinaryCode.cost,Real.log_mul ((A.q i).pos b).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

private theorem scaled_edge (b : Bool) (u : Word) (hu : u.length = m) :
    edge (scaled A hc) m u b = edge A m u b * Real.exp (energy A ψ m u b - c) := by
  have split_word (x : Word) (h : x.length = m+1) :
      x.reverse = x.reverse.headD false :: (x.take m).reverse := by
    induction x using List.reverseRecOn with
    | nil => simp at h
    | append_singleton x a _ =>
      have e : x.length = m := by simpa using h
      rw [List.take_append_of_le_length e.ge,List.take_of_length_le e.le]
      simp
  have e : (b::u).reverse = (b::u).reverse.headD false :: (advance m b u).reverse :=
    split_word _ (by simp [hu])
  unfold edge
  rw [e,← Real.exp_add]
  apply congrArg Real.exp
  simp only [cost,outputCost,energy,show (scaled A hc).obs = A.obs from rfl,scaled_cost]
  ring

theorem Test.markTest (t : Test A ψ m L v G) :
    PhysicalGap.MarkTest (scaled A hc) m (L * Real.exp (-c)) v G := by
  refine ⟨?_,mul_pos t.scale (Real.exp_pos _),t.pos,t.empty,t.memory,?_⟩
  · intro y
    have ext {x z : BinaryCode} (eq : x.prob = z.prob) : x = z := by
      cases x; cases z; congr
    apply ext
    change (fun b => (A.q (A.obs.read y)).prob b * Real.exp (ψ (A.obs.read y) b - c)) =
      fun b => (A.q (A.obs.read (y.take m))).prob b * Real.exp (ψ (A.obs.read (y.take m)) b - c)
    rw [t.window y,t.localEnergy y]
  · intro u hu
    have e (b : Bool) : PhysicalGap.tilted (scaled A hc) m v G u b =
        term A ψ m v G u b * Real.exp (-c) := by
      rw [term,PhysicalGap.tilted,PhysicalGap.tilted,scaled_edge hc b u hu,sub_eq_add_neg,
        Real.exp_add]
      ring
    rw [e,e,← add_mul,mul_right_comm L]
    exact mul_le_mul_of_nonneg_right (t.rows u hu) (Real.exp_pos _).le

private theorem adj_shift (p : Anchor) (o : Observer I) (x : Word) (f : I → ℝ) (a : ℝ) :
    adj p o x (fun i => f i + a) = fun i => adj p o x f i + a := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih =>
    have e : operator p o b (fun i => f i + a) = fun i => operator p o b f i + a := by
      funext i
      unfold operator Anchor.s
      ring
    rw [adj,e,ih,adj]

private def Averaged (p : Anchor) (A : TailWindow I W) (θ : ℝ) : Prop :=
  ∀ w b x, see p A.obs x (adj p A.obs (A.raw w) (localCost p A.obs A.q (A.r w b) b)) +
    see p A.obs x (adj p A.obs (A.exitWord w b) (A.v (A.next w b))) -
    see p A.obs x (A.v w) ≤ θ

private theorem averaged (rows : Rows p A ψ E θ) (ext : Exterior p A E) :
    Averaged p (scaled A hc) (θ + p.s*c) := by
  intro w b x
  have e : localCost p A.obs (scaled A hc).q (A.r w b) b =
      fun i => charge p A ψ w b i + p.s*c := by
    funext i
    simp only [charge,localCost,scaled_cost]
    ring
  have a := (expect_mono (traceLaw p x) (fun y => rows w b (A.obs.read y.val))).trans_eq
    (expect_const _ _)
  have g := ext w b x
  change see p A.obs x (adj p A.obs (A.raw w) (localCost p A.obs (scaled A hc).q (A.r w b) b)) +
    see p A.obs x (adj p A.obs (A.exitWord w b) (A.v (A.next w b))) -
    see p A.obs x (A.v w) ≤ _
  rw [e,adj_shift]
  simp only [see,mean,expect_add,expect_sub,expect_const] at a g ⊢
  linarith only [a,g]

end Scaling

private theorem see_append (p : Anchor) (o : Observer I) (w x : Word) (f : I → ℝ) :
    see p o (w ++ x) f = see p o x (adj p o w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => rw [List.cons_append,see_cons,ih,adj]

private theorem word_bound (h : Averaged p A θ) (rad : ∀ w i, |A.v w i| ≤ B) (x : Word) :
    scoreAt p A.obs A.q x ≤ x.length * θ + 2*B := by
  have inv (y : Word) : ∃ (w : W) (u : Word),
      (∀ f, see p A.obs y f = see p A.obs (A.raw w ++ u) f) ∧
      scoreAt p A.obs A.q y + see p A.obs u (A.v w) ≤ y.length * θ + B := by
    induction y with
    | nil =>
      refine ⟨A.init,[],fun f => ?_,?_⟩
      · rw [A.init_word,List.append_nil]
        generalize A.initLen = n
        induction n generalizing f with
        | zero => rfl
        | succ n ih =>
          rw [List.replicate_succ,see_cons,← ih]
          exact see_peel p A.obs [] f
      · have hz : scoreAt p A.obs A.q [] ≤ 0 := by
          simpa [scoreAt,mean_nil,outputCost] using (traceLaw p []).entropy_nonneg
        simpa only [see_nil,List.length_nil,Nat.cast_zero,zero_mul] using
          add_le_add hz (abs_le.mp (rad A.init A.obs.pad)).2
    | cons b y ih =>
      obtain ⟨w,u,eq,hy⟩ := ih
      refine ⟨A.next w b,A.exitWord w b ++ u,fun f => ?_,?_⟩
      · rw [see_cons,eq,← see_cons,← List.cons_append,A.closure,List.append_assoc]
      · have hs := score_cons p A.obs A.q b y (A.r w b)
        rw [eq,see_append] at hs
        rw [see_append,List.length_cons,Nat.cast_succ]
        linarith only [hs,hy,h w b u]
  obtain ⟨w,u,_,hu⟩ := inv x
  have lo : -B ≤ see p A.obs u (A.v w) :=
    (expect_const (traceLaw p u) (-B)).symm.trans_le
      (expect_mono _ fun y => (abs_le.mp (rad w (A.obs.read y.val))).1)
  linarith only [hu,lo]

private theorem tilted_ambient (t : PhysicalGap.MarkTest A m L v G) (h : Averaged p A θ)
    (rad : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G) :
    ∃ D, AmbientEnvelope p (θ + p.s*Real.log L) D := by
  obtain ⟨C,up⟩ := bounded_of_local t.window L v
  let f := fun y => price A m L v y - G y
  refine ⟨B+(C+K)/2,?_⟩
  intro n
  refine ⟨wordLaw f n,wordLaw_pos _ _,fun x => ?_⟩
  rw [wordLaw_div]
  simp only [thinOutput,expect,Law.map_expectation,
    Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
  change mean p x.val f - (traceLaw p x.val).entropy + Real.log (partition (weight f) n) ≤ _
  have a := word_bound h rad x.val
  have b := word_bound h rad x.val.reverse
  rw [scoreAt,Reverse.reverse_mean,Reverse.reverse_entropy,List.length_reverse] at b
  have e := expect_mono (traceLaw p x.val) (fun y => up y.val)
  have z := Real.log_le_log (part_pos f n) (t.partition_bound n)
  have g := credit x.val
  have l := Reverse.length_mean p x.val
  simp only [scoreAt,mean,f,Reverse.symmetric,cost,expect_add,expect_mul,expect_sub,expect_const]
    at a b e l g ⊢
  linarith only [a,b,e,g,z,congrArg (Real.log L * ·) l]

variable [Fintype I]

/-- The arbitrary common log shift cancels between the two clocks. The
original energy need not satisfy a Kraft inequality in either direction. -/
theorem Test.ambient (t : Test A ψ m L v G) (rows : Rows p A ψ E θ) (ext : Exterior p A E)
    (rad : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G) :
    ∃ D, AmbientEnvelope p (θ + p.s*Real.log L) D := by
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image (fun z : I × Bool => ψ z.1 z.2)
    ⟨(A.obs.pad,false),Finset.mem_univ _⟩
  let c := ψ z.1 z.2
  have hc : ∀ i b, ψ i b ≤ c := fun i b => hz (i,b) (Finset.mem_univ _)
  have ha := tilted_ambient (t.markTest hc) (averaged hc rows ext) rad credit
  rwa [Real.log_mul t.scale.ne' (Real.exp_pos _).ne',Real.log_exp,
    show θ + p.s*c + p.s*(Real.log L + -c) = θ + p.s*Real.log L by ring] at ha

theorem Test.all_d (t : Test A ψ m L v G) (rows : Rows p A ψ E θ) (ext : Exterior p A E)
    (rad : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G)
    {β : ℝ} (ht : θ ≤ p.s*β*Real.log 2) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper p.d (β + Real.log L / Real.log 2) d := by
  obtain ⟨_,env⟩ := t.ambient rows ext rad credit
  apply DeletionCapacity.Upper.all_d env _ d hd hd1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_add,add_mul,mul_assoc p.s (Real.log L / _),div_mul_cancel₀ _ h2.ne']
  exact add_le_add_left ht _

theorem quadratic_capacity (t : Test A ψ m L v G) (rows : Rows p A ψ E θ)
    (P : Panel W) (hp : 4/5 ≤ p.d)
    (eq : ∀ w b y, E w b (A.obs.read y) = P.price w b false y + P.price w b true y)
    (rad : ∀ w i, |A.v w i| ≤ B) (credit : ∀ x, -K ≤ mean p x G)
    {β : ℝ} (ht : θ ≤ p.s*β*Real.log 2) (d : ℝ) (hd : p.d ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (p.pos.le.trans hd) hd1 ≤ (1-d)*(β + Real.log L / Real.log 2) := by
  simpa only [upper,ite_eq_right (not_lt.mpr hd)] using
    t.all_d rows (P.exterior hp eq) rad credit ht d (p.pos.trans_le hd) hd1

end
end DeletionCapacity.Upper.SignedConverse
