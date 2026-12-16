import Marton.Signal

/-! Memoryless products and the directional broadcast converse. -/

noncomputable section
open Finset
namespace Marton.Sig
variable {Ω X : Type} [Fintype Ω] {n : ℕ}

def word : {m : ℕ} → (Fin m → Sig Ω) → Sig Ω
  | 0, _ => nil Ω
  | _ + 1, Y => Y 0 ⋈ word (Fin.tail Y)

def bank (Y : Fin n → Sig Ω) (p : Dist Ω) := ∑ i, (Y i).I p

def side : {m : ℕ} → (Fin m → Sig Ω) → (Fin m → Sig Ω) → Sig Ω → Fin m → Sig Ω
  | 0, _, _, _ => Fin.elim0
  | _ + 1, Y, Z, M =>
    Fin.cons (M ⋈ word (Fin.tail Z)) (side (Fin.tail Y) (Fin.tail Z) (M ⋈ Y 0))

def residual (S Y : Fin n → Sig Ω) (p : Dist Ω) := ∑ i, (S i).av (Y i).I p

theorem av_sum (A : Sig Ω) (f : Fin n → Dist Ω → ℝ) (p : Dist Ω) :
    A.av (fun q => ∑ i, f i q) p = ∑ i, A.av (f i) p :=
  Dist.E_sum _ (fun i o => f i (A.post p o))

theorem av_chain (A B C : Sig Ω) (p : Dist Ω) :
    A.av (B ⋈ C).I p = A.av B.I p + A.av (B.av C.I) p := by
  rw [show (B ⋈ C).I = fun q => B.I q + B.av C.I q from funext (chain _ _), av_add]

theorem av_nil_I (A : Sig Ω) (p : Dist Ω) : A.av (nil Ω).I p = 0 := by
  rw [show (nil Ω).I = fun _ => 0 from funext nil_I, av_const]

theorem av_cor (A B C : Sig Ω) (p : Dist Ω) :
    A.av (B.cor C) p = A.av B.I p - A.av (C.av B.I) p := av_sub _ _ _ _

theorem bank_succ (Y : Fin (n+1) → Sig Ω) (p : Dist Ω) :
    bank Y p = (Y 0).I p + bank (Fin.tail Y) p := Fin.sum_univ_succ _

theorem word_le (Y : Fin n → Sig Ω) (p : Dist Ω) : (word Y).I p ≤ bank Y p := by
  induction n generalizing p with
  | zero => simp [word, bank]
  | succ n ih =>
    rw [word, chain, bank_succ]
    exact add_le_add le_rfl ((av_I_le _ _ p).trans (ih _ p))

theorem av_bank (A : Sig Ω) (Y : Fin n → Sig Ω) (p : Dist Ω) :
    A.av (bank Y) p = ∑ i, A.av (Y i).I p := A.av_sum (fun i => (Y i).I) p

theorem av_bank_le (A : Sig Ω) (Y : Fin n → Sig Ω) (p : Dist Ω) :
    A.av (bank Y) p ≤ bank Y p := by
  rw [av_bank]; exact sum_le_sum fun i _ => av_I_le _ _ p

theorem low_cut (Y : Fin n → Sig Ω) (M : Sig Ω) (p : Dist Ω) :
    M.cor (word Y) p ≤ bank Y p := by
  rw [cor_comm]; exact (cor_le _ _ _).trans (word_le _ _)

theorem side_succ (Y Z V : Fin (n+1) → Sig Ω) (M : Sig Ω) (p : Dist Ω) :
    residual (side Y Z M) V p =
      M.av ((word (Fin.tail Z)).av (V 0).I) p +
        residual (side (Fin.tail Y) (Fin.tail Z) (M ⋈ Y 0)) (Fin.tail V) p := by
  rw [residual, Fin.sum_univ_succ]
  simp only [side, Fin.cons_zero, Fin.cons_succ, prod_av]
  rfl

theorem side_le (Y Z : Fin n → Sig Ω) (M : Sig Ω) (p : Dist Ω) :
    residual (side Y Z M) Y p ≤ M.av (word Y).I p := by
  induction n generalizing M with
  | zero => simp [residual, word, av_nil_I]
  | succ n ih =>
    rw [side_succ, word, av_chain, ← prod_av M (Y 0)]
    exact add_le_add (av_av_le' _ _ _ _) (ih _ _ _)

theorem telescope (Y Z : Fin n → Sig Ω) (M : Sig Ω) (p : Dist Ω) :
    residual (side Y Z M) Z p - residual (side Y Z M) Y p =
      M.av (word Z).I p - M.av (word Y).I p := by
  induction n generalizing M with
  | zero => simp [residual, word]
  | succ n ih =>
    rw [side_succ, side_succ, word, word, av_chain, av_chain]
    have h := ih (Fin.tail Y) (Fin.tail Z) (M ⋈ Y 0)
    rw [prod_av, prod_av] at h
    have swap (B C : Sig Ω) :
        M.av B.I p + M.av (B.av C.I) p = M.av C.I p + M.av (C.av B.I) p := by
      rw [← av_chain, ← av_chain, funext (prod_I_comm B C)]
    linarith [swap (word (Fin.tail Z)) (Y 0), swap (word (Fin.tail Z)) (Z 0)]

theorem cond_cut (M G B : Sig Ω) (p : Dist Ω) :
    M.cor B p - M.cor G p ≤ G.av B.I p := by
  have h := G.av_mono (fun q => (cor_comm M B q).le.trans (cor_le B M q)) p
  rw [av_cor] at h
  unfold cor; linarith [av_av_le G B M p]

theorem leak (M N G : Sig Ω) (p : Dist Ω) (hi : M.cor N p = 0) :
    M.cor G p + N.cor G p ≤ (M ⋈ N).cor G p := by
  rw [cor_comm M N] at hi
  unfold cor at *
  rw [chain, av_chain]
  linarith [av_av_le' G M N p]

theorem cond_pair (M N G A B : Sig Ω) (p : Dist Ω) (hi : M.cor N p = 0) :
    M.cor A p + N.cor B p - (M ⋈ N).cor G p ≤
      G.av A.I p + G.av (M.av B.I) p - G.av (M.av A.I) p := by
  rw [cor_comm M N] at hi
  have h := G.av_mono (fun q => (cor_comm M A q).le) p
  have k := cond_cut N (G ⋈ M) B p
  rw [av_cor, av_cor] at h
  unfold cor at *
  rw [chain, av_chain]
  simp only [prod_av] at k
  linarith [av_av_le G A M p]

theorem direction (Y Z : Fin n → Sig Ω) (M N G : Sig Ω) (p : Dist Ω)
    (hi : M.cor N p = 0) :
    M.cor (word Y) p + N.cor (word Z) p - (M ⋈ N).cor G p ≤
      G.av (bank Y) p + G.av (residual (side Y Z M) Z) p -
        G.av (residual (side Y Z M) Y) p := by
  have h := G.av_mono (word_le Y) p
  have e := congrArg (fun f => G.av f p) (funext (telescope Y Z M))
  rw [av_sub, av_sub] at e
  linarith [cond_pair M N G (word Y) (word Z) p hi]

theorem dir_plain (Y Z : Fin n → Sig Ω) (M N : Sig Ω) (p : Dist Ω)
    (hi : M.cor N p = 0) :
    M.cor (word Y) p + N.cor (word Z) p ≤
      bank Y p + residual (side Y Z M) Z p - residual (side Y Z M) Y p := by
  simpa [cor] using direction Y Z M N (nil Ω) p hi

theorem side_individual (Y Z : Fin n → Sig Ω) (M : Sig Ω) (p : Dist Ω) :
    M.cor (word Y) p ≤ bank Y p - residual (side Y Z M) Y p := by
  rw [cor_comm, cor]
  exact sub_le_sub (word_le _ _) (side_le _ _ _ _)

end Marton.Sig
