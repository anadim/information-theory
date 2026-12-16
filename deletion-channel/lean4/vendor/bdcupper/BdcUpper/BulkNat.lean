import BdcUpper.FastTrace

/-! Arbitrary-width base-B lanes. A weighted prepend is one addition and two
scalar products on packed naturals after duplicating the selected half. -/
namespace BdcUpper.Bulk

def enc (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => enc b n f + b^n*f n

def digit (b x i : Nat) := x / b^i % b

theorem enc_split (b n m : Nat) (f : Nat → Nat) :
    enc b (n+m) f = enc b n f + b^n*enc b m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    change enc b (n+m) f + b^(n+m)*f (n+m) = enc b n f + b^n*(_ + b^m*f (n+m))
    rw [ih, pow_add]; ring

theorem enc_lt (b n : Nat) (_hb : 0 < b) (f : Nat → Nat) (h : ∀ i < n, f i < b) :
    enc b n f < b^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have z := h n (Nat.lt_succ_self _)
    rw [enc, pow_succ]
    calc
      _ < b^n + b^n*f n := Nat.add_lt_add_right a _
      _ = b^n*(f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ z

theorem enc_low (b n m : Nat) (hb : 0 < b) (f : Nat → Nat) (h : ∀ i < n, f i < b) :
    enc b (n+m) f % b^n = enc b n f := by
  rw [enc_split]
  simpa using Nat.mod_eq_of_lt (enc_lt b n hb f h)

theorem enc_high (b n m : Nat) (hb : 0 < b) (f : Nat → Nat) (h : ∀ i < n, f i < b) :
    enc b (n+m) f / b^n = enc b m (fun i => f (n+i)) := by
  rw [enc_split, Nat.add_mul_div_left _ _ (pow_pos hb _),
    Nat.div_eq_of_lt (enc_lt b n hb f h), Nat.zero_add]

theorem digit_enc (b n : Nat) (hb : 0 < b) (f : Nat → Nat) (h : ∀ i < n, f i < b)
    (i : Nat) (hi : i < n) : digit b (enc b n f) i = f i := by
  let m := n-(i+1)
  have hn : n = (i+1)+m := by dsimp [m]; omega
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, hn,
    enc_low b (i+1) m hb f (fun j hj => h j (by omega)), enc,
    Nat.add_mul_div_left _ _ (pow_pos hb _),
    Nat.div_eq_of_lt (enc_lt b i hb f fun j hj => h j (by omega)), Nat.zero_add]

theorem enc_digits (b n x : Nat) : enc b n (digit b x) = x % b^n := by
  induction n with
  | zero => simp [enc, Nat.mod_one]
  | succ n ih => rw [enc, ih, Nat.mod_pow_succ]; rfl

theorem enc_linear (b n p u : Nat) (f g : Nat → Nat) :
    enc b n (fun i => p*f i+u*g i) = p*enc b n f+u*enc b n g := by
  induction n with
  | zero => simp [enc]
  | succ n ih => simp only [enc]; rw [ih]; ring

def dup (b : Nat) : Nat → Nat → Nat
  | 0,x => (1+b)*(x%b)
  | k+1,x =>
    let r := b^(2^k)
    dup b k (x%r) + r^2*dup b k (x/r)

theorem dup_enc (b k : Nat) (hb : 0 < b) (f : Nat → Nat) (h : ∀ i < 2^k, f i < b) :
    dup b k (enc b (2^k) f) = enc b (2*(2^k)) (fun i => f (i/2)) := by
  induction k generalizing f with
  | zero =>
    have hf : f 0 < b := h 0 (by decide)
    simp [dup, enc, Nat.mod_eq_of_lt hf]
    ring
  | succ k ih =>
    let H := 2^k
    have e : 2^(k+1) = H+H := by dsimp [H]; rw [pow_succ]; omega
    have h₀ (i : Nat) (hi : i < H) : f i < b := h i (by rw [e]; omega)
    have h₁ (i : Nat) (hi : i < H) : f (H+i) < b := h (H+i) (by rw [e]; omega)
    rw [dup, e]
    change dup b k (enc b (H+H) f % b^H) + (b^H)^2*dup b k (enc b (H+H) f / b^H) = _
    rw [enc_low b H H hb f h₀, enc_high b H H hb f h₀,
      ih f h₀, ih (fun i => f (H+i)) h₁]
    change enc b (2*H) (fun i => f (i/2)) + (b^H)^2*enc b (2*H) (fun i => f (H+i/2)) = _
    rw [show 2*(H+H) = 2*H + 2*H by omega, enc_split b (2*H) (2*H),
      ← pow_mul, Nat.mul_comm H 2]
    congr 2
    apply congrArg (enc b (2*H))
    funext j
    congr 1
    omega

def rawStep (p u H : Nat) (a : Bool) (f : Nat → Nat) (i : Nat) :=
  p*f i + u*f ((if a then H else 0)+i/2)

def packStep (b k p u : Nat) (a : Bool) (x : Nat) :=
  let r := b^(2^k)
  p*x + u*dup b k (if a then x/r else x%r)

theorem step_enc (b k p u : Nat) (hb : 0 < b) (a : Bool) (f : Nat → Nat)
    (h : ∀ i < 2*(2^k), f i < b) :
    packStep b k p u a (enc b (2*(2^k)) f) = enc b (2*(2^k)) (rawStep p u (2^k) a f) := by
  let H := 2^k
  have h₀ (i : Nat) (hi : i<H) : f i < b := h i (by change i < 2*H; omega)
  have h₁ (i : Nat) (hi : i<H) : f (H+i) < b := h _ (by change H+i < 2*H; omega)
  unfold packStep rawStep
  rw [enc_linear]
  cases a with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    change _ + u*dup b k (enc b (2*H) f % b^H) = _
    rw [show 2*H = H+H by omega, enc_low b H H hb f h₀, dup_enc b k hb f h₀]
    simp only [two_mul, H]
  | true =>
    simp only [ite_true]
    change _ + u*dup b k (enc b (2*H) f / b^H) = _
    rw [show 2*H = H+H by omega, enc_high b H H hb f h₀, dup_enc b k hb _ h₁]
    simp only [two_mul, H]

def forwards (p u H : Nat) : List Bool → (Nat → Nat) → Nat → Nat
  | [],f => f
  | a::w,f => forwards p u H w (rawStep p u H a f)

def calculate (b k p u : Nat) : List Bool → Nat → Nat
  | [],x => x
  | a::w,x => calculate b k p u w (packStep b k p u a x)

theorem action_bound (p u H M : Nat) (a : Bool) (f : Nat → Nat)
    (hf : ∀ i < 2*H, f i ≤ M) (i : Nat) (hi : i < 2*H) :
    rawStep p u H a f i ≤ (p+u)*M := by
  have ht : (if a then H else 0)+i/2 < 2*H := by cases a <;> simp <;> omega
  simpa only [rawStep, add_mul] using Nat.add_le_add (Nat.mul_le_mul_left p (hf _ hi))
    (Nat.mul_le_mul_left u (hf _ ht))

theorem calc_enc (b k p u M : Nat) (hb : 0 < b) (hd : 0 < p+u) (w : List Bool)
    (f : Nat → Nat) (hf : ∀ i < 2*(2^k), f i ≤ M) (fit : (p+u)^w.length*M < b) :
    calculate b k p u w (enc b (2*(2^k)) f) = enc b (2*(2^k)) (forwards p u (2^k) w f) ∧
      ∀ i < 2*(2^k), forwards p u (2^k) w f i ≤ (p+u)^w.length*M := by
  induction w generalizing M f with
  | nil => simpa [calculate, forwards] using hf
  | cons a w ih =>
    have hM : M < b := (Nat.le_mul_of_pos_left M (pow_pos hd _)).trans_lt fit
    have r := ih ((p+u)*M) (rawStep p u (2^k) a f) (action_bound p u _ M a f hf)
      (by simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using fit)
    rw [calculate, forwards, step_enc b k p u hb a f (fun i h => (hf i h).trans_lt hM)]
    simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using r

end BdcUpper.Bulk
