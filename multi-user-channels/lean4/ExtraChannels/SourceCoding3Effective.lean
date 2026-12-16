module

public import ExtraChannels.SourceCoding3FA
public import ExtraChannels.SourceCoding3Encoding

/-! # Compiling a subgroup test to an explicit table and integer benchmark -/

@[expose] public section
noncomputable section
namespace ExtraChannels.SC3.FA

open Primrec Book Printing
open SubgroupTestValue (SubgroupTestData)

set_option synthInstance.maxSize 4096

theorem pr_test : Primrec test := Relay.Clock.primrec_test
theorem pr_gen : Primrec gen := K2.Catalogue.primrec_gen.comp pr_test
theorem pr_z : Primrec z := IC.Registry.primrec_challengeWidth.comp pr_test
theorem pr_reg : Primrec reg := IC.Registry.primrec_cardR.comp pr_test pr_z
theorem pr_w : Primrec w :=
  nat_mul.comp (const 4) (IC.Registry.primrec_cardLabel.comp pr_test pr_z)
theorem pr_aden : Primrec aden :=
  nat_mul.comp (nat_mul.comp (const 64) pr_gen) (IC.Registry.primrec_s.comp pr_test)
theorem pr_tden : Primrec tden := nat_mul.comp (nat_mul.comp (const 8) pr_w) pr_aden
theorem pr_rden : Primrec rden :=
  nat_mul.comp (const (2^64)) ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp pr_tden (const 2))
theorem pr_m : Primrec m := nat_mul.comp (succ.comp pr_w) pr_rden
theorem pr_J : Primrec J := nat_mul.comp (const 64) pr_aden
theorem pr_zden : Primrec zden :=
  nat_mul.comp (nat_mul.comp (const 2) (nat_add.comp pr_m (nat_mul.comp (const 2) pr_w))) pr_aden
theorem pr_copies : Primrec copies :=
  nat_mul.comp (nat_add.comp pr_z pr_reg)
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp pr_zden (const 2))
theorem pr_u : Primrec u := nat_mul.comp pr_gen pr_copies

theorem pr_F : Primrec fun T => (gadget T).F :=
  nat_mul.comp pr_J (nat_add.comp (nat_mul.comp (const 4) pr_m) (nat_mul.comp (const 2) pr_w))

theorem pr_h : Primrec fun T => (gadget T).h := nat_mul.comp pr_J (nat_add.comp pr_m pr_w)

theorem pr_bench : Primrec fun T => (gadget T).bench :=
  nat_add.comp (nat_mul.comp pr_u
    (nat_add.comp (nat_add.comp (nat_mul.comp (const 2) pr_F) pr_h) (const 2))) pr_z

theorem pr_repairBits : Primrec fun T => (gadget T).repairBits :=
  nat_mul.comp pr_u (nat_add.comp pr_F (nat_mul.comp (const 2) pr_h))

theorem pr_tape : Primrec fun T => (tape (gadget T)).names := by
  simp only [tape, names_transport, names_vec, row, names_prod]
  exact pr_vectors (pr_prod (pr_vectors (pr_vectors (const _) (nat_mul.comp pr_J pr_m))
    (const 4)) (pr_vectors (const _) (nat_mul.comp pr_J pr_w))) pr_u

theorem pr_report : Primrec fun T => (report (gadget T)).names := by
  simp only [report, names_vec, names_transport, names_prod]
  exact pr_vectors (pr_prod (pr_vectors (const _) (nat_mul.comp pr_J pr_m))
    (pr_vectors (const _) (nat_mul.comp pr_J pr_w))) pr_u

theorem pr_sel : Primrec fun T => (sel (gadget T)).names := by
  simp only [sel, names_vec]
  exact pr_vectors (const _) pr_u

theorem pr_query : Primrec fun T => (query (gadget T)).names := by
  simp only [query, names_prod, names_fin]
  exact pr_prod pr_sel (list_range.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) pr_z))

theorem pr_ticket : Primrec fun T => (ticket (gadget T)).names := by
  simp only [ticket, names_prod]
  exact pr_prod (pr_prod pr_tape (pr_prod pr_tape pr_tape)) pr_query

theorem pr_output : Primrec fun T => (output (gadget T)).names := by
  simp only [output, names_prod, names_fin]
  exact pr_prod pr_query (pr_prod (list_range.comp pr_reg) (pr_prod pr_sel
    (pr_prod pr_tape (pr_prod pr_report pr_report))))

def number (T : SubgroupTestData) (v a : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  IC.Registry.rawLabel (test T) (z T) v a (i / copies T) b + 1

theorem pr_number {V : Type} [Primcodable V] {T : V → SubgroupTestData} {v a : V → ℕ}
    (hT : Primrec T) (hv : Primrec v) (ha : Primrec a) (b : Bool) :
    Primrec₂ fun p => number (T p) (v p) (a p) b :=
  (succ.comp (IC.Registry.primrec_rawLabel b (pr_test.comp (hT.comp fst))
    (pr_z.comp (hT.comp fst)) (hv.comp fst) (ha.comp fst)
    (nat_div.comp snd (pr_copies.comp (hT.comp fst))))).to₂

def fields (j : ℕ) (l : ℕ → ℕ → Bool → ℕ → ℕ) (x : U) (o : Y) : Y :=
  (x.2, o.2.1, o.2.2.1, aligned xorRow x.1.2.1 x.1.2.2,
   rawRead j (l x.2.2 o.2.1 false) x.2.1 x.1.1,
   rawRead j (l x.2.2 o.2.1 true) o.2.2.1 x.1.2.2)

def expected (T : SubgroupTestData) := fields (J T) (number T)

theorem pr_expected : Primrec fun p : SubgroupTestData × U × Y => expected p.1 p.2.1 p.2.2 := by
  let A := SubgroupTestData × U × Y
  have hT : Primrec (fun p : A => p.1) := fst
  have hx : Primrec (fun p : A => p.2.1) := fst.comp snd
  have ho : Primrec (fun p : A => p.2.2) := snd.comp snd
  have hq := snd.comp hx
  have ha := fst.comp (snd.comp ho)
  have hr := fst.comp (snd.comp (snd.comp ho))
  have hw := snd.comp (snd.comp (fst.comp hx))
  have hl := pr_number hT (snd.comp hq) ha
  have hp := pr_zip (fst.comp (snd.comp (fst.comp hx))) hw pr_xorRow
  have hpos := pr_read (pr_J.comp hT) (hl false) (fst.comp hq) (fst.comp (fst.comp hx))
  have hneg := pr_read (pr_J.comp hT) (hl true) hr hw
  exact hq.pair (ha.pair (hr.pair (hp.pair (hpos.pair hneg))))

theorem fields_eq (G : Gadget) (l : ℕ → ℕ → Bool → ℕ → ℕ)
    (hl : ∀ (v : IC.Registry.Challenge G.z) (a : Fin G.r) (b : Bool) (i : Fin G.u),
      l v.val a.val b i.val = G.label v a b i) (x : G.Ticket) (o : G.Output) :
    fields G.J l ((ticket G).name x) ((output G).name o) =
    (output G).name (x.2,o.2.1,o.2.2.1,G.answer x.1.1 x.1.2.1 x.1.2.2 x.2 o.2.1 o.2.2.1) := by
  have hp := name_read G _ _ x.2.1 x.1.1 (hl x.2.2 o.2.1 false)
  have hn := name_read G _ _ o.2.2.1 x.1.2.2 (hl x.2.2 o.2.1 true)
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext (name_mask G x.1.2.1 x.1.2.2) (Prod.ext hp hn))))

variable (T : SubgroupTestData)

theorem expected_eq (x : (gadget T).Ticket) (o : (gadget T).Output) :
    expected T ((ticket (gadget T)).name x) ((output (gadget T)).name o) =
    (output (gadget T)).name (x.2, o.2.1, o.2.2.1,
      (gadget T).answer x.1.1 x.1.2.1 x.1.2.2 x.2 o.2.1 o.2.2.1) :=
  fields_eq (gadget T) (number T) (fun _ _ _ _ => rfl) x o

def table (k : ℕ) : DistSource3.Raw :=
  rows k (ticket (gadget T)).names (output (gadget T)).names (expected T)

private theorem pr_rows₂ {V : Type} [Primcodable V] {xs : V → List U} {ys : V → List Y}
    {correct : V → U → Y → Y} (hx : Primrec xs) (hy : Primrec ys)
    (hc : Primrec fun p : V × U × Y => correct p.1 p.2.1 p.2.2) :
    Primrec₂ fun v k => rows k (xs v) (ys v) (correct v) := by
  have h : Primrec (fun p : (V × ℕ) × U × Y => (p.1.1,p.2)) := (fst.comp fst).pair snd
  exact (pr_rows_of (V := V × ℕ) snd (hx.comp fst) (hy.comp fst)
    (correct := fun p => correct p.1) (hc.comp h)).to₂

theorem pr_table₂ : Primrec₂ table :=
  pr_rows₂ (correct := expected) pr_ticket pr_output pr_expected

theorem pr_table (k : ℕ) : Primrec fun t => table t k :=
  pr_table₂.comp .id (const k)

theorem presents_table (k : ℕ) : ((gadget T).source.group k).Presents (table T k) := by
  refine presents (gadget T) k (expected T) fun x y => ?_
  rw [expected_eq, (output (gadget T)).inj.eq_iff]
  constructor
  · intro h
    exact ⟨(congrArg Prod.fst h).symm,(congrArg (fun p => p.2.2.2) h).symm⟩
  · rintro ⟨hq,ha⟩
    exact Prod.ext hq.symm (Prod.ext rfl (Prod.ext rfl ha.symm))

#print axioms pr_bench
#print axioms pr_repairBits
#print axioms pr_table₂
#print axioms pr_table
#print axioms presents_table

end ExtraChannels.SC3.FA
end
