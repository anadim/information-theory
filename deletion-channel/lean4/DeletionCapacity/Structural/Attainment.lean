import DeletionCapacity.Structural.StationaryInformation

/-! # Stationary attainment by limits of uniform phases -/

namespace DeletionCapacity.Structural.Information

open BDCFormal Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] {N m : ℕ}

theorem entropy_tendsto {P : ℕ → Law α} {Q : Law α}
    (h : ∀ x, Tendsto (fun j => (P j).mass x) atTop (𝓝 (Q.mass x))) :
    Tendsto (fun j => (P j).entropy) atTop (𝓝 Q.entropy) := by
  simp only [Law.entropy_eq_negMulLog]
  exact tendsto_finsetSum _ fun x _ => Real.continuous_negMulLog.continuousAt.tendsto.comp (h x)

theorem information_tendsto (W : α → Law β) {P : ℕ → Law α} {Q : Law α}
    (h : ∀ x, Tendsto (fun j => (P j).mass x) atTop (𝓝 (Q.mass x))) :
    Tendsto (fun j => mutualInformation (P j) W) atTop (𝓝 (mutualInformation Q W)) := by
  apply Tendsto.sub
  · apply entropy_tendsto
    intro y
    exact tendsto_finsetSum _ fun x _ => (h x).mul_const ((W x).mass y)
  · exact tendsto_finsetSum _ fun x _ => (h x).mul_const ((W x).entropy)

private def table (P : (n : ℕ) → Law (BitWord n)) (w : Word) := (P w.length).mass (listWord w)

private theorem table_fn (P : (n : ℕ) → Law (BitWord n)) (x : BitWord m) :
    table P (List.ofFn x) = (P m).mass x := by
  suffices ∀ w : Word, w = List.ofFn x → table P w = (P m).mass x from this _ rfl
  intro w hw
  have he : w.length = m := by simp [hw]
  subst m
  have e : listWord w = x := List.ofFn_injective ((List.ofFn_get w).trans hw)
  rw [table, e]

private theorem table_right (P : (n : ℕ) → Law (BitWord n)) (x : BitWord m) :
    table P (List.ofFn x ++ [false]) + table P (List.ofFn x ++ [true]) =
    ((P (m+1)).map (front m 1)).mass x := by
  have h := sum_words_fn 1 (fun w => table P (List.ofFn x ++ w))
  simp only [← List.ofFn_fin_append, table_fn, sum_words_succ, show words 0 = {[]} from rfl,
    sum_singleton, ← front_mass] at h
  exact h.symm

private theorem table_left (P : (n : ℕ) → Law (BitWord n)) (x : BitWord m) :
    table P (false :: List.ofFn x) + table P (true :: List.ofFn x) =
    ((P (1+m)).map (back 1 m)).mass x := by
  have h := sum_words_fn 1 (fun w => table P (w ++ List.ofFn x))
  simp only [← List.ofFn_fin_append, table_fn, sum_words_succ, show words 0 = {[]} from rfl,
    sum_singleton, List.cons_append, List.nil_append, ← back_mass] at h
  exact h.symm

private theorem phase_right (P : Law (BitWord N)) (hN : 0 < N) (w : Word) :
    table (phase P hN) (w ++ [false]) + table (phase P hN) (w ++ [true]) =
    table (phase P hN) w := by
  induction w using List.ofFnRec with
  | h m x =>
    rw [table_right, table_fn, phase, Law.map_mix]
    simp only [segment_front, phase]

private theorem phase_left (P : Law (BitWord N)) (hN : 0 < N) (w : Word) :
    |table (phase P hN) (false :: w) + table (phase P hN) (true :: w) -
      table (phase P hN) w| ≤ 1 / (N : ℝ) := by
  induction w using List.ofFnRec with
  | h m x =>
    rw [table_left, table_fn, phase, Law.map_mix]
    let p := fun i => (segment P i m).mass x
    simp only [segment_back, phase, Law.mix, uniformMessages, ← mul_sum, ← mul_sub,
      ← sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i => p (i+1) - p i), sum_range_sub p, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1/(N : ℝ))]
    apply mul_le_of_le_one_right (by positivity)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ((segment P 0 m).nonneg x)).trans
      ((segment P N m).mass_le_one x), (sub_le_self _ ((segment P N m).nonneg x)).trans
      ((segment P 0 m).mass_le_one x)⟩

private theorem phase_empty (P : Law (BitWord N)) (hN : 0 < N) :
    table (phase P hN) [] = 1 := by
  have h := (phase P hN 0).total
  rwa [Fintype.sum_unique] at h

theorem phase_limit (P : ∀ N, Law (BitWord (N+1))) :
    ∃ (μ : StationaryLaw) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ n (x : BitWord n), Tendsto (fun j => (phase (P (φ j)) (Nat.succ_pos _) n).mass x)
        atTop (𝓝 ((μ.block n).mass x)) := by
  let v := fun N => table (phase (P N) (Nat.succ_pos _))
  have box : IsCompact (Set.univ.pi (fun _ : Word => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hv (N) : v N ∈ Set.univ.pi (fun _ : Word => Set.Icc (0 : ℝ) 1) := by
    intro w _
    exact ⟨(phase (P N) (Nat.succ_pos _) _).nonneg _, (phase (P N) (Nat.succ_pos _) _).mass_le_one _⟩
  obtain ⟨u, hu, φ, hφ, lim⟩ := box.tendsto_subseq hv
  have lim' (w) : Tendsto (fun j => v (φ j) w) atTop (𝓝 (u w)) := tendsto_pi_nhds.mp lim w
  have empty : u [] = 1 := by
    apply tendsto_nhds_unique (lim' [])
    simp only [v, phase_empty]
    exact tendsto_const_nhds
  have right (w) : u (w ++ [false]) + u (w ++ [true]) = u w := by
    apply tendsto_nhds_unique ((lim' _).add (lim' _))
    simpa only [v, phase_right] using lim' w
  have left (w) : u (false :: w) + u (true :: w) = u w := by
    have h0 : Tendsto (fun j => 1 / ((φ j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply tendsto_nhds_unique ((((lim' _).add (lim' _)).sub (lim' _)).abs)
    exact tendsto_const_nhds.squeeze h0 (fun _ => abs_nonneg _) fun j =>
      phase_left (P (φ j)) (Nat.succ_pos _) w
  refine ⟨⟨u, fun w => (hu w (Set.mem_univ _)).1, empty, left, right⟩, φ, hφ, ?_⟩
  intro n x
  simpa only [v, table_fn, StationaryLaw.block] using lim' (List.ofFn x)

private theorem near (q : DeletionRate) (N : ℕ) (hN : 0 < N) :
    ∃ P : Law (BitWord N), N * C q - 1 ≤ I q P := by
  by_contra! h
  have h' := (sandwich q.d q.pos.le q.lt_one.le hN).1.trans
    (block_le _ _ _ (fun P => (h P).le))
  exact (sub_lt_self _ zero_lt_one).not_ge h'

/-- A uniform phase in a single near-maximizing block suffices: no
probabilistic extension of a doubly infinite iid sequence is needed. -/
theorem exists_optimal (q : DeletionRate) : ∃ μ : StationaryLaw, Optimal q μ := by
  choose P hP using fun N => near q (N+1) (Nat.succ_pos N)
  obtain ⟨μ, φ, hφ, hm⟩ := phase_limit P
  refine ⟨μ, le_antisymm (μ.infoRate_le_C q) ?_⟩
  have bound (m : ℕ) : m * C q ≤ μ.blockInfo q m := by
    let N := fun j => φ j + 1
    have ht : Tendsto N atTop atTop := (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    have he : Tendsto (fun j => m*C q - m*(1+2*(m:ℝ))/(N j : ℝ)) atTop (𝓝 (m*C q)) := by
      simpa using (tendsto_const_nhds (x := m*C q)).sub
        ((tendsto_natCast_atTop_atTop.comp ht).const_div_atTop ((m:ℝ)*(1+2*m)))
    have hi := (information_tendsto (deletionChannel m q.d q.pos.le q.lt_one.le)
      (P := fun j => phase (P (φ j)) (Nat.succ_pos _) m) (Q := μ.block m)
      (hm m)).div_const (Real.log 2)
    apply le_of_tendsto_of_tendsto he hi
    filter_upwards [ht.eventually (eventually_ge_atTop m)] with j hj
    have hp : (0 : ℝ) < N j := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hs := sliding q (P (φ j)) (Nat.succ_pos _) hj
    rw [← mul_le_mul_iff_right₀ hp, mul_sub, mul_div_cancel₀ _ hp.ne']
    apply le_trans _ hs
    have hb : (N j : ℝ)*C q - 1 ≤ I q (P (φ j)) := hP (φ j)
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (μ.converges q)
  filter_upwards [eventually_gt_atTop 0] with m hm'
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm')).mpr ((mul_comm ..).trans_le (bound m))

end
end DeletionCapacity.Structural.Information
