import OMAStatements.S_g_bressan_fire
import Mathlib
-- Upstream: lefttosolve statements/g-bressan-fire.lean (declaration OMA.S_g_bressan_fire.main)
-- Credit: @TataSatyaPratheek

/-!
A disproof of the statement as formalised. It is not a counterexample to Bressan's fire conjecture
as it is meant in the literature: it uses a barrier that the formal definitions allow and the
problem does not intend.

The formal statement asks for nothing more of a barrier `Γ` than `IsRectifiable Γ` (covered, up
to an `H¹`-null set, by countably many Lipschitz curves) and `Admissible 2 Γ` (the part of `Γ`
inside the closure of the region burned by time `t` has length at most `2 t`). Neither condition
makes `Γ` closed or of locally finite length.

Take for `Γ` the union of all the lines `x = q` and `y = q` with `q` rational and `|q| > 1`.

* `Γ` is a countable union of lines, so it is rectifiable in the sense above.
* A continuous path that starts in the closed unit disc and avoids `Γ` stays in the square
  `[-1, 1]²`: if a coordinate left `[-1, 1]`, then by the intermediate value theorem it would
  take a rational value of absolute value greater than `1` on the way, which puts the path on
  `Γ`. So the burned region is contained in the square at every time, and is bounded.
* The square is closed and does not meet `Γ`, so `Γ ∩ closure (burned Γ t)` is empty: the fire
  never "reaches" any part of the barrier and the length budget is met with nothing spent.

Only Mathlib is used (the intermediate value theorem and density of the rationals). The argument
is elementary and I know of no source for it in this form; the observation that dense barriers
must be excluded is, as far as I recall, standard in the literature on this problem.
-/

namespace OMA.BressanDisproof

open OMA.S_g_bressan_fire MeasureTheory

/-- The barrier: every vertical and every horizontal line whose offset is a rational number of
absolute value greater than `1`. -/
def wall : Set Plane := {p | ∃ (i : Fin 2) (q : ℚ), 1 < |(q : ℝ)| ∧ p i = (q : ℝ)}

/-- The closed square `[-1, 1]²`. -/
def box : Set Plane := {p | ∀ i : Fin 2, |p i| ≤ 1}

/-- The line `{p | p i = q}`, parametrised by the other coordinate. -/
noncomputable def line (i : Fin 2) (q : ℝ) (θ : ℝ) : Plane :=
  q • EuclideanSpace.single i (1 : ℝ) + θ • EuclideanSpace.single (Fin.rev i) (1 : ℝ)

theorem line_lipschitz (i : Fin 2) (q : ℝ) : LipschitzWith 1 (line i q) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [line, dist_add_left, NNReal.coe_one, one_mul]
  rw [dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.dist_eq, Real.norm_eq_abs]

theorem eq_line (p : Plane) (i : Fin 2) : p = line i (p i) (p (Fin.rev i)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [line, Fin.rev]

theorem isClosed_box : IsClosed box := by
  have : box = ⋂ i : Fin 2, {p : Plane | |p i| ≤ 1} := by
    ext p; simp [box]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

theorem wall_inter_box : wall ∩ box = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨i, q, hq, hp⟩ hbox
  have := hbox i
  rw [hp] at this
  exact absurd this (not_le.mpr hq)

/-- A continuous path that starts in the box and never meets the wall stays in the box: to
leave it, one coordinate would have to pass through a rational value beyond `±1`. -/
theorem stays_in_box (γ : ℝ → Plane) (hγ : Continuous γ) (t : ℝ) (h0 : γ 0 ∈ box)
    (havoid : ∀ s ∈ Set.Icc 0 t, γ s ∉ wall) (s : ℝ) (hs : s ∈ Set.Icc 0 t) : γ s ∈ box := by
  intro i
  by_contra hcon
  have hcon : 1 < |γ s i| := not_le.mp hcon
  have hc : ContinuousOn (fun τ => γ τ i) (Set.Icc 0 s) :=
    ((PiLp.continuous_apply 2 _ i).comp hγ).continuousOn
  have h0i := abs_le.mp (h0 i)
  rcases lt_abs.mp hcon with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hmem : (q : ℝ) ∈ Set.Icc (γ 0 i) (γ s i) := ⟨by linarith, hq2.le⟩
    obtain ⟨τ, hτ, hτq⟩ := intermediate_value_Icc hs.1 hc hmem
    refine havoid τ ⟨hτ.1, hτ.2.trans hs.2⟩ ⟨i, q, ?_, hτq⟩
    rw [abs_of_pos (by linarith)]; exact hq1
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show γ s i < -1 by linarith)
    have hmem : (q : ℝ) ∈ Set.Icc (γ s i) (γ 0 i) := ⟨hq1.le, by linarith⟩
    obtain ⟨τ, hτ, hτq⟩ := intermediate_value_Icc' hs.1 hc hmem
    refine havoid τ ⟨hτ.1, hτ.2.trans hs.2⟩ ⟨i, q, ?_, hτq⟩
    rw [abs_of_neg (by linarith)]; linarith

theorem burned_subset_box (t : ℝ) : burned wall t ⊆ box := by
  rintro x ⟨γ, hLip, hstart, ⟨s, hs, rfl⟩, havoid⟩
  refine stays_in_box γ hLip.continuous t ?_ havoid s hs
  intro i
  have h1 : ‖γ 0‖ ≤ 1 := by simpa using hstart
  have h2 : ‖γ 0 i‖ ≤ ‖γ 0‖ := PiLp.norm_apply_le (γ 0) i
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

theorem wall_rectifiable : IsRectifiable wall := by
  refine ⟨fun n => match Encodable.decode (α := Fin 2 × ℚ) n with
      | none => fun _ => 0
      | some (i, q) => line i (q : ℝ), fun _ => 1, fun n => ?_, ?_⟩
  · cases h : Encodable.decode (α := Fin 2 × ℚ) n with
    | none => simpa [h] using (LipschitzWith.const (0 : Plane) (α := ℝ)).weaken (zero_le_one)
    | some iq => obtain ⟨i, q⟩ := iq; simpa [h] using line_lipschitz i (q : ℝ)
  · have : wall \ ⋃ n, Set.range ((fun n => match Encodable.decode (α := Fin 2 × ℚ) n with
        | none => fun _ => (0 : Plane)
        | some (i, q) => line i (q : ℝ)) n) = ∅ := by
      rw [Set.sdiff_eq_empty]
      rintro p ⟨i, q, -, hp⟩
      refine Set.mem_iUnion.mpr ⟨Encodable.encode (i, q), p (Fin.rev i), ?_⟩
      simp only [Encodable.encodek]
      rw [← hp]
      exact (eq_line p i).symm
    rw [this]
    exact measure_empty

theorem wall_admissible : Admissible 2 wall := by
  intro t _
  have h : wall ∩ closure (burned wall t) = ∅ := by
    refine Set.eq_empty_of_subset_empty ?_
    rw [← wall_inter_box]
    exact Set.inter_subset_inter_right _ (closure_minimal (burned_subset_box t) isClosed_box)
  rw [h, measure_empty]
  exact bot_le

theorem box_bounded : Bornology.IsBounded box := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)]
  rw [Fin.sum_univ_two]
  have h0 := hp 0
  have h1 := hp 1
  simp only [Real.norm_eq_abs, sq_abs]
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  nlinarith

theorem burned_bounded : Bornology.IsBounded (⋃ t ≥ (0 : ℝ), burned wall t) :=
  box_bounded.subset (Set.iUnion₂_subset fun t _ => burned_subset_box t)

end OMA.BressanDisproof

open OMA.S_g_bressan_fire OMA.BressanDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_g_bressan_fire.main) := fun h =>
  h wall wall_rectifiable wall_admissible burned_bounded
