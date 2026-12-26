import OMAStatements.S_mo_108222
import Mathlib

open OMA.S_mo_108222

theorem OMA.solution : type_of% @OMA.S_mo_108222.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Coarea average-slice bound on [R, 2R]
    intro R V f hR hcont hint
    by_contra hnone
    push Not at hnone
    have hlt : V / R < V / R := by
      have hgt : ∀ t ∈ Set.Icc R (2 * R), V / R < f t := hnone
      have hmono := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : R < 2 * R) continuousOn_const hcont
        (fun t ht => (hgt t (Set.Ioc_subset_Icc_self ht)).le) ⟨R, ⟨le_rfl, by linarith⟩, hgt R ⟨le_rfl, by linarith⟩⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * R - R = R by ring,
          mul_div_cancel₀ _ hR.ne'] at hmono
      linarith
    exact lt_irrefl _ hlt
  · -- (2) Finite total volume implies liminf f(r) = 0
    intro V ε R0 f hε hR0 hcont hnn hbd
    by_contra hnone
    push Not at hnone
    set T : ℝ := R0 + (max V 0 + 1) / ε
    have hlen : (max V 0 + 1) / ε > 0 := by positivity
    have hT0 : 0 ≤ T := by linarith
    have hsplit : (∫ t in (0 : ℝ)..R0, f t) + (∫ t in R0..T, f t) = ∫ t in (0 : ℝ)..T, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 R0) (hcont.intervalIntegrable R0 T)
    have hhead : 0 ≤ ∫ t in (0 : ℝ)..R0, f t :=
      intervalIntegral.integral_nonneg hR0 fun t _ => hnn t
    have htail : (T - R0) * ε ≤ ∫ t in R0..T, f t := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : R0 ≤ T)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hcont.intervalIntegrable R0 T)
        (fun t ht => hnone t ht.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmul : (T - R0) * ε = max V 0 + 1 := by
      dsimp [T]; field_simp [hε.ne']; ring
    have hV := hbd T hT0
    linarith [le_max_left V 0]
  · -- (3) Summable exhaustion tail sum tends to 0
    intro a hnn hsum
    have htend : Filter.Tendsto (fun k : ℕ => (∑' n : ℕ, a n) - ∑ n ∈ Finset.range k, a n)
        Filter.atTop (nhds 0) := by
      have hps := hsum.hasSum.tendsto_sum_nat
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, a n)).sub hps
    refine htend.congr fun k => ?_
    have hsplit := hsum.sum_add_tsum_nat_add k
    have hcomm : (∑' j : ℕ, a (k + j)) = ∑' j : ℕ, a (j + k) :=
      tsum_congr fun j => by rw [add_comm]
    rw [hcomm]; linarith
  · -- (4) Curvature normalization under scaling g |-> (sqrt Lambda)^2 g
    intro K0 Λ hΛ hK
    rw [Real.sq_sqrt hΛ.le, abs_div, abs_of_pos hΛ]
    exact (div_le_one hΛ).mpr hK
