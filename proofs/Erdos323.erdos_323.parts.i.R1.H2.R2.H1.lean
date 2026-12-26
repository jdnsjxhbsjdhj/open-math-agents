import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R2

-- Step Erdos323.erdos_323.parts.i.R1.H2.R2.H1: hypothesis H1 of reduction Erdos323.erdos_323.parts.i.R1.H2.R2
-- Credit: @AlexZander-666
-- H1 := ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧     ∀ᶠ N : ℕ in atTop, ∀ r : ℕ → ℕ, ∀ B : ℝ, 0 ≤ B →       (∀ l ∈ Finset.Icc 1 N, r l ≤ N ^ d) →       (∀ t : ℕ, 0 < t →         ((t ^ 2 * ((Finset.Icc 1 N).filter fun l => t ≤ r l).card : ℕ) : ℝ) ≤ B) →       ((∑ l ∈ Finset.Icc 1 N, r l ^ 2 : ℕ) : ℝ) ≤ C * (N : ℝ) ^ δ * B

-- Integer layers give a harmonic loss. Only positive thresholds occur.
open Finset Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R2.H1 := by
  intro d δ hδ
  refine ⟨2 * (1 + (d : ℝ)), by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ δ := by
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      ((isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1))] with n hn
    refine le_trans (le_abs_self _) ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] using hn
  filter_upwards [hlog, eventually_ge_atTop 1] with N hN hpos
  intro r B hB hr hw
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hpos
  have harm : (harmonic (N ^ d) : ℝ) ≤ (1 + (d : ℝ)) * (N : ℝ) ^ δ := by
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow, add_mul, one_mul]
    exact add_le_add (Real.one_le_rpow one hδ.le) (mul_le_mul_of_nonneg_left hN (by positivity))
  have layer (a : ℕ) : (a : ℝ) ^ 2 ≤ ∑ t ∈ Icc 1 a, 2 * (t : ℝ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ a + 1), Nat.cast_succ]
      linarith
  let S := Icc 1 N
  let T := Icc 1 (N ^ d)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ l ∈ S, ∑ t ∈ T, if t ≤ r l then 2 * (t : ℝ) else 0 := by
      apply sum_le_sum
      intro l hl
      have cut : T.filter (fun t => t ≤ r l) = Icc 1 (r l) := by
        ext t
        simp only [T, mem_filter, mem_Icc]
        have := hr l hl
        omega
      rw [Nat.cast_pow, ← sum_filter, cut]
      exact layer (r l)
    _ = ∑ t ∈ T, ∑ l ∈ S, if t ≤ r l then 2 * (t : ℝ) else 0 := sum_comm
    _ ≤ ∑ t ∈ T, (2 * B) * (t : ℝ)⁻¹ := by
      apply sum_le_sum
      intro t ht
      have ht0 : 0 < t := (mem_Icc.mp ht).1
      have htR : (0 : ℝ) < t := by exact_mod_cast ht0
      have h := hw t ht0
      push_cast at h
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, le_div_iff₀ htR]
      dsimp [S]
      linarith
    _ = (2 * B) * (harmonic (N ^ d) : ℝ) := by
      simp only [T, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    _ ≤ (2 * B) * ((1 + (d : ℝ)) * (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left harm (by positivity)
    _ = _ := by ring
