import OMAStatements.S_mo_406319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406319.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E₁ E₂ a b c w₁ w₂ h₁ h₂
    linarith
  · intro E a b w h₁ h₂
    linarith
  · intro τ N c hτ hN
    refine ⟨?_, ?_⟩
    · rw [mul_pos_iff_of_pos_left hτ]
      exact Int.cast_pos
    · intro h
      have h' : (N : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
      have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact ⟨mul_le_mul_of_nonneg_left h' hτ.le, mul_pos hτ hN'⟩
  · intro μ f c N hc h
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hc
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    have h2 : f - μ = 2 * c := by linarith
    rw [h2, hk]
    ring
  · intro w₁ w₂ n E hn hE
    exact ⟨fun h => min_eq_left h.le, Finset.sum_nonneg fun i _ => hE i,
      fun i => Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)⟩
