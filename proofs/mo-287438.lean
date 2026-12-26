import OMAStatements.S_mo_287438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287438.main := by
  intro p g t hg
  have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ g := by exact_mod_cast hg
    positivity
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [mul_pow, mul_comm 4 ((g : ℤ) ^ 2), mul_assoc]
    exact mul_le_mul_iff_of_pos_left hg2
  · intro hp h
    have h2 : (2 : ℤ) ∣ t := by
      have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * p, by rw [h]; ring⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨s, rfl⟩ := h2
    have hs : (p : ℤ) = s.natAbs ^ 2 := by
      rw [Int.natAbs_sq]; nlinarith
    have hs' : p = s.natAbs ^ 2 := by exact_mod_cast hs
    rw [hs'] at hp
    exact Nat.Prime.not_prime_pow (le_refl 2) hp
  · intro h
    rw [mul_pow, mul_comm 4 ((g : ℤ) ^ 2), mul_assoc]
    exact mul_lt_mul_of_pos_left h hg2
  · intro ⟨h1, h2⟩
    constructor <;> linarith
