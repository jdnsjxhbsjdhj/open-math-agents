import OMAStatements.S_mo_210155
import Mathlib

open OMA.S_mo_210155 in
theorem OMA.solution : type_of% @OMA.S_mo_210155.main := by
  intro I c s s₁ s₂ m Z N k
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨s, by push_cast; ring⟩
  · simp [framingPhase]
  · unfold framingPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h : ‖framingPhase c s‖ = 1 := by
      unfold framingPhase
      have e : 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (c : ℂ) / 24)
          = ((2 * Real.pi * ((s : ℝ) * c / 24) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h, one_mul]
  · unfold framingPhase
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  · unfold framingPhase
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  · unfold framingPhase
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [mul_comm (n : ℂ)] at hn
      have h := mul_left_cancel₀ hpI hn
      have h2 : (s : ℂ) = 24 * n := by
        rw [← h]; push_cast; ring
      exact_mod_cast h2
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; ring⟩
  · unfold sugawaraC
    norm_num
  · intro hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    unfold sugawaraC
    constructor
    · positivity
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · intro hN hk
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) + N ≠ 0 := by linarith
    have h2 : (N : ℝ) + k ≠ 0 := by linarith
    unfold sugawaraC
    rw [add_comm (N : ℝ) (k : ℝ), ← add_div, div_eq_iff h1]
    ring
  · exact ZMod.addOrderOf_one 24
