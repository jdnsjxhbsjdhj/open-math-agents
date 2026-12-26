import OMAStatements.S_mo_315931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315931.main := by
  intro Ω₁ Ω₃ _ _ _ _ S₁ B C ip₁ ip₃ N a b hS hC h1 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp only [OMA.S_mo_315931.oddSigOp, OMA.S_mo_315931.prodIP, map_sub, LinearMap.sub_apply]
    rw [hS, hC, h3 p.2 (C q.1), hC, h1 q.1 (B p.2)]
    ring
  · intro p
    simp only [OMA.S_mo_315931.oddSigOp, map_sub]
    refine Prod.ext ?_ rfl
    dsimp only
    abel
  · intro hSB hCS p
    have e1 : S₁ (B p.2) = 0 := by simpa using LinearMap.congr_fun hSB p.2
    have e2 : C (S₁ p.1) = 0 := by simpa using LinearMap.congr_fun hCS p.1
    simp only [OMA.S_mo_315931.oddSigOp, map_sub, e1, e2, sub_zero, zero_sub]
  · intro p hSB hs hc hb
    have e1 : S₁ (B p.2) = 0 := by simpa using LinearMap.congr_fun hSB p.2
    have e2 : ip₁ (S₁ p.1) (B p.2) = 0 := by rw [hS, e1, map_zero]
    have e3 : ip₁ (B p.2) (S₁ p.1) = 0 := by rw [h1, e2]
    simp only [OMA.S_mo_315931.oddSigOp, OMA.S_mo_315931.prodIP, map_sub, LinearMap.sub_apply,
      hs, hc, hb, e2, e3]
    norm_num
  · have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ 2 * a + (2 / 3 : ℝ) * t ^ 3 * b)
          (2 * t * a + 2 * t ^ 2 * b) t := by
      intro t _
      have h2 := ((hasDerivAt_pow 2 t).mul_const a).add
        (((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).mul_const b)
      exact h2.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · have := Real.pi_ne_zero
    field_simp
    ring
