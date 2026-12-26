import OMAStatements.S_mo_426155

open OMA.S_mo_426155

theorem powlem {V : Type} [AddCommGroup V] [Module ℚ V] (M : Module.End ℚ V) (h : M * M = 0) (m : ℕ) :
    (1 + M) ^ m = 1 + (m : ℚ) • M := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, h, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_426155.main := by
  intro V _ _ ι _ B v ψ N n hn hiso hN hψ
  have hNN : N * N = 0 := by
    apply LinearMap.ext
    intro a
    rw [Module.End.mul_apply, hN (N a)]
    have h0 : ∀ x, B (v x) (N a) = 0 := by
      intro x
      rw [hN a, map_sum]
      simp [hiso]
    simp [h0]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  set M := (n : ℚ)⁻¹ • N with hM
  have hMM : M * M = 0 := by
    rw [hM, smul_mul_smul_comm, hNN, smul_zero]
  have hMm : (-M) * (-M) = 0 := by rw [neg_mul_neg, hMM]
  have hcN : Commute ψ N := by
    have h1 : Commute ψ (ψ ^ n) := Commute.self_pow ψ n
    rw [hψ] at h1
    have h2 := h1.sub_right (Commute.one_right ψ)
    simpa using h2
  have hcM : Commute ψ M := hcN.smul_right _
  have hUV : (1 - M) * (1 + M) = 1 := by
    have : (1 - M) * (1 + M) = 1 - M * M := by noncomm_ring
    rw [this, hMM, sub_zero]
  have hcU : Commute ψ (1 - M) := (Commute.one_right ψ).sub_right hcM
  set S := ψ * (1 - M) with hS
  have hfac : ψ = S * (1 + M) := by
    rw [hS, mul_assoc, hUV, mul_one]
  have hSn : S ^ n = 1 := by
    rw [hS, hcU.mul_pow, hψ, sub_eq_add_neg, powlem _ hMm]
    have : (n : ℚ) • (-M) = -N := by
      rw [hM, smul_neg, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    rw [this]
    have : (1 + N) * (1 + -N) = 1 - N * N := by noncomm_ring
    rw [this, hNN, sub_zero]
  have hSN : Commute S N := by
    refine hcN.mul_left ?_
    exact (Commute.one_left N).sub_left ((Commute.refl N).smul_left _)
  have hSM : Commute S M := hSN.smul_right _
  refine ⟨hNN, ?_, S, hSn, hSN, hfac, ?_, ?_⟩
  · rw [hψ, add_sub_cancel_left, pow_two, hNN]
  · intro a
    have h1 : ψ = (1 + M) * S := by
      rw [((Commute.one_right S).add_right hSM).eq] at hfac
      exact hfac
    conv_lhs => rw [h1]
    rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, hM, LinearMap.smul_apply, hN]
  · intro S' hS'
    have h2 : (1 + M) * (1 - M) = 1 := by
      have : (1 + M) * (1 - M) = 1 - M * M := by noncomm_ring
      rw [this, hMM, sub_zero]
    rw [hS, hS', mul_assoc, h2, mul_one]
