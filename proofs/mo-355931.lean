import OMAStatements.S_mo_355931

/-!
Source: https://mathoverflow.net/questions/355931
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks about well-posedness of the Benjamin-Ono equation below L^2 (s < 0). Formalized: the scaling computation that fixes how far below s = 0 one can hope to go. Benjamin-Ono is invariant under u_lam(t,x) = lam u(lam^2 t, lam x), whose spatial Fourier transform at a fixed time is uhat(xi / lam). With g = |uhat|^2, the homogeneous Sobolev norm squared, the integral of |xi|^(2s) g(xi), is multiplied by exactly lam^(2s+1) under this scaling, and this factor is identically 1 for a nontrivial dilation if and only if s = -1/2. So H^(-1/2) is scaling critical and the open range for well-posedness is -1/2 < s < 0. Not formalized: the equation, the Hilbert transform, or any well-posedness result in that range (the literature survey part of the question is not a formal statement).
-/

theorem OMA.solution : type_of% @OMA.S_mo_355931.main := by
  refine ⟨?_, ?_⟩
  · intro s lam g hl
    have hpt : ∀ ξ : ℝ, |ξ| ^ (2 * s) * g (ξ / lam)
        = lam ^ (2 * s) * ((fun η : ℝ => |η| ^ (2 * s) * g η) (ξ / lam)) := by
      intro ξ
      have h1 : |ξ| = lam * |ξ / lam| := by
        rw [abs_div, abs_of_pos hl]
        field_simp
      show |ξ| ^ (2 * s) * g (ξ / lam) = lam ^ (2 * s) * (|ξ / lam| ^ (2 * s) * g (ξ / lam))
      rw [← mul_assoc, ← Real.mul_rpow hl.le (abs_nonneg _), ← h1]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_div (fun η : ℝ => |η| ^ (2 * s) * g η) lam]
    rw [abs_of_pos hl, Real.rpow_add hl, Real.rpow_one, smul_eq_mul]
    ring
  · intro s lam hl hne
    constructor
    · intro h
      have h3 := congrArg Real.log h
      rw [Real.log_rpow hl, Real.log_one] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · exact absurd (Real.eq_one_of_pos_of_log_eq_zero hl h4) hne
    · intro h
      have h5 : 2 * s + 1 = 0 := by rw [h]; norm_num
      rw [h5, Real.rpow_zero]
