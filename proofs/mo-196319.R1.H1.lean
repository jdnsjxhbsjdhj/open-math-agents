import OMAReductions.R_mo_196319_R1

-- Credit: @chrisneeley

open scoped RealInnerProductSpace

private noncomputable def phi (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 9) :=
  (EuclideanSpace.equiv (Fin 9) ℝ).symm ![
    (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) / 2,
    (x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2,
    (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2) / 2,
    Real.sqrt 2 * (x 0 * x 1),
    Real.sqrt 2 * (x 0 * x 2),
    Real.sqrt 2 * (x 0 * x 3),
    Real.sqrt 2 * (x 1 * x 2),
    Real.sqrt 2 * (x 1 * x 3),
    Real.sqrt 2 * (x 2 * x 3)
  ]

private lemma norm_sq_fin4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four]

private lemma inner_fin4 (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_four, mul_comm]

theorem OMA.solution : OMA.R_mo_196319_R1.H1 := by
  have hsq : ∀ t : ℝ, (Real.sqrt 2 * t) ^ 2 = 2 * t ^ 2 := fun t => by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsub : ∀ a b : ℝ, (Real.sqrt 2 * a - Real.sqrt 2 * b) ^ 2 = 2 * (a - b) ^ 2 := fun a b => by
    rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨phi, ?_, ?_⟩
  · intro x hx
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
      have := norm_sq_fin4 x
      rw [hx] at this
      linarith
    rw [EuclideanSpace.norm_sq_eq]
    simp [phi, Fin.sum_univ_succ, hsq]
    have h1 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith [show
      ((x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) / 2) ^ 2 +
        (((x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2) ^ 2 +
          (((x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2) / 2) ^ 2 +
            (2 * (x 0 * x 1) ^ 2 +
              (2 * (x 0 * x 2) ^ 2 +
                (2 * (x 0 * x 3) ^ 2 +
                  (2 * (x 1 * x 2) ^ 2 +
                    (2 * (x 1 * x 3) ^ 2 + 2 * (x 2 * x 3) ^ 2))))))) =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 -
        ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / 2) ^ 2 by ring,
      show ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / 2) ^ 2 = 1 / 4 by rw [hsum]; norm_num]
  · intro x y hx hy
    have hsumx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
      have := norm_sq_fin4 x
      rw [hx] at this
      linarith
    have hsumy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 := by
      have := norm_sq_fin4 y
      rw [hy] at this
      linarith
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, inner_fin4]
    simp [phi, Fin.sum_univ_succ, hsub]
    have hx2 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 = 1 := by rw [hsumx]; norm_num
    have hy2 : (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 2 = 1 := by rw [hsumy]; norm_num
    have hd0 : ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / 2 = 0 := by
      rw [hsumx, hsumy]; norm_num
    linarith [show
      ((x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) / 2 - (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) / 2) ^ 2 +
        (((x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2 - (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) / 2) ^ 2 +
          (((x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2) / 2 - (y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2) / 2) ^ 2 +
            (2 * (x 0 * x 1 - y 0 * y 1) ^ 2 +
              (2 * (x 0 * x 2 - y 0 * y 2) ^ 2 +
                (2 * (x 0 * x 3 - y 0 * y 3) ^ 2 +
                  (2 * (x 1 * x 2 - y 1 * y 2) ^ 2 +
                    (2 * (x 1 * x 3 - y 1 * y 3) ^ 2 + 2 * (x 2 * x 3 - y 2 * y 3) ^ 2))))))) =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 2 -
        2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 -
        (((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / 2) ^ 2 by ring,
      show (((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / 2) ^ 2 = 0 by
        rw [hd0]; norm_num]
