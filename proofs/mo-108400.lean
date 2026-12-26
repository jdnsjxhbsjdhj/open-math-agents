import OMAStatements.S_mo_108400

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_108400.main := by
  intro K _ h2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Witten M-theory curve <-> equation (2.10)
    intro N L P Λ m z t
    constructor
    · intro h
      have h' : 4 * (t ^ 2 - P.eval z * t + Λ ^ (2 * N - L) * ∏ i, (z + m i)) = 0 := by
        rw [h, mul_zero]
      linear_combination h'
    · intro h
      apply mul_left_cancel₀ h4
      linear_combination h
  · -- Part 2: SU(2)^N linear quiver Witten-Gaiotto transformation and degree bound
    intro N A B D hA hB hD
    refine ⟨?_, ?_⟩
    · calc
        (B ^ 2 - 4 * A * D).natDegree
            ≤ max (B ^ 2).natDegree (4 * A * D).natDegree := natDegree_sub_le _ _
        _ ≤ 2 * N + 2 := by
            apply max_le
            · calc
                (B ^ 2).natDegree ≤ 2 * B.natDegree := natDegree_pow_le
                _ ≤ 2 * (N + 1) := Nat.mul_le_mul_left 2 hB
                _ = 2 * N + 2 := by ring
            · calc
                (4 * A * D).natDegree
                    ≤ (4 * A).natDegree + D.natDegree := natDegree_mul_le
                _ ≤ ((4 : Polynomial K).natDegree + A.natDegree) + D.natDegree :=
                    Nat.add_le_add_right natDegree_mul_le _
                _ ≤ (0 + (N + 1)) + (N + 1) := by
                    have hdeg4 : (4 : Polynomial K).natDegree = 0 := by
                      have : (4 : Polynomial K) = C (4 : K) := (map_ofNat C 4).symm
                      rw [this, natDegree_C]
                    omega
                _ = 2 * N + 2 := by ring
    · intro t v ht
      have h4A : 4 * A.eval t ≠ 0 := mul_ne_zero h4 ht
      simp only [eval_sub, eval_pow, eval_mul, eval_ofNat]
      constructor
      · intro h
        have h' : 4 * A.eval t * (A.eval t * v ^ 2 + B.eval t * v + D.eval t) = 0 := by
          rw [h, mul_zero]
        linear_combination h'
      · intro h
        apply mul_left_cancel₀ h4A
        linear_combination h
  · -- Part 3: Double-pole coefficient of the Gaiotto quadratic differential at a simple root of A
    intro A A1 B D t0 hA hA1
    have hAt0 : A.eval t0 = 0 := by
      rw [hA]
      simp
    have hder : A.derivative.eval t0 = A1.eval t0 := by
      rw [hA, derivative_mul, derivative_sub, derivative_X, derivative_C]
      simp
    rw [hAt0, hder]
    have h2A1 : 2 * A1.eval t0 ≠ 0 := mul_ne_zero h2 hA1
    field_simp [hA1, h2A1]
    ring
  · -- Part 4: Pure SU(2) factorization and singular locus
    intro u Λ
    dsimp only
    constructor
    · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring
    · intro hΛ
      have h4Λ : 4 * Λ ^ 4 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 4 hΛ)
      have hder : ((X ^ 2 - C u) ^ 2 - C (4 * Λ ^ 4)).derivative =
          C (4 : K) * X * (X ^ 2 - C u) := by
        have hC4 : (C (4 : K) : Polynomial K) = C 2 ^ 2 := by
          rw [← map_pow]
          norm_num
        simp only [derivative_sub, derivative_pow, derivative_X, derivative_C, hC4]
        push_cast
        ring
      constructor
      · rintro ⟨z, hz, hdz⟩
        rw [hder] at hdz
        simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C] at hz hdz
        have hfac : z = 0 ∨ z ^ 2 - u = 0 := by
          have : 4 * z * (z ^ 2 - u) = 0 := hdz
          rcases mul_eq_zero.mp this with h4z | hzu
          · exact Or.inl ((mul_eq_zero.mp h4z).resolve_left h4)
          · exact Or.inr hzu
        rcases hfac with rfl | hzu
        · have : u ^ 2 = (2 * Λ ^ 2) ^ 2 := by
            linear_combination hz
          simpa [neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp this
        · exfalso
          apply h4Λ
          rw [hzu] at hz
          linear_combination -hz
      · rintro (rfl | rfl)
        · refine ⟨0, ?_, ?_⟩
          · simp only [eval_sub, eval_pow, eval_X, eval_C]
            ring
          · rw [hder]
            simp
        · refine ⟨0, ?_, ?_⟩
          · simp only [eval_sub, eval_pow, eval_X, eval_C]
            ring
          · rw [hder]
            simp
