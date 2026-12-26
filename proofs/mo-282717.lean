import OMAStatements.S_mo_282717

open OMA.S_mo_282717

theorem OMA.solution : type_of% @OMA.S_mo_282717.main := by
  constructor
  · intro F _ n d₁ d₂ P Q _ hQP
    have hcomm : Matrix.diagonal d₁ * Matrix.diagonal d₂ =
        Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    simp only [mul_assoc, ← mul_assoc Q P, hQP, one_mul]
    rw [← mul_assoc (Matrix.diagonal d₁), ← mul_assoc (Matrix.diagonal d₂)
      (Matrix.diagonal d₁), hcomm]
  · intro F _ d hd
    dsimp
    let M : F → F → Matrix (Fin 2) (Fin 2) F := fun a b ↦ !![a, b * d; b, a]
    have hmul (a b c e : F) :
        M a b * M c e = M (a * c + d * b * e) (a * e + c * b) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring <;> simp
    refine ⟨hmul, ?_, ?_, ?_⟩
    · intro a b c e
      change M a b * M c e = M c e * M a b
      rw [hmul, hmul]
      congr 1 <;> ring <;> simp
    · intro a b
      rw [Matrix.det_fin_two]
      simp
      ring
    · intro a b hab
      let s := a ^ 2 - d * b ^ 2
      have hs : s ≠ 0 := by
        intro hz
        have hsq : a ^ 2 = d * b ^ 2 := sub_eq_zero.mp hz
        by_cases hb : b = 0
        · have ha : a = 0 := by
            by_contra ha
            exact pow_ne_zero 2 ha (by simpa [hb] using hsq)
          exact hab.elim (fun h => h ha) (fun h => h hb)
        · apply hd (a / b)
          rw [div_pow, div_eq_iff (pow_ne_zero _ hb), hsq]
      refine ⟨hs, ?_⟩
      change M a b * (s⁻¹ • M a (-b)) = 1
      rw [Matrix.mul_smul, hmul]
      have h₁ : a * a + d * b * -b = s := by dsimp [s]; ring
      have h₂ : a * -b + a * b = 0 := by ring
      rw [h₁, h₂]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, hs, Matrix.one_apply]
