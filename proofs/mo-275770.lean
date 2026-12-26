import OMAStatements.S_mo_275770

open OMA.S_mo_275770

theorem OMA.solution : type_of% @OMA.S_mo_275770.main := by
  intro n T
  constructor
  · rintro ⟨a, h1, h2⟩
    exact ⟨⟨a, h1⟩, ⟨a, h2⟩⟩
  · rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
    let P : MvPolynomial (Fin n) ℝ :=
      ∑ i, ∑ j, ∑ k, MvPolynomial.C (T i j k) * MvPolynomial.X i * MvPolynomial.X j *
        MvPolynomial.X k
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
      Matrix.of fun i j => ∑ k, MvPolynomial.C (T i j k) * MvPolynomial.X k
    let Q : MvPolynomial (Fin n) ℝ := M.det
    have hP : ∀ a, MvPolynomial.eval a P = cube T a := by
      intro a
      simp [P, cube, map_sum, map_mul]
    have hQ : ∀ a, MvPolynomial.eval a Q = (lefschetzMatrix T a).det := by
      intro a
      simp only [Q]
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, lefschetzMatrix, map_sum, map_mul]
    have hP0 : P ≠ 0 := by
      intro h
      apply h1
      rw [← hP, h, map_zero]
    have hQ0 : Q ≠ 0 := by
      intro h
      apply h2
      rw [← hQ, h, map_zero]
    have hPQ : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
    have hex : ∃ a, MvPolynomial.eval a (P * Q) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      apply hPQ
      apply MvPolynomial.funext
      intro x
      rw [hcon x, map_zero]
    obtain ⟨a, ha⟩ := hex
    rw [map_mul] at ha
    refine ⟨a, ?_, ?_⟩
    · rw [← hP]
      exact left_ne_zero_of_mul ha
    · rw [← hQ]
      exact right_ne_zero_of_mul ha
