import OMAStatements.S_mo_314369

open OMA.S_mo_314369 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_314369.main := by
  intro a b ha hb
  subst ha hb
  have hmono : ∀ (i j k l : ℕ), top i j (X 0 ^ k * X 1 ^ l) = if k = i ∧ l = j then 1 else 0 := by
    intro i j k l
    unfold top
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
    congr 1
    apply propext
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hadd : ∀ i j p q, top i j (p + q) = top i j p + top i j q := fun i j p q => by
    simp [top]
  have hzero : ∀ i j, top i j 0 = 0 := fun i j => by simp [top]
  have D0 : ∀ d0 d1 : MvPolynomial (Fin 2) (ZMod 2), sq1 d0 d1 (X 0) = d0 := fun d0 d1 => by
    simp [sq1]
  have D1 : ∀ d0 d1 : MvPolynomial (Fin 2) (ZMod 2), sq1 d0 d1 (X 1) = d1 := fun d0 d1 => by
    simp [sq1]
  have Dab : sq1 (X 0 ^ 2) (X 1 ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))
      = X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1 := by
    rw [Derivation.leibniz, D0, D1, smul_eq_mul, smul_eq_mul]; ring
  have h1 : numbers 1 1 (X 1) 0 0 (X 0) (X 1) 0 = ![0,0,0,1] := by
    have e : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = X 0 ^ 1 * X 1 ^ 1 := by ring
    unfold numbers
    rw [map_zero, e, hmono]
    simp [hzero]
  have h2 : numbers 1 1 (X 1) 0 0 (X 0) (X 1) (X 0) = ![1,1,0,1] := by
    have e : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = X 0 ^ 1 * X 1 ^ 1 := by ring
    have e2 : ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) + 0 ^ 2) * X 1 = X 0 ^ 1 * X 1 ^ 1 := by ring
    have e3 : (0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 * X 1 = 0 := by ring
    unfold numbers
    rw [D0, e2, e3, e, hmono]
    simp [hzero]
  have h3 : numbers 2 3 (X 0 ^ 2) (X 1 ^ 2) (X 0) (X 0 ^ 2) 0 (X 0 * X 1) = ![1,0,0,0] := by
    have e1 : (X 0 * X 1) * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 2 * X 1 ^ 3 + X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    have e2 : ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + X 0 ^ 2) = 0 := CharTwo.add_self_eq_zero _
    have e3 : (X 0) ^ 2 * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 1 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    unfold numbers
    rw [Dab, e1, e2, e3, zero_mul, mul_zero]
    simp only [hadd, hmono, hzero]
    simp
  have h4 : numbers 4 1 (X 0 ^ 2) (X 1 ^ 2) (X 0) 0 0 (X 0 * X 1) = ![0,1,1,0] := by
    have e1 : (X 0 * X 1) * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 2 * X 1 ^ 3 + X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    have e2 : (0 + (X 0) ^ 2) * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 1 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    have e3 : (X 0) ^ 2 * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 1 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    unfold numbers
    rw [Dab, e1, e2, e3, mul_zero]
    simp only [hadd, hmono, hzero]
    simp
  have hred : top 2 1 (sq1 (X 0 ^ 2) (X 1 ^ 2) (X 0 * X 1)) = 1 := by
    rw [Dab]; simp only [hadd, hmono]; simp
  refine ⟨h1, h2, h3, h4, ?_, ?_, hred⟩
  · rw [h1, h2, h3, h4, Fintype.linearIndependent_iff]
    intro g hg
    have c0 := congrFun hg 0
    have c1 := congrFun hg 1
    have c2 := congrFun hg 2
    have c3 := congrFun hg 3
    simp [Fin.sum_univ_four] at c0 c1 c2 c3
    have g3 : g 3 = 0 := c2
    have g1 : g 1 = 0 := by rw [g3, add_zero] at c1; exact c1
    have g0 : g 0 = 0 := by rw [g1, add_zero] at c3; exact c3
    have g2 : g 2 = 0 := by rw [g1, zero_add] at c0; exact c0
    intro i
    fin_cases i <;> assumption
  · have e3 : (X 0) ^ 2 * (X 0 ^ 1 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 1)
        = (X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 1 : MvPolynomial (Fin 2) (ZMod 2)) := by ring
    rw [hred, Dab, e3]
    simp only [hadd, hmono]
    simp
