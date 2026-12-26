import OMAStatements.S_mo_400725
import Mathlib

open OMA.S_mo_400725

theorem OMA.solution : type_of% @OMA.S_mo_400725.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Surjectivity and exactness of 0 → R[X₀, X₁] →^{X₀-X₁} R[X₀, X₁] →^m R[X] → 0
    intro R _
    refine ⟨?_, ?_⟩
    · intro p
      refine ⟨Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) p, ?_⟩
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial k c =>
        simp [multMap, Polynomial.aeval_monomial, MvPolynomial.aeval_X,
          Polynomial.C_mul_X_pow_eq_monomial]
    · -- Use finSuccEquiv R 1 and identify MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R
      let e1 : MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
        AlgEquiv.ofAlgHom
          (MvPolynomial.aeval (fun _ => Polynomial.X))
          (Polynomial.aeval (MvPolynomial.X 0))
          (by ext; simp)
          (by ext i; fin_cases i; simp)
      let e2 : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
        (MvPolynomial.finSuccEquiv R 1).trans (Polynomial.mapAlgEquiv e1)
      have he2_X0 : e2 (MvPolynomial.X 0) = Polynomial.X := by
        simp [e2, MvPolynomial.finSuccEquiv_X_zero]
      have he2_X1 : e2 (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
        change Polynomial.map e1.toRingHom ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.X 1)) =
          Polynomial.C Polynomial.X
        rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.map_C]
        congr 1
        simp [e1]
      have heval : ∀ p : MvPolynomial (Fin 2) R,
          multMap R p = (e2 p).eval Polynomial.X := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          have hc : e2 (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
            change Polynomial.map e1.toRingHom ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.C c)) =
              Polynomial.C (Polynomial.C c)
            simp [e1, MvPolynomial.finSuccEquiv_apply]
          simp [multMap, hc]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p i hp =>
          rw [map_mul, map_mul, Polynomial.eval_mul, ← hp]
          fin_cases i
          · simp [multMap, he2_X0]
          · simp [multMap, he2_X1]
      intro p
      constructor
      · intro hp
        rw [heval] at hp
        have hdvd : (Polynomial.X - Polynomial.C Polynomial.X) ∣ e2 p :=
          Polynomial.dvd_iff_isRoot.mpr hp
        obtain ⟨r, hr⟩ := hdvd
        refine ⟨e2.symm r, ?_⟩
        apply e2.injective
        rw [map_mul, map_sub, he2_X0, he2_X1, e2.apply_symm_apply, hr]
      · rintro ⟨q, rfl⟩
        simp [multMap]
  · -- (2) Injectivity of multiplication by X₀ - X₁ over a domain
    intro R _ _ q hq
    have hne : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : R) else 0)) h0
      simp at this
    exact (mul_eq_zero.mp hq).resolve_left hne
  · -- (3) Enveloping algebra A^e left-module axioms on A
    intro A _ a₁ b₁ a₂ b₂ x
    exact ⟨by simp, by simp only [mul_assoc]⟩
  · -- (4) Koszul / exterior rank symmetry and double duality
    intro d p hp
    exact ⟨Nat.choose_symm hp, Nat.sub_sub_self hp⟩
  · -- (5) Vanishing Euler characteristic ∑_{p=0}^d (-1)^p C(d, p) = 0 for d ≥ 1
    intro d hd
    have h := add_pow (-1 : ℤ) (1 : ℤ) d
    simp only [neg_add_cancel, zero_pow (by omega : d ≠ 0), one_pow, mul_one] at h
    exact h.symm
