import Mathlib

/- Effective finite-field Frey-Mazur rigidity for abelian varieties of arbitrary dimension g. For any monic integer polynomial P ∈ ℤ[X] of degree d whose complex roots all satisfy ‖z‖ ≤ r, Vieta's formulas give the coefficient bound |P.coeff k| ≤ C(d, k) * r^(d - k). Consequently, if two monic Weil q-polynomials P, Q ∈ ℤ[X] of degree 2g (with all complex roots satisfying ‖z‖ = √q) agree modulo a prime p > 2 * C(2g, k) * q^((2g - k)/2) for all k (in particular, p > 2 * (1 + √q)^(2g)), then P = Q in ℤ[X] (and hence by Honda-Tate the corresponding abelian varieties over 𝔽_q are isogenous). -/
namespace OMA.S_mo_307768

theorem main : ∀ (d : ℕ) (r : ℝ), 0 ≤ r →
    ∀ (P Q : Polynomial ℤ),
    P.Monic → Q.Monic →
    P.natDegree = d → Q.natDegree = d →
    (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ r) →
    (∀ z : ℂ, (Q.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ r) →
    (∀ k : ℕ, |(P.coeff k : ℝ)| ≤ (Nat.choose d k : ℝ) * r ^ (d - k)) ∧
    (∀ (p : ℕ), (∀ k ≤ d, 2 * (Nat.choose d k : ℝ) * r ^ (d - k) < (p : ℝ)) →
      (∀ k : ℕ, (p : ℤ) ∣ P.coeff k - Q.coeff k) →
      P = Q) := by
  sorry

end OMA.S_mo_307768
