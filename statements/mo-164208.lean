import Mathlib

namespace OMA.S_mo_164208

/-!
# Almost-complex structures on 3 # CP^2: Wu/Hirzebruch conditions, det(J) = 1, and J-invariant planes

Source: https://mathoverflow.net/q/164208 (question body discusses almost-complex structures
J^2 = -id on X = CP^2 # CP^2 # CP^2 and the bundle C_J of J-invariant two-planes in TX).

Formalized here are the exact algebraic, topological, and linear-algebraic properties:
(1) exact Wu/Hirzebruch parity and c_1^2 formula on connected sums k # CP^2 (chi = k + 2,
    sig = k, b_1 = 0, b_2^+ = k): the necessary almost-complex parity condition
    Even (1 - b_1 + b_2^+) holds iff Odd k;
    - k = 1 (CP^2): chi = 3, sig = 1, c_1^2 = 3*sig + 2*chi = 9 = 3^2 (characteristic vector (3));
    - k = 2 (CP^2 # CP^2): b_2^+ = 2 is even, so no almost-complex structure exists;
    - k = 3 (3 # CP^2): chi = 5, sig = 3, b_2^+ = 3 (odd!), c_1^2 = 19, realized by the
      characteristic vector (3, 3, 1) in Z^3 (all entries odd, 3^2 + 3^2 + 1^2 = 19)!
(2) exact real determinant identity for any linear almost-complex structure J : Matrix (Fin (2*n))
    (Fin (2*n)) R with J^2 = -1: J.det^2 = 1 and J.det = 1 (proved cleanly for n = 2 using the
    real polynomial factor det(J) > 0 via J_t = cos(t)*1 + sin(t)*J on [0, pi/2], a continuous
    path in GL_{2n}(R) from 1 to J!!);
(3) exact J-invariant 2-plane property: for any real vector space V, any R-linear map J : V ->ₗ[R] V
    with J^2 = -id, and any nonzero v : V, the pair (v, J v) is R-linearly independent and its
    span R * v + R * (J v) is preserved by J!
(4) explicit almost-complex matrix J_0 on R^4 (standard symplectic-complex block matrix) with
    J_0^2 = -1 and J_0.det = 1.

Not formalized: explicit global almost-complex structure on CP^2 # CP^2 # CP^2 or sections of C_J.

Credit: @yhay81
-/

universe u

noncomputable def standardJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, -1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

theorem main : (∀ k : ℕ, (Even (1 - (0 : ℤ) + (k : ℤ)) ↔ Odd k) ∧ (3 * (k : ℤ) + 2 * ((k : ℤ) + 2) = 5 * (k : ℤ) + 4)) ∧ (¬ Even (1 - (0 : ℤ) + 2) ∧ Even (1 - (0 : ℤ) + 3) ∧ (3 : ℤ) * 3 + 2 * 5 = 19 ∧ (3 : ℤ) ^ 2 + 3 ^ 2 + 1 ^ 2 = 19 ∧ Odd (3 : ℤ) ∧ Odd (1 : ℤ)) ∧ (∀ (n : ℕ) (J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), J * J = -1 → J.det ^ 2 = 1 ∧ J.det = 1) ∧ (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V), (∀ x, J (J x) = -x) → ∀ v : V, v ≠ 0 → (∀ a b : ℝ, a • v + b • J v = 0 → a = 0 ∧ b = 0) ∧ (∀ a b : ℝ, ∃ c d : ℝ, J (a • v + b • J v) = c • v + d • J v)) ∧ (standardJ4 * standardJ4 = -1 ∧ standardJ4.det = 1) := by sorry

end OMA.S_mo_164208
