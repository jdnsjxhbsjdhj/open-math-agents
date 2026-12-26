import Mathlib

namespace OMA.S_mo_100140

/-!
# Twisted Dirac operator for SO(p,q) bundles: Lie algebra, indefinite trace form, and chirality

Source: https://mathoverflow.net/q/100140 (question body considers a 4D twisted Dirac operator
D = gamma^mu (d_mu + A_mu) for an SO(p,q) connection A_mu and asks whether the index formula
ind(D) = -(1/(8 pi^2)) int F wedge F is well defined for non-compact SO(p,q); comment [C0] notes
the formula is missing the A-hat genus factor).

Formalized here are the exact Lie-algebraic, Chern-Weil trace-form, Clifford-chirality, and
Atiyah-Singer degree-4 polynomial identities:
(1) exact closure of the Lie algebra so(p, q) = {A : A^T * eta + eta * A = 0} (where eta is a
    symmetric involution eta^T = eta, eta^2 = 1) under the commutator bracket [A, B] = A B - B A,
    plus exact tracelessness Tr(A) = 0 for every A in so(p, q);
(2) exact contrast between the definite trace form of compact SO(n) and the indefinite trace form
    of non-compact SO(1, 1) and SO(2, 1): for every real skew matrix A (A^T = -A),
    Tr(A^2) = -sum_{i,j} A_{ij}^2 <= 0 (vanishing iff A = 0), whereas for the boost generator
    B = [[0, 1], [1, 0]] in so(1, 1) (eta = diag(1, -1)), Tr(B^2) = 2 > 0 (so the Chern-Weil form
    Tr(F wedge F) is indefinite for non-compact SO(p, q)!);
(3) exact 4D Clifford chirality property: if four matrices gamma_0, gamma_1, gamma_2, gamma_3
    satisfy the Euclidean Clifford relations gamma_i^2 = 1 and gamma_i gamma_j = -gamma_j gamma_i
    (i != j), then gamma_5 = gamma_0 gamma_1 gamma_2 gamma_3 satisfies gamma_5^2 = 1 and
    anticommutes with every gamma_i (gamma_5 gamma_i = -gamma_i gamma_5), yielding the chiral
    splitting Delta^+ oplus Delta^-;
(4) exact degree-4 term of A-hat(M) * ch(E) for a 4-manifold (confirming [C0]): writing
    A-hat = 1 - p_1 / 24 and ch = r + c_1 + ch_2, the degree-4 component equals
    ch_2 - (r / 24) * p_1, which equals ch_2 = -(1/(8 pi^2)) int Tr(F wedge F) only when
    p_1 = 0 (or r = 0).

Not formalized: Fredholm index theory on non-compact-structure-group bundles or infinite-dimensional
analytic index identities on closed spin 4-manifolds.

Credit: @yhay81
-/

universe u

open scoped Matrix

theorem main : (∀ (n : ℕ) (η A B : Matrix (Fin n) (Fin n) ℝ), ηᵀ = η → η * η = 1 → Aᵀ * η + η * A = 0 → Bᵀ * η + η * B = 0 → (A * B - B * A)ᵀ * η + η * (A * B - B * A) = 0 ∧ Matrix.trace A = 0) ∧ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = -A → Matrix.trace (A * A) = -∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 ∧ Matrix.trace (A * A) ≤ 0 ∧ (Matrix.trace (A * A) = 0 ↔ A = 0)) ∧ (let η : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, -1]]; let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]; ηᵀ = η ∧ η * η = 1 ∧ Bᵀ * η + η * B = 0 ∧ Matrix.trace (B * B) = 2) ∧ (∀ (R : Type u) [Ring R] (γ : Fin 4 → R), (∀ i, γ i * γ i = 1) → (∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) → let γ5 := γ 0 * γ 1 * γ 2 * γ 3; γ5 * γ5 = 1 ∧ ∀ i, γ5 * γ i = -(γ i * γ5)) ∧ (∀ (r p1 ch2 : ℝ), (1 * ch2 + (-p1 / 24) * r) = ch2 - (r / 24) * p1 ∧ ((ch2 - (r / 24) * p1 = ch2) ↔ r = 0 ∨ p1 = 0)) := by sorry

end OMA.S_mo_100140
