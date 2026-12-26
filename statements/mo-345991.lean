import Mathlib

namespace OMA.S_mo_345991

/-!
# MSU maximal torus U(1)^n -> SU(n+1), Chern classes, and Novikov/Milnor degrees

Source: https://mathoverflow.net/q/345991 (question body states Novikov's theorem
MSU_* (x) Z[1/2] ~= Z[1/2][y_2, y_4, ...] with deg y_i = 2i and asks about the
primitive subalgebra PH_*(MSU; F_p) ~= F_p[y_i | i != p^t - 1, i >= 2]; comment [C0]
points to the maximal torus map (CP^infty)^{wedge n} -> MSU classifying
L_1 + ... + L_n + (L_1 (x) ... (x) L_n)^v - (n+1) via U(1)^n -> SU(n+1)).

Formalized here are the exact algebraic and geometric foundations of the maximal torus map
and the Novikov/Milnor degree conditions:
(1) U(1)^n -> SU(n+1) maximal torus embedding: for unit complex numbers z_1, ..., z_n,
    setting z_{n+1} = (prod_i z_i)^{-1} yields |z_{n+1}| = 1 and prod_{j=0}^n z_j = 1;
(2) for formal Chern roots t_1, ..., t_n in any commutative ring R, extending by
    t_{n+1} = -sum_i t_i gives sum_{j=0}^n t_j = 0, so the total Chern polynomial
    prod_{j=0}^n (1 + t_j X) satisfies c_0 = 1, c_1 = 0, and the Newton identity
    2 c_2 + sum_{j=0}^n t_j^2 = 0 (showing the SU bundle structure at the level of
    Chern classes);
(3) invertibility of 2 at every odd prime p: IsUnit (2 : ZMod p) for prime p != 2
    (basis of localizing at odd primes for MSU_* (x) Z[1/2]);
(4) exact characterization of the excluded Milnor indices i = p^t - 1: for prime p and
    i : N, (exists t, i = p^t - 1) <-> (exists t, i + 1 = p^t), and for i = 2 the
    exclusion holds iff p = 3 (matching y_2 surviving at every prime p != 3).

Not formalized: the Adams spectral sequence computation of MSU_* (x) Z[1/2] or the
joint injectivity of the maximal torus pullback on H^*(MSU; F_p).

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (z : Fin n → ℂ), (∀ i : Fin n, ‖z i‖ = 1) → ‖(∏ i : Fin n, z i)⁻¹‖ = 1 ∧ (∏ i : Fin n, z i) * (∏ i : Fin n, z i)⁻¹ = 1) ∧ (∀ (n : ℕ) (t : Fin n → ℤ), let t' : Fin (n + 1) → ℤ := Fin.snoc t (-∑ i : Fin n, t i); let P : Polynomial ℤ := ∏ j : Fin (n + 1), (1 + Polynomial.C (t' j) * Polynomial.X); (∑ j : Fin (n + 1), t' j = 0) ∧ P.coeff 0 = 1 ∧ P.coeff 1 = 0 ∧ 2 * P.coeff 2 + ∑ j : Fin (n + 1), t' j ^ 2 = 0) ∧ (∀ p : ℕ, Nat.Prime p → p ≠ 2 → IsUnit (2 : ZMod p)) ∧ (∀ (p i : ℕ), Nat.Prime p → ((∃ t : ℕ, i = p ^ t - 1) ↔ ∃ t : ℕ, i + 1 = p ^ t)) ∧ (∀ p : ℕ, Nat.Prime p → ((∃ t : ℕ, 2 + 1 = p ^ t) ↔ p = 3)) := by sorry

end OMA.S_mo_345991
