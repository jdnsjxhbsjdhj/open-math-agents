import Mathlib

namespace OMA.S_mo_301705

/-!
# Cohomological vanishing, Poincare duality concentration, and affine Morse index n

Source: https://mathoverflow.net/q/301705 (question body asks whether vanishing H^i(X, L) = 0
for all i > k and all rational local systems implies X is rationally homotopy equivalent to a
k-dimensional CW-complex, motivated by Artin vanishing and Morse theory on smooth affine
varieties of complex dimension n).

Formalized here are the exact algebraic and Morse-theoretic foundations of this setup:
(1) exact Euler-characteristic bound under vanishing above degree k: if b_i = 0 for all i > k,
    then chi = sum_{i=0}^k (-1)^i b_i and |chi| <= sum_{i=0}^k b_i;
(2) exact Poincare-duality middle-degree concentration: if b_{2n - i} = b_i for all i <= 2n
    and b_i = 0 for all i > n, then b_i = 0 for every i != n and chi = (-1)^n b_n;
(3) exact holomorphic quadratic Morse model on C^n ~= R^{2n}: for positive weights c_j > 0,
    f(x, y) = sum_j c_j (x_j^2 - y_j^2) is harmonic (sum (f_{x_j x_j} + f_{y_j y_j}) = 0),
    has unique critical point (0, 0), and has exactly n positive and n negative Hessian
    eigenvalues (Morse index exactly n, matching CW cells of dimension <= n);
(4) exact cohomological vanishing above degree k for any cochain complex truncated above k
    (i.e. C^i = 0 for i > k forces every cocycle in degree i > k to vanish).

Not formalized: rational homotopy equivalence to a k-dimensional CW-complex for smooth
algebraic varieties with vanishing twisted cohomology.

Credit: @yhay81
-/

theorem main : (∀ (N k : ℕ) (b : ℕ → ℕ), k ≤ N → (∀ i : ℕ, k < i → b i = 0) → (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (b i : ℤ)) = ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (b i : ℤ) ∧ |∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (b i : ℤ)| ≤ ∑ i ∈ Finset.range (k + 1), (b i : ℤ)) ∧ (∀ (n : ℕ) (b : ℕ → ℕ), (∀ i : ℕ, i ≤ 2 * n → b (2 * n - i) = b i) → (∀ i : ℕ, n < i → b i = 0) → (∀ i : ℕ, i ≤ 2 * n → i ≠ n → b i = 0) ∧ (∑ i ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ i * (b i : ℤ)) = (-1 : ℤ) ^ n * (b n : ℤ)) ∧ (∀ (n : ℕ) (c : Fin n → ℝ), (∀ j : Fin n, 0 < c j) → (∀ (x y : Fin n → ℝ) (j : Fin n), deriv (deriv (fun s : ℝ => c j * (s ^ 2 - y j ^ 2))) (x j) = 2 * c j ∧ deriv (deriv (fun t : ℝ => c j * (x j ^ 2 - t ^ 2))) (y j) = -2 * c j ∧ deriv (deriv (fun s : ℝ => c j * (s ^ 2 - y j ^ 2))) (x j) + deriv (deriv (fun t : ℝ => c j * (x j ^ 2 - t ^ 2))) (y j) = 0 ∧ 0 < 2 * c j ∧ -2 * c j < 0) ∧ (∀ (x y : Fin n → ℝ), ((∀ j : Fin n, 2 * c j * x j = 0 ∧ -2 * c j * y j = 0) ↔ x = 0 ∧ y = 0))) ∧ (∀ (k : ℕ) (C : ℕ → Type) [∀ i, AddCommGroup (C i)] (d : ∀ i, C i →+ C (i + 1)), (∀ i, k < i → Subsingleton (C i)) → ∀ i, k < i → ∀ z : C i, d i z = 0 → z = 0) := by sorry

end OMA.S_mo_301705
