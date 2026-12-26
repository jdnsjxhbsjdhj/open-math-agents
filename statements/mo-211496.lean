import Mathlib

namespace OMA.S_mo_211496

/-!
# Cohomology of based loop spaces Omega S^n, Poincare series, and contractibility of R^n

Source: https://mathoverflow.net/q/211496 (question body asks for H^*(Map_*(M, S^n); Z_2)
for manifolds M other than S^n and for an explanation of F. Cohen's homology calculation of
Omega^{n+1}_phi Sigma^{n+1} X; comment [C0] notes that M = R^n is contractible and that
Map_*(S^1 x R, S^n) ~= Omega S^n, though writing degrees divisible by n instead of n - 1).

Formalized here are the exact algebraic, homotopy-theoretic, and generating-function results:
(1) exact Poincare series of Omega S^n ~= J(S^{n-1}) for n >= 2 (correcting comment [C0]'s
    off-by-one degree typo from n to n - 1): the geometric series sum_{k >= 0} t^{k(n-1)}
    converges to (1 - t^{n-1})^{-1} for |t| < 1, with exact finite telescoping identity
    (1 - t^{n-1}) * sum_{k=0}^N t^{k(n-1)} = 1 - t^{(N+1)(n-1)}, and Betti rank 1 in degree d
    iff (n - 1) | d;
(2) exact contractibility of R^n (confirming comment [C0]): for every continuous map
    f : (Fin n -> R) -> X, the straight-line homotopy H(s, x) = f(s * x) connects the
    constant map f(0) to f;
(3) exact based loop-space groupoid laws on Path x_0 x_0: left identity, right identity,
    associativity, and inverse up to path homotopy (forming the H-space / group structure
    pi_1(X, x_0) = pi_0(Omega X));
(4) exact degree positivity n - 1 >= 1 iff n >= 2 (contrasting connected Omega S^n for n >= 2
    with disconnected Omega S^1 having pi_0 = Z).

Not formalized: F. Cohen's Dyer-Lashof algebra computation of H_*(Omega^{n+1} Sigma^{n+1} X; Z_p).

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (t : ℝ), 2 ≤ n → |t| < 1 → HasSum (fun k : ℕ => t ^ (k * (n - 1))) (1 - t ^ (n - 1))⁻¹ ∧ ∀ N : ℕ, (1 - t ^ (n - 1)) * (∑ k ∈ Finset.range (N + 1), t ^ (k * (n - 1))) = 1 - t ^ ((N + 1) * (n - 1))) ∧ (∀ (n d : ℕ), 2 ≤ n → ((∃ k : ℕ, d = k * (n - 1)) ↔ (n - 1) ∣ d)) ∧ (∀ (n : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) (f : C(Fin n → ℝ, X)), f 0 = x₀ → ∃ H : C(unitInterval × (Fin n → ℝ), X), (∀ x, H (0, x) = x₀) ∧ (∀ x, H (1, x) = f x)) ∧ (∀ (X : Type) [TopologicalSpace X] (x₀ : X) (γ₁ γ₂ γ₃ : Path x₀ x₀), ((Path.refl x₀).trans γ₁).Homotopic γ₁ ∧ (γ₁.trans (Path.refl x₀)).Homotopic γ₁ ∧ ((γ₁.trans γ₂).trans γ₃).Homotopic (γ₁.trans (γ₂.trans γ₃)) ∧ (γ₁.trans γ₁.symm).Homotopic (Path.refl x₀)) ∧ (∀ n : ℕ, 1 ≤ n - 1 ↔ 2 ≤ n) := by sorry

end OMA.S_mo_211496
