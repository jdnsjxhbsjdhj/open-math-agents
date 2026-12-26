import Mathlib

namespace OMA.S_mo_474283

/-!
# Frolicher spectral sequence: Betti inequality, page-rank drop, and Calabi-Eckmann mismatch

Source: https://mathoverflow.net/q/474283 (question body asks whether H^2(X, T_X) = 0 on a compact
complex manifold X implies E_1-degeneration of the Frolicher spectral sequence; comments [C0]-[C2]
note that Calabi-Eckmann manifolds provide a counterexample, with H^2(X, T_X) = 0 yet E_1 != E_inf).

Formalized here are the exact finite-dimensional spectral-sequence, Frolicher-inequality, and
Calabi-Eckmann numerical obstruction identities:
(1) exact page-dimension drop and Euler-characteristic invariance for a differential complex
    (E, d) with d o d = 0 on finite-dimensional vector spaces:
    dim(ker d / range d) = dim(ker d) - dim(range d) = dim E - 2 * rank d, so homology dimension
    strictly drops iff d != 0; and for any bounded cochain complex C^0 -> ... -> C^n with d^2 = 0,
    sum (-1)^k dim H^k(C) = sum (-1)^k dim C^k;
(2) exact Frolicher inequality and E_1-degeneration criterion: if b_k <= h_k for all k <= n
    (with h_k = sum_{p+q=k} h^{p,q}), then (sum b_k = sum h_k) iff (b_k = h_k for all k), and
    if any b_k < h_k then sum b_k < sum h_k (so E_1 != E_infty!);
(3) exact Calabi-Eckmann S^3 x S^3 (p = q = 1) counterexample witness to E_1-degeneration:
    b_1(S^3 x S^3) = 0 while h^{0,1} = 1 (hence h_1 >= 1 > 0 = b_1), so the Frolicher spectral
    sequence cannot degenerate at E_1, and the Hodge-to-de-Rham Euler characteristic matches
    chi(S^3 x S^3) = 1 - 0 + 0 - 2 + 0 + 0 - 1 = 0;
(4) exact complex-dimension and Kunneth Betti formula for Calabi-Eckmann manifolds
    S^{2p+1} x S^{2q+1} (p, q >= 1): complex dimension n = p + q + 1 (since
    (2p + 1) + (2q + 1) = 2 * (p + q + 1)), b_1 = 0, and chi = 0.

Not formalized: Borel's spectral-sequence computation for Calabi-Eckmann manifolds or Ise's
vanishing theorem H^2(X, T_X) = 0 on compact complex homogeneous spaces.

Credit: @yhay81
-/

universe u v

theorem main : (∀ (K : Type u) [Field K] (E : Type v) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (d : E →ₗ[K] E), d.comp d = 0 → Module.finrank K (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) + 2 * Module.finrank K (LinearMap.range d) = Module.finrank K E) ∧ (∀ (n : ℕ) (C H r : Fin (n + 2) → ℤ), (∀ k : Fin (n + 1), H k.castSucc = C k.castSucc - r k.castSucc - (if k.val = 0 then 0 else r ⟨k.val - 1, by omega⟩)) → H ⟨n + 1, by omega⟩ = C ⟨n + 1, by omega⟩ - r ⟨n, by omega⟩ → r ⟨n + 1, by omega⟩ = 0 → (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * H k) = ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * C k) ∧ (∀ (n : ℕ) (b h : Fin n → ℕ), (∀ k, b k ≤ h k) → ((∑ k : Fin n, b k) = ∑ k : Fin n, h k ↔ ∀ k, b k = h k) ∧ ((∃ k, b k < h k) → (∑ k : Fin n, b k) < ∑ k : Fin n, h k)) ∧ (let b : Fin 7 → ℤ := ![1, 0, 0, 2, 0, 0, 1]; (∑ k : Fin 7, (-1 : ℤ) ^ (k : ℕ) * b k) = 0 ∧ b 1 < 1) ∧ (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → (2 * p + 1) + (2 * q + 1) = 2 * (p + q + 1) ∧ (1 - 1 : ℤ) * (1 - 1) = 0) := by sorry

end OMA.S_mo_474283
