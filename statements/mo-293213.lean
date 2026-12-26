/-
Viehweg's fiber product: det(E) equivariance, canonical additivity, and Δ-bound effectiveness

Source: https://mathoverflow.net/questions/293213
Given a fibration f : X -> Y with SNC discriminant Δ ⊂ Y, r = rank f_*(m K_{X/Y}),
and desingularized r-fold fiber product f^{(r)} : X^{(r)} -> Y, Viehweg gives
a natural morphism
  (f^{(r)})^* det f_*(m K_{X/Y}) -> m K_{X^{(r)}/Y} + E^{(m)}
with E^{(m)} supported on (f^{(r)})^* Δ, and the question asks whether a
universal constant c ∈ ℕ makes c m (f^{(r)})^* Δ - E^{(m)} effective for all m ≥ 1.

We formalize the exact algebraic and divisor-theoretic theorems underlying
Viehweg's fiber-product trick and the linear-growth effectiveness criterion:
1. Exterior-power determinant map det(E) = ⋀^r E inside E^{⊗ r} (GL_r-equivariance):
   For any commutative ring R, any r : ℕ, any r-tuple of vectors
   v : Fin r -> (Fin r -> R) (modeling a point of E^{⊗ r} = H^0(X^r, ⊠ m K)),
   and any transition matrix g ∈ GL_r(R):
   - (Matrix.of v * g.val).det = (Matrix.of v).det * g.val.det (exact
     equivariance under det : GL_r -> G_m, showing the diagonal determinant
     section transforms by det f_*(m K_{X/Y})!);
   - Alternating vanishing: if v i = v j for i ≠ j, then (Matrix.of v).det = 0!
2. Relative canonical bundle additivity on the r-fold fiber product X^r:
   Summing m * K across all r factors gives ∑_{j=1}^r m * K = r * (m * K),
   and for a rank-r bundle E twisted by a line bundle L,
   det(E ⊗ L) = det(E) ⊗ L^{⊗ r} (modeled via (L^r * det(E)) and Matrix.det_smul:
   (c • M).det = c^r * M.det!).
3. Exact divisor effectiveness criterion for c m (f^{(r)})^* Δ - E^{(m)}:
   With Δ = ∑_{i=1}^s Δ_i, pullback multiplicities a_i >= 1, and error
   coefficients e_i(m) : ℕ, the difference divisor is effective
   (∀ i, e_i(m) <= c * m * a_i) whenever e_i(m) <= C_0 * m and c >= C_0!
   Conversely, if e_i(m) grows superlinearly (e.g. e(m) = m^2, a = 1), NO
   universal constant c : ℕ makes c * m >= m^2 for all m >= 1!

Not formalized: Viehweg's weak positivity theorem or checking whether the
error divisor E^{(m)} on the resolution X^{(r)} has linear growth in m.

Conventions: Explicit universe u; matrices via Matrix (Fin r) (Fin r) R;
divisor multiplicities over ℕ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_293213

universe u

theorem main : (∀ (R : Type u) [CommRing R] (r : ℕ) (v : Fin r → Fin r → R) (g : Matrix.GeneralLinearGroup (Fin r) R), (Matrix.of v * g.val).det = (Matrix.of v).det * g.val.det ∧ (∀ i j : Fin r, i ≠ j → v i = v j → (Matrix.of v).det = 0)) ∧ (∀ (R : Type u) [CommRing R] (r : ℕ) (c : R) (M : Matrix (Fin r) (Fin r) R), (c • M).det = c ^ r * M.det) ∧ (∀ (r m : ℕ) (K : ℤ), ∑ _j : Fin r, (m : ℤ) * K = (r : ℤ) * ((m : ℤ) * K)) ∧ (∀ (s C₀ c : ℕ) (a : Fin s → ℕ) (e : ℕ → Fin s → ℕ), (∀ i, 1 ≤ a i) → C₀ ≤ c → (∀ m i, 1 ≤ m → e m i ≤ C₀ * m) → ∀ m i, 1 ≤ m → e m i ≤ c * m * a i) ∧ (¬ ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → m ^ 2 ≤ c * m) := by sorry

end OMA.S_mo_293213
