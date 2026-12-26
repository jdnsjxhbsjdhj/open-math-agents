import Mathlib

/- Very ampleness of paracanonical bundles K + eta on curves of gonality larger than 2l, for eta of order dividing l (mo-477852). The curve is encoded by its divisor theory: the group of divisors on a set of points, the subgroup of principal divisors, and h^0 satisfying Riemann-Roch with canonical divisor K of degree 2g-2. Very ampleness is the standard criterion h^0(K+eta-A-B) = h^0(K+eta) - 2 for all points A, B. A general curve of genus g has gonality floor((g+3)/2), so the hypothesis holds for every nontrivial l-torsion eta once g >= 4l-1. -/
namespace OMA.S_mo_477852

/-- Degree of a divisor. -/
def deg {P : Type} (D : P →₀ ℤ) : ℤ := D.sum fun _ n => n

theorem main :
    ∀ (P : Type) (Prin : AddSubgroup (P →₀ ℤ)) (h : (P →₀ ℤ) → ℕ) (K η : P →₀ ℤ) (g l : ℕ),
      (∀ D ∈ Prin, deg D = 0) →
      (∀ D, h D ≠ 0 ↔ ∃ E : P →₀ ℤ, (∀ p, 0 ≤ E p) ∧ D - E ∈ Prin) →
      (∀ D, (h D : ℤ) - (h (K - D) : ℤ) = deg D + 1 - g) →
      deg K = 2 * (g : ℤ) - 2 →
      -- gonality larger than 2l: two distinct effective divisors of degree at most 2l are never linearly equivalent
      (∀ E F : P →₀ ℤ, (∀ p, 0 ≤ E p) → (∀ p, 0 ≤ F p) → E - F ∈ Prin → deg E ≤ 2 * (l : ℤ) → E = F) →
      0 < l → deg η = 0 → η ∉ Prin → l • η ∈ Prin →
      ∀ A B : P, h (K + η - Finsupp.single A 1 - Finsupp.single B 1) + 2 = h (K + η) := by
  sorry

end OMA.S_mo_477852
