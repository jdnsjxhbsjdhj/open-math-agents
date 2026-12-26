import Mathlib

/- Explicit geometry of the full level-3 modular curve X(3) via the Hesse
pencil x^3 + y^3 + z^3 - 3 μ x y z = 0. Over any field K of characteristic ≠ 3,
the Jacobian singularity system has a nonzero solution iff μ^3 = 1 (the finite
cusps); the degree-12 j-invariant map j(μ) = 27 μ^3 (μ^3 + 8)^3 / (μ^3 - 1)^3
satisfies the exact ramification identity
27 t (t + 8)^3 - 1728 (t - 1)^3 = 27 (t^2 - 20 t - 8)^2,
and the order-2 automorphism τ(μ) = (μ + 2)/(μ - 1) of P^1 is an involution
preserving j(μ). Does not construct the algebraic stack M̄(3) itself. -/
namespace OMA.S_mo_338975

def hesseJ {K : Type*} [Field K] (μ : K) : K :=
  27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 / (μ ^ 3 - 1) ^ 3

def hesseTau {K : Type*} [Field K] (μ : K) : K :=
  (μ + 2) / (μ - 1)

theorem main :
    (∀ {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (μ : K),
      (∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        3 * (x ^ 2 - μ * y * z) = 0 ∧
        3 * (y ^ 2 - μ * x * z) = 0 ∧
        3 * (z ^ 2 - μ * x * y) = 0) ↔ μ ^ 3 = 1) ∧
    (∀ (t : ℚ),
      27 * t * (t + 8) ^ 3 - 1728 * (t - 1) ^ 3 = 27 * (t ^ 2 - 20 * t - 8) ^ 2) ∧
    (∀ {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (μ : K), μ ≠ 1 →
      hesseTau (hesseTau μ) = μ) ∧
    (∀ {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (μ : K),
      μ ≠ 1 → μ ^ 3 ≠ 1 → (hesseTau μ) ^ 3 ≠ 1 →
      hesseJ (hesseTau μ) = hesseJ μ) := by
  sorry

end OMA.S_mo_338975
