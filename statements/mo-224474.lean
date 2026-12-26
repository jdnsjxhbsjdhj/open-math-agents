import Mathlib

namespace OMA.S_mo_224474

/- Conditional period criterion for the displayed volume. In an even degree commutative real cohomology algebra, suppose an integral multiple of the WP class differs from a reference class by a boundary, and integration kills its ideal. An integral reference top period then gives an explicit rational volume. No compactification, boundary estimates or integrality for WP are assumed proved. -/
theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (P : A →ₗ[ℝ] ℝ)
      (w c e : A) (m d : ℕ) (z : ℤ), d ≠ 0 →
      (d : ℝ) • w = c + e → (∀ a, P (e*a) = 0) → P (c^m) = z →
      P (w^m) = ((z : ℚ) / (d : ℚ)^m : ℚ) := by
  sorry

end OMA.S_mo_224474
