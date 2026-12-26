import Mathlib

namespace OMA.S_mo_346248

/- Degree two, p = 0, for a reduced pair of points. If degree one evaluations generate the first fiber but fail to separate the pair, while degree two evaluations separate it, a section lies outside the span of all products. This gives a nonzero K₀,₂ class under the stated evaluation hypotheses. Higher p and nonreduced divisors are outside scope. -/
theorem main :
    ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (a b : V →ₗ[K] K) (c d : W →ₗ[K] K)
      (mul : V → V → W),
      (∀ x y, c (mul x y) = a x * a y) →
      (∀ x y, d (mul x y) = b x * b y) →
      (∃ x, a x = 1) → (¬ ∃ x, a x = 0 ∧ b x = 1) →
      (∃ z, c z = 0 ∧ d z = 1) →
      ∃ z, z ∉ Submodule.span K {w | ∃ x y, mul x y = w} := by
  sorry

end OMA.S_mo_346248
