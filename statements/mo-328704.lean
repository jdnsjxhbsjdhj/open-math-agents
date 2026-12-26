import Mathlib

namespace OMA.S_mo_328704

/- The two-term Laurent mirror potential x + 1/x has logarithmic critical equation x² = 1. Its quadratic Jacobi algebra in pair coordinates splits by evaluation at ±1 when 2 is invertible. In characteristic two the augmentation kernel consists of square-zero elements and is nonzero. This computes the two fibers algebraically, without a mirror equivalence. -/
def prodJ {K : Type} [Field K] (x y : K × K) : K × K :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1)

def ev {K : Type} [Field K] (x : K × K) := (x.1+x.2, x.1-x.2)

theorem main : ∀ (K : Type) [Field K],
    (∀ x y : K × K, ev (prodJ x y) = ev x * ev y) ∧
    ((2 : K) ≠ 0 → Function.Bijective (ev (K := K))) ∧
    ((2 : K) = 0 → (∃ x : K × K, x ≠ 0 ∧ ev x = 0) ∧
      ∀ x : K × K, ev x = 0 → prodJ x x = 0) := by sorry

end OMA.S_mo_328704
