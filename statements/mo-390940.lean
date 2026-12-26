import Mathlib

/- Symmetric unknot quantum dimension in the hook product convention. The product of quantum ratios equals the finite q-Pochhammer quotient with framing factor (q/a)^r, over any field with invertible parameters. The hook evaluation is input, with no knot invariant construction or trefoil evaluation. -/
namespace OMA.S_mo_390940


theorem main : ∀ (K : Type) [Field K] (a q : K), a ≠ 0 → q ≠ 0 → ∀ r : ℕ,
    (∏ i ∈ Finset.range r, (a*q^i - (a*q^i)⁻¹) / (q^(i+1) - (q^(i+1))⁻¹)) =
    (q/a)^r * ((∏ i ∈ Finset.range r, (1 - a^2*q^(2*i))) /
      (∏ i ∈ Finset.range r, (1 - q^(2*(i+1))))) := by
  sorry

end OMA.S_mo_390940
