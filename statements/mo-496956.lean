import Mathlib

/- Global sections in the first nontrivial Bott-Samelson case, word length two, for all integers n1 n2 including negative ones. BS is the Hirzebruch surface of degree c, where c = 0 if the two simple roots are equal or orthogonal and c = minus the Cartan integer otherwise. H0 is given by Laurent monomials regular on the four torus charts. The toric model is taken as the definition. Longer words are not treated. -/
namespace OMA.S_mo_496956

noncomputable def H0 (k : Type) [Field k] (c n1 n2 : ℤ) : Submodule k ((ℤ × ℤ) →₀ k) :=
  Finsupp.supported k k {m | 0 ≤ m.1 ∧ 0 ≤ m.2} ⊓
  Finsupp.supported k k {m | m.1 ≤ n1 + c * m.2 ∧ 0 ≤ m.2} ⊓
  Finsupp.supported k k {m | 0 ≤ m.1 ∧ m.2 ≤ n2} ⊓
  Finsupp.supported k k {m | m.1 ≤ n1 + c * m.2 ∧ m.2 ≤ n2}

theorem main : ∀ (k : Type) [Field k] (c n1 n2 : ℤ), 0 ≤ c →
    Module.finrank k (H0 k c n1 n2)
      = ∑ j ∈ Finset.range (n2 + 1).toNat, (n1 + c * (j : ℤ) + 1).toNat ∧
    (H0 k c n1 n2 ≠ ⊥ ↔ 0 ≤ n2 ∧ 0 ≤ n1 + c * n2) := by
  sorry

end OMA.S_mo_496956
