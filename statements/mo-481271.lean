import Mathlib

/- Algebraic and arithmetic obstructions separating l-adic and p-adic / coherent Riemann-Hilbert formalisms. For distinct primes l != p: (1) there is no ring homomorphism from Z_l to Z_p (since p is a unit in Z_l but not in Z_p); (2) for any prime l, there is no ring homomorphism from Q_l to Q (Q_l is uncountable while Q is countable, and field homomorphisms are injective); and (3) over any field K of characteristic p, multiplication by l on the additive group G_a(K) is bijective (trivial l-torsion, obstructing an Artin-Schreier-style l-torsion sequence for G_a when l != p). Caveat: this formalizes the coefficient-ring and G_a-torsion obstructions, without defining l-adic perverse sheaves or D-modules. -/
namespace OMA.S_mo_481271

theorem main : ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime],
    l ≠ p →
    (IsEmpty (ℤ_[l] →+* ℤ_[p]))
    ∧ (IsEmpty (ℚ_[l] →+* ℚ))
    ∧ (∀ (K : Type) [Field K] [CharP K p],
        Function.Bijective (fun x : K => (l : K) * x)) := by
  sorry

end OMA.S_mo_481271
