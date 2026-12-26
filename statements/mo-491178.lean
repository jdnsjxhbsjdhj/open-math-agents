import Mathlib

/- Galois and degree-theoretic mechanics of l-prime alterations and base change. For a prime l: (1) every finite group G (modeling Gal(L/K)) admits a Sylow l-subgroup H with l not dividing [G:H] (yielding an l-prime intermediate extension); (2) in any tower of finite field extensions K <= F <= E, l does not divide [E:K] iff l divides neither [F:K] nor [E:F]; (3) any finite product of positive degrees coprime to l is coprime to l (stability of l-prime alterations under composition); and (4) any l-prime extension and l-power extension have coprime degrees. Caveat: this formalizes the l-prime degree and Sylow reduction core, without Gabber's l-prime alteration theorem itself or regular models of varieties over global function fields. -/
namespace OMA.S_mo_491178

theorem main : ∀ (l : ℕ) [Fact l.Prime],
    (∀ (G : Type) [Group G] [Fintype G],
      ∃ (H : Subgroup G), IsPGroup l H ∧ ¬ l ∣ H.index)
    ∧ (∀ (K F E : Type) [Field K] [Field F] [Field E]
        [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
        [FiniteDimensional K F] [FiniteDimensional F E],
        ¬ l ∣ Module.finrank K E ↔ ¬ l ∣ Module.finrank K F ∧ ¬ l ∣ Module.finrank F E)
    ∧ (∀ (s : Finset ℕ), (∀ d ∈ s, ¬ l ∣ d) → ¬ l ∣ ∏ d ∈ s, d)
    ∧ (∀ (d n : ℕ), ¬ l ∣ d → Nat.Coprime d (l ^ n)) := by
  sorry

end OMA.S_mo_491178
