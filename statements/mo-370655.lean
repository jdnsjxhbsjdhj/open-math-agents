import Mathlib

namespace OMA.S_mo_370655

/- Local divisor class model. Given a canonical class K in an additive divisor group and the subgroup P of principal divisors, the least positive principal multiple divides exactly the principal multiples and is unchanged by principal twists. The geometric identification with reflexive powers is outside this calculation. -/

theorem main :
    ∀ (D : Type) [AddCommGroup D] (P : AddSubgroup D) (K : D),
      (∃ n : ℕ, 0 < n ∧ n • K ∈ P) →
      ∃ r : ℕ, 0 < r ∧ ∀ E ∈ P, ∀ n : ℕ, n • (K + E) ∈ P ↔ r ∣ n := by
  sorry

end OMA.S_mo_370655
