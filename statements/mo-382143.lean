import Mathlib

/- Local collision mechanism only. In a domain specializing to a field of characteristic p, a nontrivial p-th root collapses to one. Its displacement divides p via the geometric sum. This does not realize the root in an elliptic surface Picard group. -/
namespace OMA.S_mo_382143

theorem main : ∀ (R k : Type) [CommRing R] [IsDomain R] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (φ : R →+* k) (ζ : R),
    ζ ^ p = 1 → ζ ≠ 1 → φ ζ = 1 ∧ ζ - 1 ∣ (p : R) := by
  sorry

end OMA.S_mo_382143
