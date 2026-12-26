import Mathlib

/- Abstract divisor model of the function field comparison in additive notation. For a surjective valuation map with local units as kernel, the quotient by principal ideles and units maps bijectively to divisor classes. No topological density or number field reciprocity assertion. -/
namespace OMA.S_mo_431034

theorem main : ∀ (I D : Type) [AddCommGroup I] [AddCommGroup D]
    (v : I →+ D) (P U : AddSubgroup I), Function.Surjective v →
    (∀ x, x ∈ U ↔ v x = 0) →
    Function.Surjective (fun x : I => (QuotientAddGroup.mk (v x) : D ⧸ P.map v)) ∧
    ∀ x y : I, ((QuotientAddGroup.mk (v x) : D ⧸ P.map v) =
      QuotientAddGroup.mk (v y) ↔ ∃ p ∈ P, ∃ u ∈ U, x = y + p + u) := by
  sorry

end OMA.S_mo_431034
