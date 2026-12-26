import Mathlib

/- Descent of good Frobenius polynomial data on varying opens. Local values lie in the images of injective coefficient maps. Agreement after projection to common coefficients on overlaps yields a unique global family and conversely. No construction of an etale sheaf or purity criterion. -/
namespace OMA.S_mo_358904

theorem main : ∀ (P L E : Type) (K : L → Type) (good : L → P → Prop)
    (emb : ∀ l, E → K l) (F : ∀ l, P → K l),
    (∀ l, Function.Injective (emb l)) → (∀ p, ∃ l, good l p) →
    ((∀ l m p, good l p → good m p →
      ∃ c, emb l c = F l p ∧ emb m c = F m p) ↔
      ∃! C : P → E, ∀ l p, good l p → emb l (C p) = F l p) := by
  sorry

end OMA.S_mo_358904
