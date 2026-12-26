import Mathlib

namespace OMA.S_mo_512375

-- For genus two, filtering a finite model list by the first two point counts selects exactly the prescribed reciprocal quartic. Assumes the count identities and a covering list up to isomorphism. Geometry, list construction and the isogeny criterion remain external.

structure ModelData (C : Type) where
  a : C → ℤ
  b : C → ℤ
  points : C → ℤ
  points₂ : C → ℤ

theorem main : ∀ (C : Type) (D : ModelData C) (q : ℤ)
    (models : Finset C) (iso : C → C → Prop)
    (_cover : ∀ c, ∃ d ∈ models, iso c d)
    (_inv : ∀ c d, iso c d → D.a c = D.a d ∧ D.b c = D.b d)
    (_one : ∀ c, D.points c = q + 1 - D.a c)
    (_two : ∀ c, D.points₂ c = q^2 + 1 - D.a c ^ 2 + 2 * D.b c)
    (a b : ℤ) (c : C),
    (∃ d ∈ models.filter (fun d => D.points d = q + 1 - a ∧
      D.points₂ d = q^2 + 1 - a^2 + 2*b), iso c d) ↔
      D.a c = a ∧ D.b c = b := by
  sorry

end OMA.S_mo_512375
