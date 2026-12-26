import Mathlib

/- Two-term cancellation for a split filtered differential. An invertible complementary block can be removed by explicit chain maps and a contracting homotopy, leaving the nearby-to-vanishing differential. This does not construct a V-filtration or identify the geometric pullback. -/
namespace OMA.S_mo_358005


theorem main : ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (partialMap : A →+ B)
    (u : C ≃+ D) (v : C →+ B),
    let F : A × C → B × D := fun x => (partialMap x.1 + v x.2, u x.2)
    ∃ (p : B × D →+ B) (H : B × D →+ A × C),
      (∀ b, p (b,0) = b) ∧ (∀ x, p (F x) = partialMap x.1) ∧
      (∀ x, x - (x.1,0) = H (F x)) ∧ (∀ y, y - (p y,0) = F (H y)) := by
  sorry

end OMA.S_mo_358005
