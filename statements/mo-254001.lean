import Mathlib

/- The topological mechanism behind surjectivity of the specialization map. Let p from E to S lift homotopies of paths with prescribed bottom and sides (the Serre condition on squares), and let S be simply connected, for instance a disk. Let the special fibre X0 be a retract of the total space E up to homotopy, as properness provides over a small disk. Then every loop of E at a point x of a fibre is homotopic to a loop inside that fibre, so the fundamental group of the fibre at x maps onto that of E, and composing with the retraction r gives a surjective specialization homomorphism from the fundamental group of the fibre to that of X0 at r x. A smooth proper family over a disk satisfies the lifting hypothesis by the Ehresmann theorem, which is not formalized here; singular fibres of a degeneration generally violate it. -/
namespace OMA.S_mo_254001

open scoped unitInterval

def SquareLifting {E S : Type} [TopologicalSpace E] [TopologicalSpace S] (p : C(E, S)) : Prop :=
  ∀ (H : C(I × I, S)) (bottom : C(I, E)) (left right : C(I, E)),
    (∀ s, p (bottom s) = H (0, s)) → (∀ t, p (left t) = H (t, 0)) → (∀ t, p (right t) = H (t, 1)) →
    left 0 = bottom 0 → right 0 = bottom 1 →
    ∃ G : C(I × I, E), (∀ x, p (G x) = H x) ∧ (∀ s, G (0, s) = bottom s) ∧
      (∀ t, G (t, 0) = left t) ∧ (∀ t, G (t, 1) = right t)

def fibreIncl {E S : Type} [TopologicalSpace E] [TopologicalSpace S] (p : C(E, S)) (b : S) : C(p ⁻¹' {b}, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem main : ∀ (E S X0 : Type) [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace X0]
    (p : C(E, S)) (i : C(X0, E)) (r : C(E, X0)), SquareLifting p → SimplyConnectedSpace S →
    r.comp i = ContinuousMap.id X0 → (i.comp r).Homotopic (ContinuousMap.id E) →
    ∀ (b : S) (x : p ⁻¹' {b}),
      Function.Surjective (FundamentalGroup.map (fibreIncl p b) x) ∧
      Function.Surjective ((FundamentalGroup.map r x.1).comp (FundamentalGroup.map (fibreIncl p b) x)) := by
  sorry

end OMA.S_mo_254001
