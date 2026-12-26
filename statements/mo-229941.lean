import Mathlib

/-!
Source: https://mathoverflow.net/questions/229941
Credit: @Kay0k1

For trivial coefficients, continuous left-invariant homogeneous one-cocycles correspond uniquely to continuous additive characters of a topological group. This compares the two bar descriptions in degree one only, without a model structure.
-/

namespace OMA.S_mo_229941

theorem main :
  ∀ {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (F : G × G → A),
    (Continuous F ∧ (∀ g x y, F (g*x,g*y) = F (x,y)) ∧
      (∀ x y z, F (x,y) + F (y,z) = F (x,z))) ↔
    ∃! f : G → A, Continuous f ∧ (∀ x y, f (x*y) = f x + f y) ∧
      ∀ x y, F (x,y) = f (x⁻¹*y) := by
  sorry

end OMA.S_mo_229941
