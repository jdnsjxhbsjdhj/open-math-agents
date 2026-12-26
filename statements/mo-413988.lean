import Mathlib

/-! Global generation of Kaehler differentials along algebra maps, in affine form.
Part one: if forms generate the differentials of A over R, their images generate the differentials
of B over R exactly when A to B is formally unramified. Closed immersions, etale maps and finite
unramified maps (for instance an unramified Albanese map) are therefore all allowed, and
unramifiedness is also necessary. Part two: for a pushout C of A and B over R (affine product),
the images of generators of the two factors generate the differentials of C. -/

namespace OMA.S_mo_413988

theorem main :
    (∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      (ι : Type) (ω : ι → KaehlerDifferential R A),
      Submodule.span A (Set.range ω) = ⊤ →
      (Submodule.span B (Set.range fun i => KaehlerDifferential.map R R A B (ω i)) = ⊤ ↔
        Algebra.FormallyUnramified A B)) ∧
    (∀ (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
      [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
      [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R A B C]
      (ι κ : Type) (ω : ι → KaehlerDifferential R A) (η : κ → KaehlerDifferential R B),
      Submodule.span A (Set.range ω) = ⊤ → Submodule.span B (Set.range η) = ⊤ →
      Submodule.span C (Set.range (fun i => KaehlerDifferential.map R R A C (ω i)) ∪
        Set.range (fun j => KaehlerDifferential.map R R B C (η j))) = ⊤) := by
  sorry

end OMA.S_mo_413988
