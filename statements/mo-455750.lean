import Mathlib

/- A ZFC case of co-well-poweredness of accessible categories (mo-455750).

The post asks for the large cardinal strength of the assertion that every accessible category is
co-well-powered. The theorem says that no large cardinals are needed when cokernel pairs exist:
if C is accessible, for some regular cardinal, and every morphism f has a pushout of f along
itself, then C is co-well-powered, i.e. the epimorphisms out of each object form a set up to
isomorphism. In Mathlib this is the assertion that the opposite category is well-powered.

C is large and locally small, and accessible is meant with respect to small sets. -/
namespace OMA.S_mo_455750

open CategoryTheory Limits

theorem main : ∀ (C : Type 1) [Category.{0} C] [IsAccessibleCategory.{0} C]
    [∀ (X Y : C) (f : X ⟶ Y), HasPushout f f], WellPowered.{0} Cᵒᵖ := by
  sorry

end OMA.S_mo_455750
