import Mathlib

/- Finite group propagation in a Borel-Moore localization sequence. For an exact segment A to B to C of abelian groups the middle term is finite if both neighbors are finite. Iteration handles finite strata in degrees of finiteness. Motivic exactness and the exceptional degrees are outside the claim. -/
namespace OMA.S_mo_388561


theorem main : ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite C] (f : A →+ B) (g : B →+ C),
    (∀ b, g b = 0 ↔ ∃ a, f a = b) → Finite B := by
  sorry

end OMA.S_mo_388561
