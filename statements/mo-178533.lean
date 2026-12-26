import Mathlib

namespace OMA.S_mo_178533

/- Assume a modular Jacobian has a surjective quotient to A and an isogeny from A onto a nontrivial elliptic group. If the based curve image generates the Jacobian, the composite on the curve is nonconstant. Existence of the quotient, generation and the Galois-to-isogeny step are inputs. -/

theorem main : ∀ (X J A E : Type) [AddCommGroup J] [AddCommGroup A] [AddCommGroup E]
    [Nontrivial E] (ι : X → J) (o : X) (q : J →+ A) (f : A →+ E),
    ι o = 0 → AddSubgroup.closure (Set.range ι) = ⊤ →
    Function.Surjective q → Function.Surjective f →
    ∃ x : X, f (q (ι x)) ≠ f (q (ι o)) := by sorry

end OMA.S_mo_178533
