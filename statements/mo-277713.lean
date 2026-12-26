import Mathlib

/-!
Source: https://mathoverflow.net/questions/277713
Credit: @Kay0k1

Exact criterion for vanishing of boundary H¹ from the four adjacent maps in the stated long exact sequence. No geometric computation of the maps.
-/

namespace OMA.S_mo_277713

theorem main :
  ∀ {A B C D E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E]
    (f : A →+ B) (g : B →+ C) (h : C →+ D) (k : D →+ E),
    (∀ b, g b = 0 ↔ ∃ a, f a = b) →
    (∀ c, h c = 0 ↔ ∃ b, g b = c) →
    (∀ d, k d = 0 ↔ ∃ c, h c = d) →
    (Subsingleton C ↔ Function.Surjective f ∧ Function.Injective k) := by
  sorry

end OMA.S_mo_277713
