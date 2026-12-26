import Mathlib

/-!
Source: https://mathoverflow.net/questions/288737
Credit: @Kay0k1

Lang torsor mechanism for G_m and G_a: over an algebraically closed field and any q > 1 the maps x -> x^q / x on units and x -> x^q - x on the field are surjective. For q the order of a finite field this is the vanishing of torsors that makes a point presentation of BG_m and BG_a surjective on points over every finite extension. General algebraic stacks, general groups and the existence of a single presentation for all finite fields are not proved.
-/

namespace OMA.S_mo_288737

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (q : ℕ), 1 < q →
    (∀ a : Kˣ, ∃ x : Kˣ, x ^ q = a * x) ∧ (∀ a : K, ∃ x : K, x ^ q - x = a) := by
  sorry

end OMA.S_mo_288737
