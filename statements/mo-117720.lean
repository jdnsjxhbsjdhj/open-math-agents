import Mathlib

namespace OMA.S_mo_117720

/- Countability obstruction for once-punctured curves. Given countably many candidate types, countably many compactification automorphisms, and extension of equal-type identifications to automorphisms carrying punctures, uncountably many punctures are excluded. The arithmetic and geometric hypotheses are inputs. -/

theorem main :
    ∀ (X I G : Type) [Uncountable X] [Countable I] [Countable G]
      (act : G → X → X) (P : I → X → Prop),
      (∀ i x y, P i x → P i y → ∃ g, act g x = y) →
      ¬ Set.Countable {x | ∀ i, ¬ P i x} := by
  sorry

end OMA.S_mo_117720
