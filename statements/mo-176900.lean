import Mathlib

/-!
# Undecidability of the theory of the Borel reducibility order

Source: https://mathoverflow.net/questions/176900
Credit: @bUbUsHeD
-/

namespace OMA.S_mo_176900

open FirstOrder

abbrev Cantor := ℕ → Bool

/-- Equivalence relations with Borel graph on a fixed uncountable Polish space. -/
structure BorelEquivalence where
  rel : Setoid Cantor
  borel : MeasurableSet {p : Cantor × Cantor | rel.r p.1 p.2}

instance : Preorder BorelEquivalence where
  le E F := ∃ f : Cantor → Cantor, Measurable f ∧ ∀ x y, E.rel.r x y ↔ F.rel.r (f x) (f y)
  le_refl _ := ⟨id, measurable_id, fun _ _ => Iff.rfl⟩
  le_trans _ _ _ := by
    rintro ⟨f,hf,h⟩ ⟨g,hg,k⟩
    exact ⟨g ∘ f, hg.comp hf, fun x y => (h x y).trans (k (f x) (f y))⟩

/-- A degree identifies two relations when each is Borel reducible to the other. -/
abbrev Degree := Antisymmetrization BorelEquivalence (· ≤ ·)

local instance : Language.order.Structure Degree := Language.orderStructure Degree

-- The order language has no function symbols and only one relation symbol.
local instance : Encodable (Σ n, Language.order.Functions n) := by
  change Encodable (Σ _ : ℕ, Empty)
  infer_instance

local instance : Encodable (Σ n, Language.order.Relations n) :=
  Encodable.ofEquiv Unit (Equiv.ofUnique _ _)

/-- Mathlib's prefix coding of first-order syntax followed by its effective
natural-number coding of lists, sum types, variable indices, and terms. -/
def sentenceCode (φ : Language.order.Sentence) : ℕ := Encodable.encode φ.listEncode

/-- The set of codes of closed first-order sentences true in the partial order of
Borel bireducibility degrees has no computable decision procedure. -/
theorem main : ¬ ComputablePred (fun n : ℕ =>
    ∃ φ ∈ Language.order.completeTheory Degree, sentenceCode φ = n) := by
  sorry

end OMA.S_mo_176900
