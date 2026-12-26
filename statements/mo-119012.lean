import Mathlib

/- Conditional Moore associator detection in additive stable mapping groups. Three exact cofiber segments keep a sphere class nonzero after bottom inclusion and two quotient pullbacks, even with either sign. The stable stem input, splitting and identification with the actual associator are hypotheses or outside this lemma. -/
namespace OMA.S_mo_119012

theorem main :
    ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
      [AddCommGroup C] [AddCommGroup D]
      (i : A →+ B) (q : B →+ C) (r : C →+ D),
      (∀ a, i a = 0 ↔ ∃ x, a = 3 • x) →
      (∀ b, q b = 0 ↔ ∃ x, b = 3 • x) →
      (∀ c, r c = 0 ↔ ∃ x, c = 3 • x) →
      (∀ b : B, 3 • b = 0) → (∀ c : C, 3 • c = 0) →
      ∀ (α : A), (¬ ∃ x, α = 3 • x) →
      ∀ l t : D, (l - t = r (q (i α)) ∨ t - l = r (q (i α))) → l ≠ t := by
  sorry

end OMA.S_mo_119012
