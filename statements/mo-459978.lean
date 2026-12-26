import Mathlib

/- Collapse of a bounded monodromy filtration for zero monodromy. Injectivity and surjectivity of the zero maps between opposite graded pieces are expressed on representatives. This leaves only the central grade. Weight purity of that grade is external. -/
namespace OMA.S_mo_459978



theorem main : ∀ (V : Type) [AddCommGroup V] (F : ℤ → AddSubgroup V),
    Monotone F → (∃ l, F l = ⊥) → (∃ u, F u = ⊤) →
    (∀ i : ℤ, 0 < i →
      (∀ x ∈ F i, (0 : V) ∈ F (-i - 1) → x ∈ F (i - 1)) ∧
      (∀ y ∈ F (-i), ∃ x ∈ F i, y - (0 : V) ∈ F (-i - 1))) →
    F (-1) = ⊥ ∧ F 0 = ⊤ := by
  sorry

end OMA.S_mo_459978
