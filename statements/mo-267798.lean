import Mathlib

/- Conditional periodic homology invariance for a surjective map of folded mixed complexes. A relative contraction for b anticommuting with the periodic term B makes every relative cycle a boundary. Every cycle downstairs lifts to a cycle and boundaries are reflected on cycles. No such contraction is constructed for coherent sheaves on quotient stacks. -/
namespace OMA.S_mo_267798

theorem main : ∀ (C D : Type) [AddCommGroup C] [AddCommGroup D]
    (b B h : C →+ C) (d : D →+ D) (p : C →+ D),
    Function.Surjective p →
    (∀ x, p (b x + B x) = d (p x)) →
    (∀ x, b (b x + B x) + B (b x + B x) = 0) →
    (∀ x, p x = 0 → b (h x) + h (b x) = x) →
    (∀ x, p x = 0 → B (h x) + h (B x) = 0) →
    (∀ x, p x = 0 → p (h x) = 0) →
    (∀ y, d y = 0 → ∃ x, p x = y ∧ b x + B x = 0) ∧
    (∀ x, b x + B x = 0 → ((∃ y, d y = p x) ↔ ∃ z, b z + B z = x)) := by
  sorry

end OMA.S_mo_267798
