import Mathlib

namespace OMA.S_mo_220850

/- Post-collapse classification for a language of disjoint unary predicates indexed by naturals. Each named fibre is countably infinite. The unnamed residual type has arbitrary multiplicity and two presentations are isomorphic exactly when their residual sets are equipotent. No forcing semantics or general classification is asserted. -/
def named {A : ℕ → Type} {R : Type} (n : ℕ) : (Σ i, A i) ⊕ R → Prop
  | .inl a => a.1 = n
  | .inr _ => False

theorem main : ∀ (A B : ℕ → Type) [∀ i, Countable (A i)] [∀ i, Infinite (A i)]
    [∀ i, Countable (B i)] [∀ i, Infinite (B i)] (R S : Type),
    (∃ e : ((Σ i, A i) ⊕ R) ≃ ((Σ i, B i) ⊕ S),
      ∀ n x, named n x ↔ named n (e x)) ↔ Nonempty (R ≃ S) := by sorry

end OMA.S_mo_220850
