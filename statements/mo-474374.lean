import Mathlib

/- Product mapping complexes in the strict dg model. Cohomology of an arbitrary product is computed componentwise, via surjectivity on cycles and an exact boundary criterion for equality of classes. This covers the mapping complex step only, without higher limits or colimits. -/
namespace OMA.S_mo_474374

theorem main : ∀ (I : Type) (A B C : I → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    (d : ∀ i, A i →+ B i) (e : ∀ i, B i →+ C i),
    (∀ i a, e i (d i a) = 0) →
    ∀ (R : ∀ i, B i → Prop),
    (∀ i, ∃ b, e i b = 0 ∧ R i b) →
    (∀ i x y, R i x → R i y → ∃ a, x - y = d i a) →
    ∃ x : ∀ i, B i, (∀ i, e i (x i) = 0 ∧ R i (x i)) ∧
      ∀ y : ∀ i, B i, (∀ i, R i (y i)) →
        (∀ i, e i (y i) = 0) ∧ ∃ a : ∀ i, A i, x - y = fun i => d i (a i) := by
  sorry

end OMA.S_mo_474374
