import Mathlib

namespace OMA.S_mo_138451

/- Algebraic obstruction to recovering quantization from commutative contexts alone. Reversing multiplication preserves precisely the same commuting subsets and their restricted products, while reversing the commutator. In a ring without additive two-torsion the two brackets differ on every noncommuting pair. No topos morphism is constructed. -/

theorem main :
    ∀ (R : Type) [Ring R] (rev : R → R → R), (∀ x y, rev x y = y * x) →
      (∀ a : R, a + a = 0 → a = 0) →
      (∀ S : Set R, (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) ↔
        ((∀ x ∈ S, ∀ y ∈ S, rev x y = rev y x) ∧
         (∀ x ∈ S, ∀ y ∈ S, rev x y = x * y))) ∧
      ∀ x y, rev x y - rev y x = -(x * y - y * x) ∧
        (rev x y - rev y x = x * y - y * x ↔ x * y = y * x) := by
  sorry

end OMA.S_mo_138451
