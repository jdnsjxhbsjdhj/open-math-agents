import Mathlib

/- Frobenius obstruction in the additive group of extension classes. If a positive iterate of a class is equal to the original nonzero class, no iterate splits. This applies to periodic classes under pullback when zero detects splitting. No bundle or curve realizing such a class is constructed. -/
namespace OMA.S_mo_381045

theorem main :
    ∀ (E : Type) [AddCommGroup E] (F : E →+ E) (x : E) (d : ℕ),
      0 < d → x ≠ 0 → F^[d] x = x → ∀ n : ℕ, F^[n] x ≠ 0 := by
  sorry

end OMA.S_mo_381045
