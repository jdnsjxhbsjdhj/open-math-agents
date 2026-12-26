import Mathlib

/- Finite function Hopf algebras on the cyclic four-group and Klein group. A four-point relabeling identifies underlying complex algebras, but no bijection intertwines group coproducts. This obstructs Hopf identification, without deciding arbitrary comodule equivalence. -/
namespace OMA.S_mo_459645

theorem main :
    Nonempty ((ZMod 4 → ℂ) ≃+* ((ZMod 2 × ZMod 2) → ℂ)) ∧
      ¬ ∃ e : (ZMod 2 × ZMod 2) ≃ ZMod 4,
        ∀ (f : ZMod 4 → ℂ) x y, f (e (x + y)) = f (e x + e y) := by
  sorry

end OMA.S_mo_459645
