import Mathlib

/- A conditional criterion for most generic in a finite packet ordered by inclusion of finite Whittaker supports. A unique maximal member exists exactly when one member realizes every occurring model and no other member does. No representation theoretic realization is assumed proved. -/
namespace OMA.S_mo_342927

theorem main : ∀ (P W : Type) [Fintype P] (supp : P → Finset W),
    (∃! p, ∀ q, supp p ⊆ supp q → supp q ⊆ supp p) ↔
    ∃! p, ∀ w, (∃ q, w ∈ supp q) → w ∈ supp p := by
  sorry

end OMA.S_mo_342927
