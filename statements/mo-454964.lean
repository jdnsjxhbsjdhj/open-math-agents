import Mathlib

/-!
Source: https://mathoverflow.net/questions/454964
Credit: @Kay0k1

Finite wedge model with additive ranks and additive local classes. Each generator has K-rank at most mod-p rank. Characterize exactly which classes have an equal-rank wedge and construct one by deleting acyclic factors when all positive-rank factors are sharp. No realization theorem for arbitrary spectra.
-/

namespace OMA.S_mo_454964

theorem main :
  ∀ (G L : Type) [AddCommMonoid L] (k b : G → ℕ) (loc : G → L),
    (∀ g, k g ≤ b g) → (∀ g, k g = 0 → loc g = 0) →
    ∀ x : List G,
    ((∃ y : List G, (y.map loc).sum = (x.map loc).sum ∧ (y.map k).sum = (y.map b).sum) ↔
      ∃ y : List G, (y.map loc).sum = (x.map loc).sum ∧ ∀ g ∈ y, k g = b g) ∧
    ((∀ g ∈ x, k g = 0 ∨ k g = b g) →
      ∃ y : List G, (y.map loc).sum = (x.map loc).sum ∧ ∀ g ∈ y, k g = b g) := by
  sorry

end OMA.S_mo_454964
