import Mathlib

/- Orthogonality in a glued perverse t structure at the level of mapping groups. Closed and open contributions vanish in positive degrees. Recollement exactness then kills all positive homotopy groups of maps between heart objects. Degree zero maps inject into the open term when the closed term vanishes there. Exactness and local bounds are inputs. -/
namespace OMA.S_mo_436258

theorem main : ∀ (C M U : ℕ → Type)
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (M n)] [∀ n, AddCommGroup (U n)]
    (i : ∀ n, C n →+ M n) (j : ∀ n, M n →+ U n),
    (∀ n x, j n x = 0 ↔ ∃ y, i n y = x) →
    (∀ n, 0 < n → ∀ x : C n, x = 0) →
    (∀ n, 0 < n → ∀ x : U n, x = 0) →
    (∀ n, 0 < n → Subsingleton (M n)) ∧
    (Function.Injective (j 0) ↔ ∀ y, i 0 y = 0) := by
  sorry

end OMA.S_mo_436258
