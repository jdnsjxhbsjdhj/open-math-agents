import Mathlib

namespace OMA.S_mo_309727

-- An explicit count for classes separated by finitely many integral Frobenius traces. Bounding each of d eigenvalues by R gives at most (2dR+1)^m classes. Integrality, a separating test set and a uniform integer radius are additional inputs, so this is conditional.

theorem main : ∀ {C : Type} [Fintype C] (m d R : ℕ)
    (tr : C → Fin m → ℤ) (ev : C → Fin m → Fin d → ℂ),
    Function.Injective tr →
    (∀ c i, (tr c i : ℂ) = ∑ j, ev c i j) →
    (∀ c i j, ‖ev c i j‖ ≤ (R : ℝ)) →
    Fintype.card C ≤ (2 * d * R + 1) ^ m := by
  sorry

end OMA.S_mo_309727
