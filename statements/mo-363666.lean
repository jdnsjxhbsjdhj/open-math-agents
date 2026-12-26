import Mathlib

/-!
Source: https://mathoverflow.net/questions/363666
Credit: @Kay0k1

Boundary calculation for the tame finite-monodromy curve slice model.
Assume the middle-extension stalk is inertia invariants, T has finite
order dividing m, Frobenius preserves invariants and its d-th power on the
nearby space is scalar. Compute the stalk as the image of the orbit sum
and prove the exact Frobenius absolute-value identity there. No geometric
reduction for general character sheaves is asserted.
-/

namespace OMA.S_mo_363666

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T F : V →ₗ[ℂ] V)
    (m d : ℕ) (c : ℂ), 0 < m → 0 < d →
    (∀ v, (T ^ m) v = v) → (∀ v, T v = v → T (F v) = F v) →
    (∀ v, (F ^ d) v = c • v) →
    let P := fun v => ∑ i ∈ Finset.range m, (T ^ i) v
    (∀ v, T v = v ↔ ∃ w, P w = v) ∧
    (∀ v, ∃ w, P w = F (P v)) ∧
    ∀ (v : V) (z : ℂ), P v ≠ 0 → F (P v) = z • P v → ‖z‖ ^ d = ‖c‖ := by
  sorry

end OMA.S_mo_363666
