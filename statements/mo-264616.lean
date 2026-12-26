import Mathlib

/-! Scoped answer for MathOverflow 264616 in the case of sl2 and the projective line.
The Verma embedding of weight -n-2 into weight n corresponds on the big cell to the
(n+1)-st derivative. On polynomial functions on the big cell the sequence is exact
with kernel of dimension n+1. On the punctured plane surjectivity fails. -/

open Polynomial

namespace OMA.S_mo_264616

theorem main : ∀ n : ℕ,
    (Function.Surjective (fun p : ℂ[X] => derivative^[n + 1] p) ∧
      (∀ p : ℂ[X], derivative^[n + 1] p = 0 ↔ p ∈ Polynomial.degreeLT ℂ (n + 1)) ∧
      Module.finrank ℂ (Polynomial.degreeLT ℂ (n + 1)) = n + 1) ∧
    ¬ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ ∧
      ∀ z : ℂ, z ≠ 0 → iteratedDeriv (n + 1) f z = z⁻¹ := by
  sorry

end OMA.S_mo_264616
