import Mathlib

/-!
# Morita's `p`-Adic Gamma Function: Functional Equation, Units, and Wilson's Congruence

Source: https://mathoverflow.net/questions/506002 (question body on the
`p`-adic analogue of the Lang–Rohrlich conjecture for Morita's `p`-adic `Γ`
function, and comment mentioning the Gross–Koblitz formula).

Define the exact algebraic core of Morita's `p`-adic Gamma function at positive
integers `n` by
`moritaFact p n = (-1 : ℤ) ^ n * ∏ k ∈ (Finset.Ico 1 n).filter (fun k ↦ ¬ p ∣ k), (k : ℤ)`.
This statement formalizes three exact theorems for every prime `p`:
1. **Functional equation:** for all `n ≥ 1`,
   `moritaFact p (n + 1) = (if p ∣ n then -1 else -(n : ℤ)) * moritaFact p n`.
2. **Unit in `ℤ_[p]` (coprimality to `p`):** for all `n : ℕ`,
   `¬ (p : ℤ) ∣ moritaFact p n` (so Morita's function lands in `ℤ_[p]ˣ`).
3. **Value at `p` (Wilson's theorem):** `(moritaFact p p : ZMod p) = 1` for
   every prime `p` (including `p = 2`).

What is not formalized: continuous extension from `ℕ` to `ℤ_p`, the
Gross–Koblitz formula, or algebraic independence conjectures for `Γ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_506002

theorem main : ∀ (p : ℕ), Nat.Prime p → let Γ : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n * ∏ k ∈ (Finset.Ico 1 n).filter (fun k ↦ ¬ p ∣ k), (k : ℤ); (∀ n : ℕ, 1 ≤ n → Γ (n + 1) = (if p ∣ n then (-1 : ℤ) else -(n : ℤ)) * Γ n) ∧ (∀ n : ℕ, ¬ (p : ℤ) ∣ Γ n) ∧ ((Γ p : ZMod p) = 1) := by sorry

end OMA.S_mo_506002
