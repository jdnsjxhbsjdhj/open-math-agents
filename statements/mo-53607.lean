import Mathlib

/-!
# Units of `ℤ` and `ℤ[1/n]` (Base Global Units for `A_{g,d,n}`)

Source: https://mathoverflow.net/questions/53607 (question body noting that
`Γ(A_{g,1,1}, 𝒪*) = {±1}` and suggesting `ℤ[1/n]` as the base ring for level `n`).

1. Base case `n = 1`: `ℤˣ` consists solely of `{1, -1}` (`∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1`)
   and has exact cardinality `Fintype.card ℤˣ = 2`.
2. Level-`n` base `ℤ[1/n] = Localization.Away (n : ℤ)` (`n ≥ 1`):
   - Every prime factor `p ∣ n` becomes a unit in `Localization.Away (n : ℤ)`.
   - Every prime `q` coprime to `n` (`Nat.Coprime q n`) is **not** a unit in
     `Localization.Away (n : ℤ)` (so the unit group of `ℤ[1/n]` is generated
     by `-1` and the prime divisors of `n`!).

What is not formalized: computing `Γ(A_{g,d,n}, 𝒪*)` for the coarse moduli
space of polarized abelian schemes over `ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_53607

theorem main : ((∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1) ∧ Fintype.card ℤˣ = 2) ∧ (∀ (n : ℕ), 1 ≤ n → (∀ p : ℕ, p ∣ n → IsUnit (algebraMap ℤ (Localization.Away (n : ℤ)) (p : ℤ))) ∧ (∀ q : ℕ, q.Prime → Nat.Coprime q n → ¬ IsUnit (algebraMap ℤ (Localization.Away (n : ℤ)) (q : ℤ)))) := by sorry

end OMA.S_mo_53607
