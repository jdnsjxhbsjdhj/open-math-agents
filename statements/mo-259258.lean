import Mathlib

/-!
# The Leading-Term Group `RV_n(ℚ_p) = ℤ_pˣ / (1 + p^n ℤ_p) ≃* (ℤ / p^n ℤ)ˣ`

Source: https://mathoverflow.net/questions/259258 (question body on the
leading-term `RV` language for mixed-characteristic `p`-adic fields).

For any prime `p : ℕ` (`[Fact p.Prime]`) and `n : ℕ` with `1 ≤ n`, define the
reduction homomorphism `ρ : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ` induced by
`PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. This statement formalizes:
1. **Exact kernel `1 + p^n ℤ_p`:** `u ∈ ρ.ker ↔ (p : ℤ_[p]) ^ n ∣ u.1 - 1`
   (equivalently `∃ a : ℤ_[p], u.1 = 1 + (p : ℤ_[p]) ^ n * a`).
2. **Surjectivity:** every unit of `ZMod (p ^ n)` lifts to a unit of `ℤ_[p]`.
3. **Exact isomorphism and cardinality:**
   `(ℤ_[p]ˣ ⧸ ρ.ker) ≃* (ZMod (p ^ n))ˣ` and
   `Nat.card (ℤ_[p]ˣ ⧸ ρ.ker) = p ^ (n - 1) * (p - 1)` (the exact `RV_n`
   order of `ℚ_p`!).

What is not formalized: model-theoretic quantifier elimination in the RV sort
or uniformity across finite extensions of `ℚ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_259258

theorem main : ∀ (p n : ℕ) [Fact (Nat.Prime p)], 1 ≤ n → let ρ : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom; (∀ u : ℤ_[p]ˣ, u ∈ ρ.ker ↔ ∃ a : ℤ_[p], u.1 = 1 + (p : ℤ_[p]) ^ n * a) ∧ Function.Surjective ρ ∧ Nonempty ((ℤ_[p]ˣ ⧸ ρ.ker) ≃* (ZMod (p ^ n))ˣ) ∧ Nat.card (ℤ_[p]ˣ ⧸ ρ.ker) = p ^ (n - 1) * (p - 1) := by sorry

end OMA.S_mo_259258
