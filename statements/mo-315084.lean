import Mathlib

/-!
# Order of `SL_2(𝔽_q)` and Principal Congruence Filtration of `SL_2(ℤ_p)`

Source: https://mathoverflow.net/questions/315084 (question body on Galois
extensions of `ℚ(μ_{p^∞})` with Galois group isomorphic to `SL_2(ℤ_p)`).

This statement formalizes two exact pillars for `SL_2`:
1. **Exact order of `SL_2(F)`:** for every finite field `F` with cardinality
   `q = Fintype.card F`, `Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1)`.
2. **Principal congruence subgroup tower in `SL_2(ℤ_[p])`:** for every prime
   `p` and `n : ℕ`, the reduction map
   `red n := Matrix.SpecialLinearGroup.map (PadicInt.toZModPow n) : SL_2(ℤ_[p]) →* SL_2(ZMod (p ^ n))`
   has normal kernel `Γ(p^n)` satisfying `Γ(p^(n + 1)) ≤ Γ(p^n)` for all `n : ℕ`.

What is not formalized: Ohtani–Blondeau lifts of nearly extraordinary Galois
representations or profinite Iwasawa modules over `ℤ_p⟦SL_2(ℤ_p)⟧`.

Credit: @yhay81
-/

namespace OMA.S_mo_315084

theorem main : (∀ (F : Type) [Field F] [Fintype F], Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = Fintype.card F * (Fintype.card F ^ 2 - 1)) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ), let red : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ n)) := fun _ ↦ Matrix.SpecialLinearGroup.map (PadicInt.toZModPow n); (red n).ker.Normal ∧ (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (n + 1))).ker ≤ (red n).ker) := by sorry

end OMA.S_mo_315084
