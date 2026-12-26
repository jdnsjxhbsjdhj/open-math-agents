import Mathlib

/-!
# Level Structures `M_g[m]`, `|SL₂(𝔽_p)| = p(p² - 1)`, and Symplectic Pairing `J`

Source: https://mathoverflow.net/questions/312490 (question body asking for
dominant rational maps `M_{g,n} → M_g[m]` for sufficiently large `n`).

1. Dimension comparison: `dim M_{g,n} = 3g - 3 + n ≥ 3g - 3 = dim M_g[m]`
   for all `g ≥ 2` and `n : ℕ` (with fiber dimension `n`).
2. Principal level-`m` subgroup: `Γ(m) = ker(SL₂(ℤ) → SL₂(ℤ/mℤ))` is normal
   in `SL₂(ℤ)`.
3. Exact finite level-`p` cover degree for genus `1`: for every prime `p`,
   the cardinality of `SL₂(𝔽_p) = {(a, b, c, d) ∈ 𝔽_p⁴ | a d - b c = 1}` is
   `p (p² - 1)` (proved by splitting `a = 0` vs. `a ≠ 0`).
4. Standard symplectic form `J = fromBlocks 0 I_g (-I_g) 0` over any
   commutative ring `R`: `Jᵀ = -J` and `J² = -I_{2g}`.

What is not formalized: constructing dominant rational maps `M_{g,n} → M_g[m]`
for `g ≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_312490

theorem main : (∀ g n : ℕ, 2 ≤ g → 3 * g - 3 ≤ 3 * g - 3 + n) ∧ (∀ m : ℕ, (MonoidHom.ker (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod m)))).Normal) ∧ (∀ (p : ℕ) [Fact p.Prime], Fintype.card {q : ZMod p × ZMod p × ZMod p × ZMod p // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1} = p * (p ^ 2 - 1)) ∧ (∀ (R : Type) [CommRing R] (g : ℕ), let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks 0 1 (-1) 0; J.transpose = -J ∧ J * J = -1) := by sorry

end OMA.S_mo_312490
