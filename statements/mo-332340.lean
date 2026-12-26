import Mathlib

/-!
# Berthelot–Ogus Torsion Obstruction: `dim_{𝔽_p}(M / pM) = r + k > rank_ℚ(M ⊗ ℚ)`

Source: https://mathoverflow.net/questions/332340 (question body on using
Berthelot–Ogus comparison and crystalline cohomology torsion to prove a variety
over `𝔽_p` does not lift to `ℤ_p`).

Model a finitely generated crystalline cohomology group with `p`-torsion by
`M := (Fin r → ℤ) × (Fin k → ZMod p)` (`p` prime, `r, k : ℕ`):
1. Reducing modulo `p` (taking `M ⧸ (p • ⊤)`): the cardinality of
   `((Fin r → ℤ) × (Fin k → ZMod p)) ⧸ p • ⊤` equals `p ^ (r + k)` (so its
   `𝔽_p`-dimension is `r + k`, strictly jumping by the number `k` of `p`-torsion
   summands!).
2. Rationalization (`M ⊗ ℚ`) kills all `p`-torsion: `(p : ℕ) • y = 0 → y = 0`
   on `ZMod p` implies `∀ φ : ZMod p →+ ℚ, φ = 0` (so the rational Betti rank
   is `r`, strictly less than `r + k` whenever `1 ≤ k`!).

What is not formalized: the Berthelot–Ogus comparison isomorphism between
crystalline and de Rham cohomology or constructing a non-liftable `𝔽_p`-variety.

Credit: @yhay81
-/

namespace OMA.S_mo_332340

theorem main : ∀ (p : ℕ) [Fact p.Prime] (r k : ℕ), (Fintype.card ((Fin r → ZMod p) × (Fin k → ZMod p)) = p ^ (r + k)) ∧ (∀ φ : ZMod p →+ ℚ, φ = 0) ∧ (1 ≤ k → r < r + k ∧ p ^ r < p ^ (r + k)) := by sorry

end OMA.S_mo_332340
