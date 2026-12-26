import Mathlib

/-!
# Torsion in `PGL₂(𝔽_p[1/t])` and the `PGL₂` Action on `ℙ¹`

Source: https://mathoverflow.net/questions/172102 (question body contrasting
torsion-free Schottky groups with arithmetic subgroups such as `PGL₂(𝔽[1/t])`,
which have torsion).

For any nontrivial commutative ring `R`:
1. Order-`2` torsion in `PGL₂(R)`: the matrix `S = ![![0, 1], ![1, 0]]` is
   invertible (`S² = I`) and is not a scalar multiple `c • I` of the identity.
2. Order-`3` torsion in `PGL₂(R)`: the matrix `T = ![![0, -1], ![1, -1]]`
   satisfies `T³ = I`, and neither `T` nor `T²` is a scalar multiple `c • I`.
3. Infinite `p`-torsion unipotent subgroup in characteristic `p`: for every
   prime `p` and every `a : Polynomial (ZMod p)`, the matrix
   `U a = ![![1, a], ![0, 1]]` satisfies `U a * U b = U (a + b)`, `U a ^ p = 1`,
   and `U a` is scalar iff `a = 0` (so `𝔽_p[X]` embeds as a `p`-torsion subgroup
   of `PGL₂(𝔽_p[X])`).
4. Scalar matrices `c • I` act trivially on homogeneous coordinates `(x, y)`
   up to scaling: `(c • I) *ᵥ ![x, y] = c • ![x, y]`.

What is not formalized: Mumford curve uniformization `Ω/Γ` or the quotient
of the Bruhat–Tits tree `B/Γ`.

Credit: @yhay81
-/

namespace OMA.S_mo_172102

theorem main : (∀ (R : Type) [CommRing R] [Nontrivial R], let S : Matrix (Fin 2) (Fin 2) R := ![![0, 1], ![1, 0]]; let T : Matrix (Fin 2) (Fin 2) R := ![![0, -1], ![1, -1]]; S * S = 1 ∧ (¬ ∃ c : R, S = c • (1 : Matrix (Fin 2) (Fin 2) R)) ∧ T ^ 3 = 1 ∧ (¬ ∃ c : R, T = c • (1 : Matrix (Fin 2) (Fin 2) R)) ∧ (¬ ∃ c : R, T ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) R))) ∧ (∀ (p : ℕ) [Fact p.Prime], let U : Polynomial (ZMod p) → Matrix (Fin 2) (Fin 2) (Polynomial (ZMod p)) := fun a ↦ ![![1, a], ![0, 1]]; (∀ a b, U a * U b = U (a + b)) ∧ (∀ a, U a ^ p = 1) ∧ (∀ a, (∃ c : Polynomial (ZMod p), U a = c • 1) ↔ a = 0)) ∧ (∀ (R : Type) [CommRing R] (c x y : R), (c • (1 : Matrix (Fin 2) (Fin 2) R)).mulVec ![x, y] = c • ![x, y]) := by sorry

end OMA.S_mo_172102
