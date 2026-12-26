import Mathlib

/-!
# Dimensions of the Hyperelliptic and Trigonal Loci Inside `M_g`

Source: https://mathoverflow.net/questions/187116 (question body on the
dimension of the largest subvariety of `M_g` with Zariski-dense rational
points, noting that the trigonal locus is unirational).

1. `dim M_g = 3g - 3` (`g ≥ 2`), hyperelliptic locus `dim H_g = 2g - 1`
   (`g ≥ 2`, from `2g + 2` branch points on `ℙ¹` modulo `PGL₂`), and trigonal
   locus `dim T_g = 2g + 1` (`g ≥ 3`, from Hurwitz degree `2g + 4` modulo `PGL₂`):
   - At `g = 2`, `dim H₂ = dim M₂ = 3` (every genus-`2` curve is hyperelliptic).
   - For `g ≥ 3`, `dim H_g < dim M_g` (codimension `g - 2 ≥ 1`).
   - At `g = 3` (`dim T₃ = 7 > 6`) and `g = 4` (`dim T₄ = 9 = 9`), the trigonal
     locus dominates `M_g`; for `g ≥ 5`, `dim T_g < dim M_g` (codimension `g - 4 ≥ 1`).
2. General lower bound on the maximal unirational/dense-rational-point locus
   dimension: `2g + 1 ≤ dim M_g` holds for all `g ≥ 4` (with `2g + 1 = 3g - 3`
   at `g = 4`, and asymptotic ratio `(2g + 1) / (3g - 3) → 2/3`).

What is not formalized: the Bombieri–Lang conjecture, general-type proofs for
`M_g` (`g ≥ 24`), or constructing the coarse moduli spaces `H_g, T_g, M_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_187116

theorem main : (∀ g : ℕ, 2 ≤ g → (2 * g + 2) - 3 = 2 * g - 1 ∧ (g = 2 → 2 * g - 1 = 3 * g - 3) ∧ (3 ≤ g → 2 * g - 1 < 3 * g - 3 ∧ (3 * g - 3) - (2 * g - 1) = g - 2)) ∧ (∀ g : ℕ, 3 ≤ g → (2 * g + 4) - 3 = 2 * g + 1 ∧ (g = 4 → 2 * g + 1 = 3 * g - 3) ∧ (4 ≤ g → 2 * g + 1 ≤ 3 * g - 3) ∧ (5 ≤ g → 2 * g + 1 < 3 * g - 3 ∧ (3 * g - 3) - (2 * g + 1) = g - 4)) ∧ (∀ g : ℕ, 4 ≤ g → (2 : ℚ) / 3 < (2 * (g : ℚ) + 1) / (3 * (g : ℚ) - 3)) := by sorry

end OMA.S_mo_187116
