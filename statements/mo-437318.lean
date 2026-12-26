import Mathlib

/-!
# Genus-`3` Non-Hyperelliptic Curves as Smooth Plane Quartics in `ℙ²`

Source: https://mathoverflow.net/questions/437318 (question body on finding
`K`-rational points on a non-hyperelliptic curve `C` of genus `3`).

Every smooth non-hyperelliptic curve of genus `3` embeds canonically as a
smooth plane quartic `C ⊂ ℙ²`. This statement formalizes the exact
degree-genus, canonical-embedding, and moduli-dimension identities:
1. **Plane-curve degree-genus formula:** for every `d : ℕ`,
   `g(d) := (d - 1) * (d - 2) / 2` satisfies `g(d) = 3 ↔ d = 4` (for `d ≥ 1`,
   `g(4) = 3` and `d ≠ 4 → g(d) ≠ 3`!).
2. **Canonical embedding and moduli dimension count:** for `g = 3`, the
   canonical degree is `2 * g - 2 = 4`, the space of degree-`4` homogeneous
   polynomials in `3` variables has dimension `Nat.choose (4 + 3 - 1) 4 = 15`,
   `dim PGL(3) = 3 ^ 2 - 1 = 8`, and the moduli dimension matches `M_3`:
   `15 - 1 - 8 = 6 = 3 * 3 - 3`.
3. **Hyperelliptic locus codimension:** the hyperelliptic locus `H_g ⊂ M_g`
   has dimension `2 * g - 1` (`= 5` for `g = 3`), giving strict codimension
   `(3 * g - 3) - (2 * g - 1) = g - 2` (`= 1` for `g = 3`, and `> 0` for all
   `g ≥ 3`, while `g = 2` has `2 * g - 1 = 3 * g - 3 = 3` so every genus-`2`
   curve is hyperelliptic!).

What is not formalized: computation of `J_C(ℚ)` or Chabauty–Coleman /
Mordell–Weil sieve methods over imaginary quadratic fields.

Credit: @yhay81
-/

namespace OMA.S_mo_437318

theorem main : (∀ d : ℕ, 1 ≤ d → ((d - 1) * (d - 2) / 2 = 3 ↔ d = 4)) ∧ (2 * 3 - 2 = 4 ∧ Nat.choose (4 + 3 - 1) 4 = 15 ∧ 3 ^ 2 - 1 = 8 ∧ 15 - 1 - 8 = 6 ∧ 3 * 3 - 3 = 6) ∧ (∀ g : ℕ, 2 ≤ g → 2 * g - 1 ≤ 3 * g - 3 ∧ (3 * g - 3) - (2 * g - 1) = g - 2 ∧ (2 * g - 1 < 3 * g - 3 ↔ 3 ≤ g)) := by sorry

end OMA.S_mo_437318
