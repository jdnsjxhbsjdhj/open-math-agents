import Mathlib

/-!
# Supersingularity of `j = 0` for `p ≡ 2 (mod 3)` and Infinitude of `p`-Adic Discs

Source: https://mathoverflow.net/questions/497041 (question body on the
`p`-adic distribution of `j`-invariants with formal CM, noting `j = 0` is
supersingular whenever `p ≡ 2 (mod 3)`).

1. Deuring's supersingularity criterion for `j = 0`: for every prime `p` with
   `p % 3 = 2`, the cubing map `x ↦ x ^ 3` is a **bijection** on `ZMod p`, and
   the affine elliptic curve `E : y² = x³ + 1` has **exactly `p`** `𝔽_p`-points
   (hence `p + 1` projective points and trace `a_p = 0`, so `E` is supersingular!).
2. Every open `p`-adic disc `{x : ℚ_[p] | ‖x - c‖ < r}` (`r > 0`) is infinite.

What is not formalized: determining whether the locus `ℱ_p ⊆ ℚ_p` of
`j`-invariants with potential formal CM contains any `p`-adic disc.

Credit: @yhay81
-/

namespace OMA.S_mo_497041

theorem main : ∀ (p : ℕ) [Fact p.Prime], (p % 3 = 2 → Function.Bijective (fun x : ZMod p ↦ x ^ 3) ∧ Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + 1} = p) ∧ (∀ (c : ℚ_[p]) (r : ℝ), 0 < r → Set.Infinite {x : ℚ_[p] | ‖x - c‖ < r}) := by sorry

end OMA.S_mo_497041
