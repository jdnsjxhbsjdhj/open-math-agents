import Mathlib

/-!
# Bounded Graded Chow Rings: Nilpotency and Looijenga Vanishing Arithmetic

Source: https://mathoverflow.net/questions/350360 (question body recalling
Looijenga's vanishing `A^k(ℳ_g) = 0` for `k ≥ g - 1` and socle `g - 2`).

1. Nilpotency in bounded `ℕ`-graded rings: let `A` be a ring with a grading
   `gr : ℕ → AddSubgroup A` obeying `a ∈ gr i → b ∈ gr j → a * b ∈ gr (i + j)`.
   If `gr k = ⊥` for all `k ≥ m` (modeling `A^k(ℳ_g) = 0` for `k ≥ g - 1`!),
   then every element `x ∈ gr d` of positive degree `d ≥ 1` satisfies
   `x ^ m = 0` (so every positive-degree Chow class on `ℳ_g` is nilpotent!).
2. Looijenga degree window vs `dim ℳ_g = 3g - 3`:
   - For every `g ≥ 2`, `g - 2 < 3 * g - 3` (socle strictly below `dim ℳ_g`).
   - For `g = 2`: `g - 1 = 1` (so `A^k(ℳ_2) = 0` for all `k ≥ 1`, giving `A^k = 0`
     except `k = 0`!).
   - For `g = 3`: `g - 1 = 2`, socle degree `1`.

What is not formalized: Looijenga's vanishing theorem `A^k(ℳ_g) = 0` (`k ≥ g - 1`)
or vanishing of `A^k(ℳ_{1,n})`.

Credit: @yhay81
-/

namespace OMA.S_mo_350360

theorem main : (∀ (A : Type) [Ring A] (gr : ℕ → AddSubgroup A) (m : ℕ), 1 ≤ m → (∀ i j a b, a ∈ gr i → b ∈ gr j → a * b ∈ gr (i + j)) → (∀ k ≥ m, gr k = ⊥) → ∀ (d : ℕ) (x : A), 1 ≤ d → x ∈ gr d → x ^ m = 0) ∧ (∀ g : ℕ, 2 ≤ g → g - 2 < 3 * g - 3 ∧ (g = 2 → g - 1 = 1) ∧ (g = 3 → g - 2 = 1 ∧ g - 1 = 2)) := by sorry

end OMA.S_mo_350360
