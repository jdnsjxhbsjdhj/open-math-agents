import Mathlib

/-!
# Ash–Stevens Mod-`ℓ` Modular Form Weight Window and `θ`-Twist Periodicity

Source: https://mathoverflow.net/questions/427982 (question body recalling
Serre–Tate, Jochnowitz, and Ash–Stevens: mod-`ℓ` systems of Hecke eigenvalues
of weight `k ≥ 2` occur up to `θ`-twist in weight `2 ≤ k' ≤ ℓ + 1`).

For any prime `ℓ` (`Fact ℓ.Prime`):
1. Fermat periodicity of `θ`-twists on Hecke eigenvalues `a : ℕ → ZMod ℓ`:
   for every `n : ℕ` with `(n : ZMod ℓ) ≠ 0`, `(n : ZMod ℓ) ^ (ℓ - 1) = 1`,
   and hence `(n : ZMod ℓ) ^ (j + (ℓ - 1)) * a n = (n : ZMod ℓ) ^ j * a n`
   for every `j : ℕ`.
2. Weight reduction into the Ash–Stevens window `[2, ℓ + 1]`: for every
   `k ≥ 2`, there exists `k'` with `2 ≤ k' ≤ ℓ + 1` and
   `k' % (ℓ - 1) = k % (ℓ - 1)`.

What is not formalized: generalizing the Ash–Stevens / Jochnowitz theorem from
elliptic modular forms to Hilbert modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_427982

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ n : ℕ, (n : ZMod ℓ) ≠ 0 → (n : ZMod ℓ) ^ (ℓ - 1) = 1) ∧ (∀ (a : ℕ → ZMod ℓ) (j n : ℕ), (n : ZMod ℓ) ≠ 0 → (n : ZMod ℓ) ^ (j + (ℓ - 1)) * a n = (n : ZMod ℓ) ^ j * a n) ∧ (∀ k : ℕ, 2 ≤ k → ∃ k' : ℕ, 2 ≤ k' ∧ k' ≤ ℓ + 1 ∧ k' % (ℓ - 1) = k % (ℓ - 1)) := by sorry

end OMA.S_mo_427982
