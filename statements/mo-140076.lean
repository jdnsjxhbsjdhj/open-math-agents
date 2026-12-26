import Mathlib

/-!
# The Longest Weyl Element `w_n` in `GL_n`: Involution, Determinant, and Conjugation

Source: https://mathoverflow.net/questions/140076 (question body on the Bessel
function integral kernel relating `W(w diag(h, 1))` and `W(diag(h, 1))` for
the longest Weyl element `w` of `GL_2` and `GL_3`).

For any commutative ring `R` and `n : ℕ`, define the anti-diagonal longest
Weyl element `w n : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j = i.rev then 1 else 0`.
This statement formalizes:
1. **Involution:** `w n * w n = 1` for every `n : ℕ` (so `w n ∈ GL_n(R)`).
2. **Diagonal reversal:** for every `d : Fin n → R`,
   `w n * Matrix.diagonal d * w n = Matrix.diagonal (fun i ↦ d i.rev)`.
3. **Unipotent reversal (`N_n ↦ N_n⁻`):** if `X : Matrix (Fin n) (Fin n) R` is
   strictly upper-triangular (`∀ i j, j ≤ i → X i j = 0`), then `w n * X * w n`
   is strictly lower-triangular (`∀ i j, i ≤ j → (w n * X * w n) i j = 0`).
4. **Explicit `GL_2` and `GL_3` determinants:** `(w 2).det = -1` and `(w 3).det = -1`.

What is not formalized: Whittaker functionals on `GL_2(ℝ)` / `GL_3(ℝ)`,
Shalika's Bessel distributions, or the integral transform kernel `j_π(h)`.

Credit: @yhay81
-/

namespace OMA.S_mo_140076

theorem main : ∀ (R : Type) [CommRing R], (∀ n : ℕ, let w : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j = i.rev then 1 else 0; w * w = 1 ∧ (∀ d : Fin n → R, w * Matrix.diagonal d * w = Matrix.diagonal (fun i ↦ d i.rev)) ∧ (∀ X : Matrix (Fin n) (Fin n) R, (∀ i j : Fin n, j ≤ i → X i j = 0) → ∀ i j : Fin n, i ≤ j → (w * X * w) i j = 0)) ∧ (Matrix.of fun i j : Fin 2 ↦ if j = i.rev then (1 : R) else 0).det = -1 ∧ (Matrix.of fun i j : Fin 3 ↦ if j = i.rev then (1 : R) else 0).det = -1 := by sorry

end OMA.S_mo_140076
