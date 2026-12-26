import Mathlib

/-!
# Unitary Groups `U(W)`, Skew-Hermitian Forms, and Theta-Lift `L`-Parameter Dimensions

Source: https://mathoverflow.net/questions/119308 (question body on the
unitary theta lift from `H = U(W)` (`dim W = n`) to `G = U(V)` (`dim V = m`),
and the `L`-parameter dimensions for `m = n`, `m = n - 1`, and `m = n + 2`).

1. For any `n : ℕ` and sesquilinear form `H : (Fin n → ℂ) → (Fin n → ℂ) → ℂ`,
   the isometries `{g : GL (Fin n) ℂ | ∀ x y, H (g.val.mulVec x) (g.val.mulVec y) = H x y}`
   form a **`Subgroup (GL (Fin n) ℂ)`** (`U(W)`).
2. Hermitian-to-skew-Hermitian correspondence: if `H` is Hermitian
   (`∀ x y, H y x = starRingEnd ℂ (H x y)`), then `S x y := Complex.I * H x y`
   is **skew-Hermitian** (`∀ x y, S y x = -starRingEnd ℂ (S x y)`), and
   `g` preserves `S` iff `g` preserves `H`!
3. Theta-lift `L`-parameter dimension table (`m = n ⇒ dim M = n`,
   `m = n - 1 ⇒ n = m + 1`, `m = n + 2 ⇒ n = 1 → m = 3 ∧ n = 2 → m = 4`).

What is not formalized: the Gan–Gross–Prasad / Adams–Barbasch–Vogan theta
correspondence for automorphic representations of unitary groups.

Credit: @yhay81
-/

namespace OMA.S_mo_119308

theorem main : (∀ (n : ℕ) (H : (Fin n → ℂ) → (Fin n → ℂ) → ℂ), (∃ U : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ), ∀ g, g ∈ U ↔ ∀ x y, H (g.val.mulVec x) (g.val.mulVec y) = H x y) ∧ ((∀ x y, H y x = starRingEnd ℂ (H x y)) → let S : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun x y ↦ Complex.I * H x y; (∀ x y, S y x = -starRingEnd ℂ (S x y)) ∧ (∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ, (∀ x y, S (g.val.mulVec x) (g.val.mulVec y) = S x y) ↔ (∀ x y, H (g.val.mulVec x) (g.val.mulVec y) = H x y)))) ∧ (∀ n m : ℕ, m = n + 2 → (n = 1 → m = 3) ∧ (n = 2 → m = 4)) := by sorry

end OMA.S_mo_119308
