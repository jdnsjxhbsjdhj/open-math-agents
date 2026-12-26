import Mathlib

/-!
# Polarizable Pure Hodge Structures: Nondegeneracy and Weil Operator Invertibility

Source: https://mathoverflow.net/questions/114847 (question body noting that
every Hodge structure of geometric origin is polarizable).

Let `V` be a real vector space equipped with a bilinear form
`Q : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ)` and a Weil operator `C : V →ₗ[ℝ] V` such that
`B(x, y) := Q x (C y)` is positive-definite (`∀ x ≠ 0, 0 < Q x (C x)`):
1. `Q` is **left-nondegenerate** (`∀ x, (∀ y, Q x y = 0) → x = 0`).
2. `C` is **injective** (hence an automorphism when `V` is finite-dimensional!).
3. If `Q` is `(-1)^w`-symmetric (`Q y x = (-1)^w * Q x y`), then `Q` is also
   **right-nondegenerate** (`∀ y, (∀ x, Q x y = 0) → y = 0`), and when `w` is odd,
   `Q` is alternating (`Q x x = 0`).
4. In the weight-`1` case (`C² = -id`, `Q` alternating), `Q (C x) (C y) = Q x y`
   whenever `B(x, y) = Q x (C y)` is symmetric!

What is not formalized: a Fontaine–Mazur conjecture characterizing which
polarizable integral Hodge structures arise from smooth proper varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_114847

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (C : V →ₗ[ℝ] V) (w : ℕ), (∀ x : V, x ≠ 0 → 0 < Q x (C x)) → (∀ x : V, (∀ y : V, Q x y = 0) → x = 0) ∧ Function.Injective C ∧ ((∀ x y : V, Q y x = (-1 : ℝ) ^ w * Q x y) → (∀ y : V, (∀ x : V, Q x y = 0) → y = 0) ∧ (Odd w → ∀ x : V, Q x x = 0)) := by sorry

end OMA.S_mo_114847
