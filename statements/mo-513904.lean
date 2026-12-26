import Mathlib

/-!
# Bhargava–Shankar Height on Short Weierstrass Elliptic Curves

Source: https://mathoverflow.net/questions/513904 (question body recalling
Bhargava–Shankar's box height `H_BS(E_{A,B}) = max(4|A|³, 27B²)` on minimal
short Weierstrass models `y² = x³ + Ax + B` over `ℚ`).

1. Discriminant comparison: for `Δ(A, B) := -16 * (4 * A^3 + 27 * B^2)` and
   `H_BS(A, B) := max (4 * |A|^3) (27 * B^2)`, we have
   `|Δ(A, B)| ≤ 32 * H_BS(A, B)` for all `A, B : ℤ`.
2. Weighted homogeneity of degree `12`: for every `u : ℤ`,
   `H_BS(u^4 * A, u^6 * B) = u^12 * H_BS(A, B)` and
   `Δ(u^4 * A, u^6 * B) = u^12 * Δ(A, B)`.
3. Finiteness of curves of bounded height (Northcott property): for every
   `X : ℤ`, the set `{(A, B) : ℤ × ℤ | max (4 * |A|^3) (27 * B^2) ≤ X}` is finite!

What is not formalized: Bhargava–Shankar's bound `1.5` on the average rank of
elliptic curves over `ℚ` or the Katz–Sarnak conjecture `1/2`.

Credit: @yhay81
-/

namespace OMA.S_mo_513904

theorem main : let H : ℤ → ℤ → ℤ := fun A B ↦ max (4 * |A| ^ 3) (27 * B ^ 2); let Δ : ℤ → ℤ → ℤ := fun A B ↦ -16 * (4 * A ^ 3 + 27 * B ^ 2); (∀ A B : ℤ, |Δ A B| ≤ 32 * H A B) ∧ (∀ u A B : ℤ, H (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * H A B ∧ Δ (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * Δ A B) ∧ (∀ X : ℤ, Set.Finite {p : ℤ × ℤ | H p.1 p.2 ≤ X}) := by sorry

end OMA.S_mo_513904
