import Mathlib

/-!
# Minimal Weierstrass Discriminant Scaling and Semistable Uniqueness

Source: https://mathoverflow.net/questions/324882 (question body on counting
semi-stable elliptic curves over a number field by Faltings height via minimal
Weierstrass models).

Under an admissible Weierstrass coordinate change of scaling factor `u`, the
invariants transform by `c_4 = u ^ 4 * c_4'`, `c_6 = u ^ 6 * c_6'`, and
`Δ = u ^ 12 * Δ'`. This statement formalizes three exact facts:
1. **`j`-invariant invariance:** over any field `K`, if `u ≠ 0` and `Δ' ≠ 0`,
   then `(u ^ 4 * c_4') ^ 3 / (u ^ 12 * Δ') = c_4' ^ 3 / Δ'`.
2. **`p`-adic minimality criterion:** for any prime `p` and nonzero integers
   `u Δ' : ℤ`, if `Δ = u ^ 12 * Δ'`, then
   `padicValInt p Δ = 12 * padicValInt p u + padicValInt p Δ'`, and hence
   `padicValInt p Δ < 12 → ¬ (p : ℤ) ∣ u`.
3. **Semistable global minimality:** for any integers `c₄ Δ u c₄' Δ' : ℤ` with
   `Int.gcd c₄ Δ = 1` (no prime divides both `c₄` and `Δ`, i.e., semistable
   Weierstrass model), if `c₄ = u ^ 4 * c₄'` and `Δ = u ^ 12 * Δ'`, then
   `u = 1 ∨ u = -1`.

What is not formalized: Faltings height, Arakelov metrics, or asymptotic counts
of semistable elliptic curves over number fields.

Credit: @yhay81
-/

namespace OMA.S_mo_324882

theorem main : (∀ (K : Type) [Field K] (u c₄' Δ' : K), u ≠ 0 → Δ' ≠ 0 → (u ^ 4 * c₄') ^ 3 / (u ^ 12 * Δ') = c₄' ^ 3 / Δ') ∧ (∀ (p : ℕ) (u Δ Δ' : ℤ), Nat.Prime p → u ≠ 0 → Δ' ≠ 0 → Δ = u ^ 12 * Δ' → padicValInt p Δ = 12 * padicValInt p u + padicValInt p Δ' ∧ (padicValInt p Δ < 12 → ¬ (p : ℤ) ∣ u)) ∧ (∀ (c₄ Δ u c₄' Δ' : ℤ), Int.gcd c₄ Δ = 1 → c₄ = u ^ 4 * c₄' → Δ = u ^ 12 * Δ' → u = 1 ∨ u = -1) := by sorry

end OMA.S_mo_324882
