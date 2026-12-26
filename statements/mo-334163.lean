import Mathlib

/-!
# Moduli Part Determination in the Canonical Bundle Formula

Source: https://mathoverflow.net/questions/334163 (question body on a
Calabi–Yau pair `(X, B)` with `K_X + B ~_ℚ 0` and induced generalized pair
`(Y, B_Y + M_Y)` under a fibration `f : X → Y`).

Modeled in `ℚ`-divisor class spaces (`ℚ`-vector spaces `V` on `X` and `W` on
`Y`) with an injective pullback `f* : W →ₗ[ℚ] V` satisfying
`K_X + B = f*(K_Y + B_Y + M_Y)`:
1. If `K_X + B = 0` (i.e. `n • (K_X + B) = 0` for some `n ≥ 1` in a `ℚ`-vector
   space), then `M_Y = -(K_Y + B_Y)` is uniquely determined.
2. `M_Y = 0 ↔ K_Y + B_Y = 0`.
3. Non-triviality criterion: if `K_Y + B_Y ≠ 0` (for example, if `deg(K_Y + B_Y) < 0`
   on a curve `Y = ℙ¹`), then `M_Y ≠ 0` (so `M_Y ≁_ℚ 0`!).
4. Concrete `ℙ¹` example: with `deg K_{ℙ¹} = -2` and discriminant degree
   `deg B_{ℙ¹} ∈ [0, 2)`, we have `deg M_{ℙ¹} = 2 - deg B_{ℙ¹} > 0`, hence
   `M_{ℙ¹} ≁_ℚ 0`.

What is not formalized: log canonical / klt pairs, Shokurov's b-divisors, or
b-nefness and abundance of the moduli part `M_Y`.

Credit: @yhay81
-/

namespace OMA.S_mo_334163

theorem main : (∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] (pull : W →ₗ[ℚ] V) (KX B : V) (KY BY MY : W), Function.Injective pull → KX + B = pull (KY + BY + MY) → ((∃ n : ℕ, 0 < n ∧ n • (KX + B) = 0) → MY = -(KY + BY) ∧ (MY = 0 ↔ KY + BY = 0) ∧ (KY + BY ≠ 0 → MY ≠ 0))) ∧ (∀ (degBY : ℚ), degBY < 2 → let degMY := -((-2 : ℚ) + degBY); 0 < degMY ∧ degMY ≠ 0) := by sorry

end OMA.S_mo_334163
