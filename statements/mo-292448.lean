import Mathlib

/-!
# The `p`-Degeneracy Operators `U_p` and `V_p` on Formal `q`-Expansions

Source: https://mathoverflow.net/questions/292448 (question body on Ihara's
lemma for `GL_2`, asserting injectivity of the sum of the two `p`-degeneracy
maps `(f, g) ↦ f(q) + g(q^p)` away from the Eisenstein locus).

For any commutative ring `R` and integer `p : ℕ` (`1 ≤ p`), define the
`q`-expansion operators `Up p` and `Vp p` on `PowerSeries R` by
`coeff n (Up p f) = coeff (p * n) f` and
`coeff n (Vp p f) = if p ∣ n then coeff (n / p) f else 0`.
This statement formalizes:
1. **`U_p ∘ V_p = id`:** for all `f : PowerSeries R`, `Up p (Vp p f) = f`
   (in particular `Vp p` is injective and `Up p` is surjective).
2. **`q`-expansion consequence of `f + V_p g = 0`:** if `f + Vp p g = 0`, then
   `coeff n f = 0` for all `n` with `¬ p ∣ n`, and `coeff (p * k) f = -coeff k g`
   for all `k : ℕ` (so `f = -Vp p g` lies purely in `q^p`-expansions).

What is not formalized: multiplicativity of `Vp p`, cohomology of modular
curves `X_1(N)`, `X_1(Np)`, Eisenstein localization, or Ihara's lemma itself.

Credit: @yhay81
-/

namespace OMA.S_mo_292448

theorem main : ∀ (R : Type) [CommRing R] (p : ℕ), 1 ≤ p → let Up : PowerSeries R → PowerSeries R := fun f ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) f; let Vp : PowerSeries R → PowerSeries R := fun f ↦ PowerSeries.mk fun n ↦ if p ∣ n then PowerSeries.coeff (n / p) f else 0; (∀ f : PowerSeries R, Up (Vp f) = f) ∧ Function.Injective Vp ∧ Function.Surjective Up ∧ (∀ f g : PowerSeries R, f + Vp g = 0 → (∀ n : ℕ, ¬ p ∣ n → PowerSeries.coeff n f = 0) ∧ (∀ k : ℕ, PowerSeries.coeff (p * k) f = -PowerSeries.coeff k g)) := by sorry

end OMA.S_mo_292448
