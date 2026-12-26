import Mathlib

/-!
# Inverting the Tate Object `1(1)`: Localization Universal Property and Cancellation

Source: https://mathoverflow.net/questions/184583 (question body noting that
inverting `1(1)` in the effective graph category `EM` induces a universal map
to Grothendieck's pure motives `M(k)`).

Modeling the Grothendieck ring of effective motives as a commutative ring `R`
and the Tate object `1(1)` as an element `t : R`, define the multiplicative
submonoid `Submonoid.powers t` and localization `R_t := Localization (Submonoid.powers t)`.
This statement formalizes:
1. **Unit property of `t`:** in `R_t`, `IsUnit (algebraMap R R_t t)`.
2. **Universal property:** for any commutative ring `S` and ring homomorphism
   `f : R →+* S` such that `IsUnit (f t)`, there exists a unique ring
   homomorphism `f̃ : R_t →+* S` satisfying `f̃.comp (algebraMap R R_t) = f`.
3. **Cancellation and kernel:** for all `x, y : R`,
   `algebraMap R R_t x = algebraMap R R_t y ↔ ∃ n : ℕ, t ^ n * x = t ^ n * y`
   (in particular, `algebraMap R R_t` is injective whenever `t` is a
   non-zero-divisor, i.e., cancellation for the Tate twist `1(1)`!).

What is not formalized: Nori's Tannakian graph category `NMM`, Hodge
realizations, or full faithfulness of pure motives inside `NMM`.

Credit: @yhay81
-/

namespace OMA.S_mo_184583

theorem main : ∀ (R : Type) [CommRing R] (t : R), IsUnit (algebraMap R (Localization (Submonoid.powers t)) t) ∧ (∀ (S : Type) [CommRing S] (f : R →+* S), IsUnit (f t) → ∃! g : Localization (Submonoid.powers t) →+* S, g.comp (algebraMap R (Localization (Submonoid.powers t))) = f) ∧ (∀ x y : R, algebraMap R (Localization (Submonoid.powers t)) x = algebraMap R (Localization (Submonoid.powers t)) y ↔ ∃ n : ℕ, t ^ n * x = t ^ n * y) ∧ ((∀ a b : R, t * a = t * b → a = b) → Function.Injective (algebraMap R (Localization (Submonoid.powers t)))) := by sorry

end OMA.S_mo_184583
