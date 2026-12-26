import Mathlib

/-!
# Translation Stabilizers and Vanishing Top Self-Intersection of Pullback Divisors

Source: https://mathoverflow.net/questions/355527 (question body noting that
if a complex abelian variety `A` admits an effective non-big divisor `D`, then
`A` is not simple, and asking about the structure of effective non-big
divisors).

This statement formalizes three exact algebraic facts behind that structure
theorem (`D = π* D'` pulled back from a lower-dimensional quotient `A / H`
where `H = Stab_A(D)⁰`):
1. **Translation stabilizer is a subgroup:** for any additive group `A` acting
   by translation on a set `D : Set A`, the stabilizer
   `Stab D := {a : A | ∀ x : A, x ∈ D ↔ a + x ∈ D}` is an `AddSubgroup A`
   (contains `0`, closed under `+` and `-`).
2. **Pullback along a quotient:** `D` is invariant under a subgroup
   `H : AddSubgroup A` (`H ≤ Stab D`) if and only if `D` is the preimage of a
   subset `D' : Set (A ⧸ H)` under `QuotientAddGroup.mk` (when `A` is abelian).
3. **Vanishing top self-intersection for pullback classes:** in any commutative
   ring `R`, if a divisor class `d : R` pulled back from a variety of dimension
   `g₁` satisfies `d ^ (g₁ + 1) = 0`, then on any variety of strictly larger
   dimension `g = g₁ + g₂` (`1 ≤ g₂`), its top self-intersection vanishes
   (`d ^ g = 0`), and for any class `h : R` with `h ^ (g₂ + 1) = 0`,
   `(d + h) ^ g = Nat.choose g g₁ • (d ^ g₁ * h ^ g₂)` (only the single mixed
   term survives!).

What is not formalized: positivity of ample line bundles on abelian varieties,
the Iitaka fibration, or connectedness of `Stab_A(D)⁰`.

Credit: @yhay81
-/

namespace OMA.S_mo_355527

theorem main : (∀ (A : Type) [AddCommGroup A] (D : Set A), let Stab : Set A := {a | ∀ x : A, x ∈ D ↔ a + x ∈ D}; (0 : A) ∈ Stab ∧ (∀ a ∈ Stab, ∀ b ∈ Stab, a + b ∈ Stab) ∧ (∀ a ∈ Stab, -a ∈ Stab)) ∧ (∀ (A : Type) [AddCommGroup A] (H : AddSubgroup A) (D : Set A), (∀ h ∈ H, ∀ x : A, x ∈ D ↔ h + x ∈ D) ↔ ∃ D' : Set (A ⧸ H), D = QuotientAddGroup.mk ⁻¹' D') ∧ (∀ (R : Type) [CommRing R] (d h : R) (g₁ g₂ : ℕ), 1 ≤ g₂ → d ^ (g₁ + 1) = 0 → d ^ (g₁ + g₂) = 0 ∧ (h ^ (g₂ + 1) = 0 → (d + h) ^ (g₁ + g₂) = (Nat.choose (g₁ + g₂) g₁ : R) * (d ^ g₁ * h ^ g₂))) := by sorry

end OMA.S_mo_355527
