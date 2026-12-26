import Mathlib

/-!
# Annihilator of an Element in a Commutative Ring, Localization Kernel, and a Zero-Divisor Model

Source: https://mathoverflow.net/questions/507391

This file formalizes the ring-theoretic properties of the annihilator `ann(L)` of the Lefschetz
class `𝕃` in a commutative ring `R` (modeling `K₀(Var_k)`) and its interaction with realizations,
localization away from `L`, and the quotient `R / (L)`, underlying MathOverflow 507391
(*Annihilator of the Lefschetz motive in Grothendieck ring of varieties*):
1. **Ideal structure and realization constraint:**
   For any commutative ring `R` and `L : R`, define `annIdeal L := { x : R | L * x = 0 }`. Prove:
   - `annIdeal L` is an `Ideal R` (`annIdeal L = ⊥` whenever `L` is not a zero-divisor, e.g., in
     any integral domain with `L ≠ 0`).
   - **Cancellation equivalence:** `L` fails to be cancellative (`∃ X Y : R, X ≠ Y ∧ X * L = Y * L`)
     if and only if `annIdeal L ≠ ⊥`.
   - **Realization vanishing:** for any ring homomorphism `φ : R →+* S` (such as `𝔽_q`-point
     counting, Euler characteristic, or Hodge–Deligne polynomial), if `φ L` is not a zero-divisor
     in `S`, then every `x ∈ annIdeal L` lies in `RingHom.ker φ`.
2. **Comparison with `R[L⁻¹]` (`Localization.Away L`):**
   - `algebraMap R (Localization.Away L) x = 0 ↔ ∃ n : ℕ, L ^ n * x = 0`,
   - `annIdeal L ≤ RingHom.ker (algebraMap R (Localization.Away L))`, with equality if and only
     if `annIdeal (L ^ 2) = annIdeal L` (stabilization of `L`-torsion).
3. **Explicit zero-divisor model `R = ℤ[L, e] / (L * e)`:**
   In `ZDMot := MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {X 0 * X 1}` with `L = [X 0]` and `e = [X 1]`:
   - `L ≠ 0`, `e ≠ 0`, and `L * e = 0`, so `e ∈ annIdeal L` and `annIdeal L ≠ ⊥`,
   - `annIdeal L = Ideal.span {e}`,
   - `e` maps to `0` in `Localization.Away L` and to `0` under the point-count realization
     `L ↦ q, e ↦ 0` for every `q : ℤ`,
   - `e` maps to a **nonzero** element of the stably-birational-style quotient `ZDMot ⧸ (L)`.

Conventions:
- Uses `Ideal`, `MvPolynomial`, `Ideal.Quotient`, `Localization.Away`, and `RingHom.ker` from
  Mathlib.

What is not stated:
- Zakharevich's K-theory of assemblers, Theorem D of `arXiv:1506.06200`, and Borisov's explicit
  zero-divisor class of the Lefschetz motive in `K₀(Var_ℂ)` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_507391

/-- Annihilator ideal `{ x : R | L * x = 0 }` of an element `L` in a commutative ring `R`. -/
def annIdeal {R : Type*} [CommRing R] (L : R) : Ideal R where
  carrier := { x : R | L * x = 0 }
  add_mem' := fun ha hb => by change L * _ = 0; rw [mul_add, ha, hb, add_zero]
  zero_mem' := mul_zero L
  smul_mem' := fun c _ hx => by change L * (c * _) = 0; rw [mul_left_comm, hx, mul_zero]

/-- Explicit model ring `ℤ[L, e] / (L * e)` where `L` is a zero-divisor with `ann(L) = (e)`. -/
abbrev ZDMot : Type :=
  MvPolynomial (Fin 2) ℤ ⧸ Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℤ))

/-- The class of `L = X 0` in `ZDMot`. -/
noncomputable def zdL : ZDMot := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The class of `e = X 1` in `ZDMot`. -/
noncomputable def zdE : ZDMot := Ideal.Quotient.mk _ (MvPolynomial.X 1)

universe u

/-- Ideal, cancellation, realization, and localization-kernel properties of `annIdeal L`, together
with the explicit zero-divisor model `ℤ[L, e] / (L * e)` with `ann(L) = (e)`. -/
theorem main : (∀ (R : Type u) [CommRing R] (L : R), ((∃ X Y : R, X ≠ Y ∧ X * L = Y * L) ↔ annIdeal L ≠ ⊥) ∧ (∀ (S : Type u) [CommRing S] (φ : R →+* S), (∀ y : S, φ L * y = 0 → y = 0) → annIdeal L ≤ RingHom.ker φ) ∧ (∀ x : R, algebraMap R (Localization.Away L) x = 0 ↔ ∃ n : ℕ, L ^ n * x = 0) ∧ (annIdeal L ≤ RingHom.ker (algebraMap R (Localization.Away L))) ∧ (annIdeal L = RingHom.ker (algebraMap R (Localization.Away L)) ↔ annIdeal (L ^ 2) = annIdeal L)) ∧ (zdL ≠ 0 ∧ zdE ≠ 0 ∧ zdL * zdE = 0 ∧ annIdeal zdL = Ideal.span {zdE} ∧ algebraMap ZDMot (Localization.Away zdL) zdE = 0 ∧ Ideal.Quotient.mk (Ideal.span {zdL}) zdE ≠ 0 ∧ ∀ q : ℤ, ∃ φ : ZDMot →+* ℤ, φ zdL = q ∧ φ zdE = 0) := by sorry

end OMA.S_mo_507391
