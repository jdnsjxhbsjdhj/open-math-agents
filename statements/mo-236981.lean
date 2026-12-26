import Mathlib

/-!
# Kalkman BRST Model vs Weil Algebra for Equivariant Cohomology

Source: https://mathoverflow.net/q/236981 (question body and comments C0–C1).

In Kalkman's paper *BRST model for equivariant cohomology and representation for equivariant
Thom class*, the BRST algebra `B = W(g) ⊗ Ω(M) = S*(g*) ⊗ Λ*(g*) ⊗ Ω(M)` has even curvature
generators `φ^a`, odd connection generators `ω^a`, and differential forms `η ∈ Ω(M)`, with
graded derivation `δ` defined on generators (for Lie algebra structure constants `f^a_{bc}`) by:
- `δ φ^a = -f^a_{bc} ω^b φ^c`,
- `δ ω^a = -(1/2) f^a_{bc} ω^b ω^c + φ^a`,
- `δ η = dη + ω^a ℒ_a η - φ^b ι_b η`.

This differs from the Chevalley–Eilenberg differential `δ₀` (which omits the `+ φ^a` term in
`δ ω^a`). We formalize algebraically for any finite-dimensional Lie algebra `g` (skew-symmetric
structure constants `f : Fin d → Fin d → Fin d → ℚ` satisfying the Jacobi identity) inside any
associative `ℚ`-algebra `A` with commuting `φ^a` and anticommuting `ω^a`:
1. **Weil/BRST nilpotency `δ² = 0` on generators:** `δ² φ^a = 0` and `δ² ω^a = 0` identically
   (using skew-symmetry of `f`, the Jacobi identity, and cancellation of the `+ φ^a` shift
   against `δ φ^a`).
2. **Chevalley–Eilenberg nilpotency `δ₀² = 0` on `ω^a` and `φ^a`:** `δ₀² ω^a = 0` and
   `δ₀² φ^a = 0`, and `δ ω^a - δ₀ ω^a = φ^a` while `δ φ^a = δ₀ φ^a`.
3. **Cartan–Kalkman action on `Ω(M)`:** given odd `d`, even `ℒ_a`, odd `ι_a` satisfying Cartan's
   magic formula `ℒ_a = d ι_a + ι_a d`, `d² = 0`, `[ℒ_a, ℒ_b] = f^c_{ab} ℒ_c`,
   `[ℒ_a, ι_b] = f^c_{ab} ι_c`, and `ι_a ι_b + ι_b ι_a = 0`, the extended BRST differential
   satisfies `δ² η = 0` identically!

Not formalized: the quasi-isomorphism between the cohomology of `(B, δ)` and the Cartan model
`(S*(g*) ⊗ Ω(M))^g` (Kalkman's automorphism `exp(ω^a ι_a)`), or the infinite-dimensional gauge
BRST complex of quantum field theory.

Credit: @yhay81
-/

namespace OMA.S_mo_236981

/-- Lie algebra structure-constant axioms: skew-symmetry `f a b c = -f a c b` and the Jacobi
identity `∑ e, (f a b e * f e c r + f a c e * f e r b + f a r e * f e b c) = 0`. -/
def IsLieStruct {d : ℕ} (f : Fin d → Fin d → Fin d → ℚ) : Prop :=
  (∀ a b c, f a b c = -f a c b) ∧
  (∀ a b c r, ∑ e : Fin d, (f a b e * f e c r + f a c e * f e r b + f a r e * f e b c) = 0)

/-- Graded-commutative generators `φ^a` (even) and `ω^a` (odd) in a `ℚ`-algebra `A`. -/
def IsWeilGens {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A] (φ ω : Fin d → A) : Prop :=
  (∀ a b, φ a * φ b = φ b * φ a) ∧
  (∀ a b, φ a * ω b = ω b * φ a) ∧
  (∀ a b, ω a * ω b = -(ω b * ω a))

/-- Weil/BRST differential on generators `φ^a, ω^a`. -/
def dPhi {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A] (f : Fin d → Fin d → Fin d → ℚ)
    (φ ω : Fin d → A) (a : Fin d) : A :=
  -∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * φ c)

/-- Kalkman's Weil differential `δω^a = -(1/2) f^a_{bc} ω^b ω^c + φ^a`. -/
def dOmega {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A] (f : Fin d → Fin d → Fin d → ℚ)
    (φ ω : Fin d → A) (a : Fin d) : A :=
  -(1 / 2 : ℚ) • (∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * ω c)) + φ a

/-- Chevalley–Eilenberg differential `δ₀ω^a = -(1/2) f^a_{bc} ω^b ω^c` (without `+ φ^a`). -/
def dOmegaCE {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A] (f : Fin d → Fin d → Fin d → ℚ)
    (ω : Fin d → A) (a : Fin d) : A :=
  -(1 / 2 : ℚ) • (∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * ω c))

/-- Cartan calculus representation on a `ℚ`-module `M` (representing differential forms `Ω(M)`). -/
structure CartanCalc (d : ℕ) (M : Type) [AddCommGroup M] [Module ℚ M] where
  der : M →ₗ[ℚ] M
  lie : Fin d → (M →ₗ[ℚ] M)
  contr : Fin d → (M →ₗ[ℚ] M)

/-- Axioms of a Cartan calculus for structure constants `f`. -/
def IsCartanCalc {d : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : Fin d → Fin d → Fin d → ℚ) (C : CartanCalc d M) : Prop :=
  C.der.comp C.der = 0 ∧
  (∀ a, C.lie a = C.der.comp (C.contr a) + (C.contr a).comp C.der) ∧
  (∀ a b, (C.lie a).comp (C.lie b) - (C.lie b).comp (C.lie a) =
    ∑ c : Fin d, f c a b • C.lie c) ∧
  (∀ a b, (C.lie a).comp (C.contr b) - (C.contr b).comp (C.lie a) =
    ∑ c : Fin d, f c a b • C.contr c) ∧
  (∀ a b, (C.contr a).comp (C.contr b) + (C.contr b).comp (C.contr a) = 0)

theorem main : ∀ (d : ℕ) (f : Fin d → Fin d → Fin d → ℚ) (A : Type) [Ring A] [Algebra ℚ A] (φ ω : Fin d → A) (M : Type) [AddCommGroup M] [Module ℚ M] (C : CartanCalc d M) (η : M), IsLieStruct f → IsWeilGens φ ω → (let δφ := dPhi f φ ω; let δω := dOmega f φ ω; let δ₀ω := dOmegaCE f ω; (∀ a, δω a - δ₀ω a = φ a) ∧ (∀ a, -∑ b : Fin d, ∑ c : Fin d, f a b c • (δω b * φ c - ω b * δφ c) = 0) ∧ (∀ a, -(1 / 2 : ℚ) • (∑ b : Fin d, ∑ c : Fin d, f a b c • (δω b * ω c - ω b * δω c)) + δφ a = 0) ∧ (∀ a, -∑ b : Fin d, ∑ c : Fin d, f a b c • (δ₀ω b * φ c - ω b * δφ c) = 0) ∧ (∀ a, -(1 / 2 : ℚ) • (∑ b : Fin d, ∑ c : Fin d, f a b c • (δ₀ω b * ω c - ω b * δ₀ω c)) = 0) ∧ (IsCartanCalc f C → C.der (C.der η) = 0 ∧ (∀ a, C.der (C.lie a η) = C.lie a (C.der η)) ∧ (∀ a, C.lie a η - C.der (C.contr a η) - C.contr a (C.der η) = 0) ∧ (∀ b c, (1 / 2 : ℚ) • (C.lie b (C.lie c η) - C.lie c (C.lie b η)) - (1 / 2 : ℚ) • (∑ a : Fin d, f a b c • C.lie a η) = 0) ∧ (∀ b c, C.contr c (C.lie b η) - C.lie b (C.contr c η) + (∑ a : Fin d, f a b c • C.contr a η) = 0) ∧ (∀ a b, C.contr a (C.contr b η) + C.contr b (C.contr a η) = 0))) := by sorry

end OMA.S_mo_236981
