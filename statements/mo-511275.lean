/-
Whittaker/Kirillov models over finite fields: unipotent embedding, torus action, and character projectors

Source: https://mathoverflow.net/questions/511275
Asking about a Betti version of Bezrukavnikov's equivalence using Gaitsgory's
Kirillov model as a substitute for Whittaker sheaves (which over finite fields
rely on Artin–Schreier additive characters ψ : 𝔽_q → ℂˣ).

We formalize the exact finite-field representation-theoretic core of the
Whittaker and Kirillov models for GL₂(𝔽_q):
1. Unipotent subgroup embedding and torus conjugation (the Kirillov action!):
   For ANY commutative ring R:
   - uMat r = !![1, r; 0, 1] gives an injective monoid homomorphism
     (Multiplicative R) →* GL₂(R) (specifically Matrix.GeneralLinearGroup (Fin 2) R);
   - Conjugation by the diagonal torus diag(a, 1) (for a : Rˣ) scales the
     unipotent coordinate: diag(a, 1) * uMat r * diag(a⁻¹, 1) = uMat (a * r)!
2. Transitivity of the torus action on nontrivial additive characters:
   For ANY field F and ANY nontrivial additive character ψ : Multiplicative F →* ℂˣ,
   for every a ≠ 0 the twisted character ψ_a(r) = ψ(a * r) is nontrivial, and
   for any a, b ∈ Fˣ there exists t ∈ Fˣ (t = a⁻¹ * b) with ψ_a(t * r) = ψ_b(r)!
3. Additive character orthogonality (the Whittaker/Artin–Schreier sum):
   For ANY finite field/additive group F and ANY nontrivial homomorphism
   ψ : Multiplicative F →* ℂˣ, ∑ x : F, (ψ (Multiplicative.ofAdd x) : ℂ) = 0!
4. Whittaker projector idempotence and eigencharacter property:
   Given ANY finite abelian group A (e.g. U(𝔽_q) ≃ (𝔽_q, +)), ANY ℂ-representation
   ρ : A →* (V →ₗ[ℂ] V), and ANY character ψ : A →* ℂˣ, the Whittaker
   averaging operator P_ψ(v) = |A|⁻¹ • ∑ a : A, (ψ a)⁻¹ • ρ a v satisfies:
   - ρ b (P_ψ v) = (ψ b) • P_ψ v for ALL b : A, v : V (Whittaker eigenfunction!);
   - P_ψ (P_ψ v) = P_ψ v (exact idempotent projector onto the ψ-isotypic space!)!

Not formalized: Arkhipov–Bezrukavnikov / Bezrukavnikov's derived geometric
equivalence or Betti perverse Whittaker sheaves.

Conventions: Explicit universe u; unipotent matrices in Matrix (Fin 2) (Fin 2) R;
additive characters via Multiplicative F →* ℂˣ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_511275

universe u

/-- Upper unipotent 2×2 matrix !![1, r; 0, 1]. -/
def uMat {R : Type u} [CommRing R] (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun (i j : Fin 2) =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => r
    | 1, 0 => 0
    | 1, 1 => 1

/-- Diagonal torus 2×2 matrix !![a, 0; 0, 1]. -/
def tMat {R : Type u} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun (i j : Fin 2) =>
    match i, j with
    | 0, 0 => a
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1

/-- Whittaker projector P_ψ(v) = |A|⁻¹ • ∑ a : A, (ψ a : ℂ)⁻¹ • ρ a v. -/
noncomputable def whittakerProj {A : Type u} [CommGroup A] [Fintype A]
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : A →* (V →ₗ[ℂ] V)) (ψ : A →* ℂˣ) (v : V) : V :=
  ((Fintype.card A : ℂ)⁻¹) • ∑ a : A, ((ψ a : ℂ)⁻¹) • ρ a v

theorem main : (∀ (R : Type u) [CommRing R], (∀ r s : R, uMat r * uMat s = uMat (r + s)) ∧ Function.Injective (uMat (R := R)) ∧ (∀ (a : Rˣ) (r : R), tMat a.val * uMat r * tMat a.inv = uMat (a.val * r))) ∧ (∀ (F : Type u) [Field F] (ψ : Multiplicative F →* ℂˣ), (∃ x : F, ψ (Multiplicative.ofAdd x) ≠ 1) → ∀ (a b : F), a ≠ 0 → b ≠ 0 → (∃ x : F, ψ (Multiplicative.ofAdd (a * x)) ≠ 1) ∧ (∃ t : F, t ≠ 0 ∧ ∀ r : F, ψ (Multiplicative.ofAdd (a * (t * r))) = ψ (Multiplicative.ofAdd (b * r)))) ∧ (∀ (A : Type u) [CommGroup A] [Fintype A] (ψ : A →* ℂˣ), (∃ a : A, ψ a ≠ 1) → ∑ a : A, (ψ a : ℂ) = 0) ∧ (∀ (A : Type u) [CommGroup A] [Fintype A] (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : A →* (V →ₗ[ℂ] V)) (ψ : A →* ℂˣ) (v : V), (∀ b : A, ρ b (whittakerProj ρ ψ v) = (ψ b : ℂ) • whittakerProj ρ ψ v) ∧ whittakerProj ρ ψ (whittakerProj ρ ψ v) = whittakerProj ρ ψ v) := by sorry

end OMA.S_mo_511275
