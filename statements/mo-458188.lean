import Mathlib

/-!
# Higgs Objects, Integrability, Spectral Curve Invariance, and Trace Duality

Source: https://mathoverflow.net/q/458188 (question body and comment C1).

The question defines a Higgs bundle (or Higgs sheaf) on a complex manifold `X`
as a bundle/sheaf `E` with a morphism `φ : E → E ⊗ Ω^1_X` satisfying the
integrability condition `φ ∧ φ = 0 : E → E ⊗ Ω^2_X`, and asks about bounded
derived categories of Higgs sheaves. Comment C1 remarks that on a curve,
`Hom(E, E ⊗ ω_X) ≅ Ext^1(E, E)^∨` via Serre duality.

We formalize the core algebraic structure of linear Higgs objects (in `k`
holomorphic coordinate directions):
1. Integrability `φ ∧ φ = 0`: the antisymmetric commutator components
   `φ i * φ j - φ j * φ i` all vanish iff the operators `φ i` pairwise commute
   (`∀ i j, Commute (φ i) (φ j)`); on a curve (`k = 1`), integrability holds
   automatically for every endomorphism `φ`.
2. Higgs morphisms and subobjects: identity and composition preserve
   intertwining (`f ∘ φ₁ i = φ₂ i ∘ f`), and for any Higgs morphism `f`,
   `LinearMap.ker f` is invariant under every `φ₁ i` while `LinearMap.range f`
   is invariant under every `φ₂ i`.
3. Gauge invariance of the Hitchin spectral polynomial: on a curve (`k = 1`),
   for any `n × n` matrix `φ` over a commutative ring `R` and any invertible
   gauge transformation `g : (Matrix (Fin n) (Fin n) R)ˣ`,
   `(g * φ * g⁻¹).charpoly = φ.charpoly`.
4. Nondegenerate invariant trace pairing (local model of Serre duality on
   `End(E)`): over any field `K`, the trace pairing `(A, B) ↦ (A * B).trace` on
   `Matrix (Fin n) (Fin n) K` is symmetric, nondegenerate, and invariant under
   conjugation by any unit `g`.

Not stated: coherent sheaves, `Ω^1_X`, bounded derived categories
`D^b(Coh(T^*X))`, and Serre duality for moduli stacks on algebraic curves,
which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_458188

universe u v w z

/-- Pairwise integrability predicate modeling `φ ∧ φ = 0` in `k` directions. -/
def IsIntegrable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
    {k : ℕ} (φ : Fin k → Module.End R E) : Prop :=
  ∀ i j : Fin k, φ i * φ j - φ j * φ i = 0

/-- A morphism `f : E₁ →ₗ[R] E₂` intertwining two `k`-direction Higgs fields. -/
def IsHiggsHom {R : Type u} [CommRing R]
    {E₁ : Type v} {E₂ : Type w}
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    {k : ℕ} (φ₁ : Fin k → Module.End R E₁) (φ₂ : Fin k → Module.End R E₂)
    (f : E₁ →ₗ[R] E₂) : Prop :=
  ∀ i : Fin k, f.comp (φ₁ i) = (φ₂ i).comp f

theorem main : (∀ (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E] (k : ℕ) (φ : Fin k → Module.End R E), IsIntegrable φ ↔ ∀ i j : Fin k, Commute (φ i) (φ j)) ∧ (∀ (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E] (φ : Fin 1 → Module.End R E), IsIntegrable φ) ∧ (∀ (R : Type u) (E₁ : Type v) (E₂ : Type w) (E₃ : Type z) [CommRing R] [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [AddCommGroup E₃] [Module R E₃] (k : ℕ) (φ₁ : Fin k → Module.End R E₁) (φ₂ : Fin k → Module.End R E₂) (φ₃ : Fin k → Module.End R E₃) (f : E₁ →ₗ[R] E₂) (g : E₂ →ₗ[R] E₃), IsHiggsHom φ₁ φ₁ LinearMap.id ∧ (IsHiggsHom φ₁ φ₂ f → IsHiggsHom φ₂ φ₃ g → IsHiggsHom φ₁ φ₃ (g.comp f)) ∧ (IsHiggsHom φ₁ φ₂ f → (∀ i x, x ∈ LinearMap.ker f → φ₁ i x ∈ LinearMap.ker f) ∧ (∀ i y, y ∈ LinearMap.range f → φ₂ i y ∈ LinearMap.range f))) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (g : (Matrix (Fin n) (Fin n) R)ˣ) (φ : Matrix (Fin n) (Fin n) R), ((g : Matrix (Fin n) (Fin n) R) * φ * ((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)).charpoly = φ.charpoly) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (g : (Matrix (Fin n) (Fin n) K)ˣ), (A * B).trace = (B * A).trace ∧ ((∀ C : Matrix (Fin n) (Fin n) K, (A * C).trace = 0) → A = 0) ∧ (((g : Matrix (Fin n) (Fin n) K) * A * ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)) * ((g : Matrix (Fin n) (Fin n) K) * B * ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K))).trace = (A * B).trace) := by sorry

end OMA.S_mo_458188
