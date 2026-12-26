import Mathlib

/-!
# The logarithmic Kodaira-Spencer map of a line with marked points

Source: https://mathoverflow.net/questions/373777

The post asks for a reference for the Kodaira-Spencer map in logarithmic geometry. This file defines
the map and computes it in the basic example: the projective line over a field `K` with the logarithmic
structure given by the divisor of `n` distinct `K`-points `σ 0, …, σ (n-1)`. The base is Spec `K`, and a
derivation `δ` of `K` is a tangent vector of the base; for example `K` is a function field and the points
move with the parameters.

The line is covered by the charts Spec `K[z]` and Spec `K[w]`, `w = 1/z`, with overlap Spec `K[z, 1/z]`.
A logarithmic lift of `δ` to a chart is a derivation of its ring that extends `δ` and preserves the
ideals of the points. The difference of lifts on the two charts is a Čech cocycle with values in the
sheaf of logarithmic relative vector fields, and its class in `H¹` is the image of `δ`.
-/

namespace OMA.S_mo_373777

open Polynomial LaurentPolynomial

section quotient

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The elements of the subspace `L` modulo the subspace `N` of `L`. -/
def Classes (L : Submodule K M) (N : Submodule K L) : Type _ := L ⧸ N

noncomputable instance (L : Submodule K M) (N : Submodule K L) : AddCommGroup (Classes L N) :=
  inferInstanceAs (AddCommGroup (L ⧸ N))

noncomputable instance (L : Submodule K M) (N : Submodule K L) : Module K (Classes L N) :=
  inferInstanceAs (Module K (L ⧸ N))

/-- The class of an element of `L` modulo `N`. -/
def cls {L : Submodule K M} (N : Submodule K L) : L →ₗ[K] Classes L N := N.mkQ

end quotient

section general

variable {K : Type*} [Field K] {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- `D` is a derivation of the ring `R` with values in `R`. -/
structure IsDer (D : R → R) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = a * D b + b * D a

/-- `D` is a logarithmic lift of `δ`: a derivation that extends `δ` and preserves the ideals `I i` of
the components of the divisor. -/
def LogLift [Algebra K R] (I : Fin n → Ideal R) (δ : Derivation ℤ K K) (D : R → R) : Prop :=
  IsDer D ∧ (∀ a, D (algebraMap K R a) = algebraMap K R (δ a)) ∧ ∀ i, ∀ x ∈ I i, D x ∈ I i

/-- The logarithmic relative vector fields: the `K`-linear derivations that preserve the ideals. -/
def LogTangent (K : Type*) [Field K] [Algebra K R] (I : Fin n → Ideal R) :
    Submodule K (R →ₗ[K] R) where
  carrier := {θ | (∀ a b, θ (a * b) = a * θ b + b * θ a) ∧ ∀ i, ∀ x ∈ I i, θ x ∈ I i}
  add_mem' {θ θ'} h h' := by
    refine ⟨fun a b => ?_, fun i x hx => (I i).add_mem (h.2 i x hx) (h'.2 i x hx)⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, h.1, h'.1]
    ring
  zero_mem' := by
    refine ⟨fun a b => ?_, fun i _ _ => (I i).zero_mem⟩
    rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, mul_zero, add_zero]
  smul_mem' c θ h := by
    refine ⟨fun a b => ?_, fun i x hx => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, h.1, smul_add,
        mul_smul_comm, mul_smul_comm]
    · rw [LinearMap.smul_apply, Algebra.smul_def]
      exact (I i).mul_mem_left _ (h.2 i x hx)

/-- `D'` is the restriction of `D` along `φ`. -/
def Restricts [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (D : R → R) (D' : S → S) :
    Prop := ∀ x, D' (φ x) = φ (D x)

end general

variable {K : Type*} [Field K] {n : ℕ}

/-- The restriction from the chart Spec `K[z]` to the overlap. -/
noncomputable def res₀ (K : Type*) [Field K] : K[X] →ₐ[K] K[T;T⁻¹] := toLaurentAlg

/-- The restriction from the chart Spec `K[w]` to the overlap, `w = 1/z`. -/
noncomputable def resInf (K : Type*) [Field K] : K[X] →ₐ[K] K[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := K)).toAlgHom.comp toLaurentAlg

/-- The ideals of the points on the chart Spec `K[z]`. -/
noncomputable def I₀ (σ : Fin n → K) (i : Fin n) : Ideal K[X] := Ideal.span {X - Polynomial.C (σ i)}

/-- The ideals of the points on the chart Spec `K[w]`. -/
noncomputable def IInf (σ : Fin n → K) (i : Fin n) : Ideal K[X] :=
  Ideal.span {1 - Polynomial.C (σ i) * X}

/-- The ideals of the points on the overlap. -/
noncomputable def I₀₁ (σ : Fin n → K) (i : Fin n) : Ideal K[T;T⁻¹] :=
  Ideal.span {T 1 - LaurentPolynomial.C (σ i)}

/-- The Čech coboundaries: differences of logarithmic relative vector fields on the two charts. -/
def Coboundary (σ : Fin n → K) : Submodule K (LogTangent K (I₀₁ σ)) where
  carrier := {θ | ∃ u ∈ LogTangent K (I₀ σ), ∃ v ∈ LogTangent K (IInf σ),
    ∃ u' ∈ LogTangent K (I₀₁ σ), ∃ v' ∈ LogTangent K (I₀₁ σ),
      Restricts (res₀ K) u u' ∧ Restricts (resInf K) v v' ∧ θ.1 = u' - v'}
  add_mem' := by
    rintro θ₁ θ₂ ⟨u, hu, v, hv, u', hu', v', hv', h1, h2, h3⟩ ⟨w, hw, z, hz, w', hw', z', hz', h4, h5, h6⟩
    refine ⟨u + w, add_mem hu hw, v + z, add_mem hv hz, u' + w', add_mem hu' hw', v' + z',
      add_mem hv' hz', fun x => ?_, fun x => ?_, ?_⟩
    · rw [LinearMap.add_apply, LinearMap.add_apply, h1 x, h4 x, map_add]
    · rw [LinearMap.add_apply, LinearMap.add_apply, h2 x, h5 x, map_add]
    · rw [Submodule.coe_add, h3, h6]
      abel
  zero_mem' := by
    refine ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, fun x => ?_, fun x => ?_, ?_⟩
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [sub_zero]
      rfl
  smul_mem' := by
    rintro c θ ⟨u, hu, v, hv, u', hu', v', hv', h1, h2, h3⟩
    refine ⟨c • u, Submodule.smul_mem _ c hu, c • v, Submodule.smul_mem _ c hv, c • u',
      Submodule.smul_mem _ c hu', c • v', Submodule.smul_mem _ c hv', fun x => ?_, fun x => ?_, ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, h1 x, map_smul]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, h2 x, map_smul]
    · rw [Submodule.coe_smul, h3, smul_sub]

/-- The first Čech cohomology of the logarithmic relative tangent sheaf. -/
abbrev H1 (σ : Fin n → K) : Type _ := Classes (LogTangent K (I₀₁ σ)) (Coboundary σ)

/-- `θ` is a Kodaira-Spencer cocycle for `δ`: the difference on the overlap of logarithmic lifts of `δ`
to the two charts. -/
def KSCocycle (σ : Fin n → K) (δ : Derivation ℤ K K) (θ : LogTangent K (I₀₁ σ)) : Prop :=
  ∃ (D₀ DInf : K[X] → K[X]) (D₀' DInf' : K[T;T⁻¹] → K[T;T⁻¹]),
    LogLift (I₀ σ) δ D₀ ∧ LogLift (IInf σ) δ DInf ∧ IsDer D₀' ∧ IsDer DInf' ∧ Restricts (res₀ K) D₀ D₀' ∧
      Restricts (resInf K) DInf DInf' ∧ ∀ x, θ.1 x = D₀' x - DInf' x

/-- `κ` is the logarithmic Kodaira-Spencer map: it sends `δ` to the class of its cocycles. -/
def IsKodairaSpencer (σ : Fin n → K) (κ : Derivation ℤ K K →ₗ[K] H1 σ) : Prop :=
  ∀ δ θ, KSCocycle σ δ θ → κ δ = cls (Coboundary σ) θ

/-- `δ` lifts to a logarithmic derivation of the whole marked line. -/
def GlobalLift (σ : Fin n → K) (δ : Derivation ℤ K K) : Prop :=
  ∃ (D₀ DInf : K[X] → K[X]) (D' : K[T;T⁻¹] → K[T;T⁻¹]),
    LogLift (I₀ σ) δ D₀ ∧ LogLift (IInf σ) δ DInf ∧ IsDer D' ∧ Restricts (res₀ K) D₀ D' ∧
      Restricts (resInf K) DInf D'

/-- The cross ratio of four points. -/
def crossRatio (σ : Fin 4 → K) : K :=
  ((σ 0 - σ 2) * (σ 1 - σ 3)) / ((σ 0 - σ 3) * (σ 1 - σ 2))

theorem main :
    ∀ (K : Type*) [Field K],
      -- the logarithmic Kodaira-Spencer map exists and is unique
      (∀ (n : ℕ) (σ : Fin n → K), Function.Injective σ →
        (∀ δ, ∃ θ, KSCocycle σ δ θ) ∧ ∃! κ, IsKodairaSpencer σ κ) ∧
      (∀ (n : ℕ) (σ : Fin n → K), Function.Injective σ → ∀ κ, IsKodairaSpencer σ κ →
        -- it is the obstruction to a global logarithmic lift
        (∀ δ, κ δ = 0 ↔ GlobalLift σ δ) ∧
        -- it vanishes at δ exactly when the points move by a Riccati equation
        (∀ δ, κ δ = 0 ↔ ∃ a b c : K, ∀ i, δ (σ i) = a + b * σ i + c * σ i ^ 2) ∧
        -- up to three points there are no logarithmic deformations
        (n ≤ 3 → κ = 0)) ∧
      -- for four points it is the derivative of the cross ratio that decides
      (∀ σ : Fin 4 → K, Function.Injective σ → ∀ κ, IsKodairaSpencer σ κ →
        ∀ δ, κ δ = 0 ↔ δ (crossRatio σ) = 0) := by
  sorry

end OMA.S_mo_373777
