import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.WittVector.Basic

/-!
# MathOverflow 380625: Local deformation ring for equal generalized Hodge-Tate weights

Let `K` be a finite extension of `ℚ_p`, let `𝔽` be a finite field of characteristic `p`, and let
`ρbar : Gal(Kbar / K) → GL_2(𝔽)` be a continuous residual representation. Given an integer `a`,
this file asks whether the universal framed deformation ring `R^□_{ρbar}` over `W(𝔽)` admits a
`p`-torsionfree quotient `R^{a,a}_{ρbar}` cutting out the integral local points whose generic-fiber
representations have generalized Hodge-Tate weights (the eigenvalues of Sen's operator) equal to
the multiset `{a, a}`.

Source: https://mathoverflow.net/questions/380625
-/

namespace OMA.S_mo_380625

/-- The absolute Galois group `Gal(ℚbar_p / K)` of an extension `K / ℚ_p` inside `PadicAlgCl p`,
equipped with its Krull topology. -/
abbrev GalGroup (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : Type :=
  PadicAlgCl p ≃ₐ[K] PadicAlgCl p

/-- Continuity of a residual representation `ρbar : Gal(Kbar / K) → GL_2(𝔽)` with respect to the
Krull topology on `GalGroup p K` and the discrete topology on `GL_2(𝔽)`. -/
def IsContinuousModRep (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (𝔽 : Type) [Field 𝔽]
    (ρbar : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) 𝔽) : Prop :=
  ∀ g₀ : GalGroup p K, ∃ U ∈ nhds g₀, ∀ g ∈ U, ρbar g = ρbar g₀

/-- A complete Noetherian local `W(𝔽)`-algebra with residue field `𝔽`. -/
structure CoeffAlg (p : ℕ) [Fact p.Prime] (𝔽 : Type) [Field 𝔽] [CharP 𝔽 p] where
  Carrier : Type
  [commRing : CommRing Carrier]
  [isLocalRing : IsLocalRing Carrier]
  [isNoetherianRing : IsNoetherianRing Carrier]
  [isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal Carrier) Carrier]
  str : WittVector p 𝔽 →+* Carrier
  str_isLocal : IsLocalHom str
  res : Carrier →+* 𝔽
  res_comp_str : res.comp str = WittVector.constantCoeff
  ker_res : RingHom.ker res = IsLocalRing.maximalIdeal Carrier

instance coeffAlgCommRing {p : ℕ} [Fact p.Prime] {𝔽 : Type} [Field 𝔽] [CharP 𝔽 p]
    (A : CoeffAlg p 𝔽) : CommRing A.Carrier :=
  A.commRing

instance coeffAlgIsLocalRing {p : ℕ} [Fact p.Prime] {𝔽 : Type} [Field 𝔽] [CharP 𝔽 p]
    (A : CoeffAlg p 𝔽) : IsLocalRing A.Carrier :=
  A.isLocalRing

instance coeffAlgIsNoetherianRing {p : ℕ} [Fact p.Prime] {𝔽 : Type} [Field 𝔽] [CharP 𝔽 p]
    (A : CoeffAlg p 𝔽) : IsNoetherianRing A.Carrier :=
  A.isNoetherianRing

instance coeffAlgIsAdicComplete {p : ℕ} [Fact p.Prime] {𝔽 : Type} [Field 𝔽] [CharP 𝔽 p]
    (A : CoeffAlg p 𝔽) : IsAdicComplete (IsLocalRing.maximalIdeal A.Carrier) A.Carrier :=
  A.isAdicComplete

/-- A local `W(𝔽)`-algebra homomorphism of complete Noetherian local `W(𝔽)`-algebras inducing
the identity on `𝔽`. -/
structure CoeffHom {p : ℕ} [Fact p.Prime] {𝔽 : Type} [Field 𝔽] [CharP 𝔽 p]
    (A B : CoeffAlg p 𝔽) where
  hom : A.Carrier →+* B.Carrier
  isLocal : IsLocalHom hom
  comp_str : hom.comp A.str = B.str
  res_comp : B.res.comp hom = A.res

/-- A continuous framed lift `ρ : Gal(Kbar / K) → GL_2(A)` of `ρbar` to `A : CoeffAlg p 𝔽`. -/
def IsFramedLift (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (𝔽 : Type) [Field 𝔽] [CharP 𝔽 p]
    (ρbar : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) 𝔽)
    (A : CoeffAlg p 𝔽)
    (ρ : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier) : Prop :=
  (∀ (i j : Fin 2) (g₀ : GalGroup p K) (n : ℕ),
    ∃ U ∈ nhds g₀, ∀ g ∈ U,
      (ρ g).1 i j - (ρ g₀).1 i j ∈ IsLocalRing.maximalIdeal A.Carrier ^ n) ∧
  (∀ (g : GalGroup p K) (i j : Fin 2), A.res ((ρ g).1 i j) = (ρbar g).1 i j)

/-- Universal property of the framed deformation ring `R^□_{ρbar}` over `W(𝔽)`. -/
def IsUniversalFramedDeformationRing (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (𝔽 : Type) [Field 𝔽] [CharP 𝔽 p]
    (ρbar : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) 𝔽)
    (Rsq : CoeffAlg p 𝔽)
    (ρsq : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) Rsq.Carrier) : Prop :=
  IsFramedLift p K 𝔽 ρbar Rsq ρsq ∧
  ∀ (A : CoeffAlg p 𝔽)
    (ρ : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier),
    IsFramedLift p K 𝔽 ρbar A ρ →
    ∃! φ : CoeffHom Rsq A,
      ∀ (g : GalGroup p K) (i j : Fin 2), φ.hom ((ρsq g).1 i j) = (ρ g).1 i j

/-- A ring `R` is `p`-torsionfree if multiplication with `(p : R)` has trivial kernel. -/
def IsPTorsionFree (p : ℕ) (R : Type) [CommRing R] : Prop :=
  ∀ r : R, (p : R) * r = 0 → r = 0

/-- A local homomorphism `x : R →+* 𝒪_E` into the valuation ring of a finite extension `E / ℚ_p`,
viewed via its composition into `E`. -/
def IsIntegralLocalPoint (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [IsLocalRing R]
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : R →+* E) : Prop :=
  (∀ r : R, ‖((x r : E) : PadicAlgCl p)‖ ≤ 1) ∧
  (∀ r ∈ IsLocalRing.maximalIdeal R, ‖((x r : E) : PadicAlgCl p)‖ < 1)

/-- The `p`-adic cyclotomic character `χ : Gal(ℚbar_p / L) → ℤ_pˣ`. -/
def IsCyclotomicChar (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (χ : GalGroup p L →* ℤ_[p]ˣ) : Prop :=
  ∀ (n : ℕ) (ζ : PadicAlgCl p), ζ ^ (p ^ n) = 1 →
    ∀ g : GalGroup p L, g ζ = ζ ^ PadicInt.appr (χ g : ℤ_[p]) n

/-- The `p`-adic logarithm series `log_p(u) = ∑_{k ≥ 0} (-1)^k (u - 1)^{k+1} / (k + 1)` on the
principal units `‖u - 1‖ < 1` of `ℤ_p`. -/
noncomputable def padicLogOne (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) : ℚ_[p] :=
  ∑' k : ℕ,
    (-1 : ℚ_[p]) ^ k * (((u - 1 : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) / ((k + 1 : ℕ) : ℚ_[p])

/-- The compositum `K(τ(E))` in `PadicAlgCl p` for an embedding `τ : E →ₐ[ℚ_p] PadicAlgCl p`. -/
noncomputable def baseField (p : ℕ) [Fact p.Prime]
    (K E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (τ : E →ₐ[ℚ_[p]] PadicAlgCl p) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  K ⊔ τ.fieldRange

/-- Restriction of automorphisms from `Gal(ℚbar_p / K(τ(E)))` to `Gal(ℚbar_p / K)`. -/
noncomputable def restrictToBase (p : ℕ) [Fact p.Prime]
    (K E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (τ : E →ₐ[ℚ_[p]] PadicAlgCl p)
    (g : GalGroup p (baseField p K E τ)) : GalGroup p K :=
  let _ : Algebra K (baseField p K E τ) :=
    (IntermediateField.inclusion (le_sup_left : K ≤ baseField p K E τ)).toAlgebra
  let _ : IsScalarTower K (baseField p K E τ) (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  g.restrictScalars K

/-- The `p`-power cyclotomic extension `L_∞ = L(μ_{p^∞})` inside `PadicAlgCl p`. -/
noncomputable def cyclotomicTower (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p]
    ((L : Set (PadicAlgCl p)) ∪ {ζ : PadicAlgCl p | ∃ n : ℕ, ζ ^ (p ^ n) = 1})

/-- The `ℂ_p`-semilinear action of `Gal(ℚbar_p / K(τ(E)))` on `V ⊗_{E, τ} ℂ_p ≅ ℂ_p^2`. -/
noncomputable def semilinAct (p : ℕ) [Fact p.Prime]
    (K E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ρ : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (τ : E →ₐ[ℚ_[p]] PadicAlgCl p)
    (g : GalGroup p (baseField p K E τ)) (w : Fin 2 → ℂ_[p]) : Fin 2 → ℂ_[p] :=
  fun i => ∑ j : Fin 2,
    ((τ ((ρ (restrictToBase p K E τ g)).1 i j) : PadicAlgCl p) : ℂ_[p]) *
      UniformSpace.Completion.map g (w j)

/-- Action of a `2 × 2` matrix `Θ` over `L_∞` on the `j`-th basis vector of `(v 0, v 1)`. -/
noncomputable def senVecApply (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (v : Fin 2 → Fin 2 → ℂ_[p])
    (Θ : Matrix (Fin 2) (Fin 2) (cyclotomicTower p L)) (j : Fin 2) : Fin 2 → ℂ_[p] :=
  fun i =>
    (((Θ 0 j : cyclotomicTower p L) : PadicAlgCl p) : ℂ_[p]) * v 0 i +
      (((Θ 1 j : cyclotomicTower p L) : PadicAlgCl p) : ℂ_[p]) * v 1 i

/-- The `ℂ_p`-representation `V ⊗_{E, τ} ℂ_p` attached to `ρ` and `τ` has Sen operator whose
characteristic polynomial is `(X - a)^2`, i.e., generalized Hodge-Tate weights `{a, a}`. -/
def HasSenWeightsEqual (p : ℕ) [Fact p.Prime]
    (K E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ρ : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) E)
    (τ : E →ₐ[ℚ_[p]] PadicAlgCl p) (a : ℤ) : Prop :=
  let L := baseField p K E τ
  let Linf := cyclotomicTower p L
  ∃ (v : Fin 2 → Fin 2 → ℂ_[p]) (Θ : Matrix (Fin 2) (Fin 2) Linf),
    v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 ∧
    (∀ g : GalGroup p L, (∀ z ∈ Linf, g z = z) →
      ∀ j : Fin 2, semilinAct p K E ρ τ g (v j) = v j) ∧
    (∃ U ∈ nhds (1 : GalGroup p L), ∀ g ∈ U, ∀ j : Fin 2,
      ∃ c₀ c₁ : Linf, ∀ i : Fin 2,
        semilinAct p K E ρ τ g (v j) i =
          (((c₀ : Linf) : PadicAlgCl p) : ℂ_[p]) * v 0 i +
            (((c₁ : Linf) : PadicAlgCl p) : ℂ_[p]) * v 1 i) ∧
    (∀ χ : GalGroup p L →* ℤ_[p]ˣ, IsCyclotomicChar p L χ →
      ∀ (j : Fin 2) (ε : ℝ), 0 < ε →
        ∃ V ∈ nhds (1 : GalGroup p L), ∀ g ∈ V,
          ‖(χ g : ℤ_[p]) - 1‖ < 1 ∧
          ∀ i : Fin 2,
            ‖semilinAct p K E ρ τ g (v j) i - v j i -
              ((padicLogOne p (χ g : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) *
                senVecApply p L v Θ j i‖ ≤
              ε * ‖((padicLogOne p (χ g : ℤ_[p]) : ℚ_[p]) : ℂ_[p])‖) ∧
    Θ.charpoly = (Polynomial.X - Polynomial.C (a : Linf)) ^ 2

/-- A `2`-dimensional `E`-linear representation `ρ` of `Gal(Kbar / K)` has generalized
Hodge-Tate weights equal to the multiset `{a, a}` along every embedding `τ : E ↪ ℚbar_p`. -/
def HasEqualGeneralizedHTWeights (p : ℕ) [Fact p.Prime]
    (K E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ρ : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) E) (a : ℤ) : Prop :=
  ∀ τ : E →ₐ[ℚ_[p]] PadicAlgCl p, HasSenWeightsEqual p K E ρ τ a

/-- Existence of a `p`-torsionfree universal framed deformation quotient `R^{a,a}_{ρbar}` of
`R^□_{ρbar}` parametrizing lifts whose generic fiber has generalized Hodge-Tate weights
`{a, a}`. -/
def HasEqualGHTFramedDeformationRing (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [CharP 𝔽 p]
    (ρbar : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) 𝔽)
    (a : ℤ) : Prop :=
  ∀ (Rsq : CoeffAlg p 𝔽)
    (ρsq : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) Rsq.Carrier),
    IsUniversalFramedDeformationRing p K 𝔽 ρbar Rsq ρsq →
    ∃ I : Ideal Rsq.Carrier,
      IsPTorsionFree p (Rsq.Carrier ⧸ I) ∧
      ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
        FiniteDimensional ℚ_[p] E →
        ∀ x : Rsq.Carrier →+* E,
          IsIntegralLocalPoint p E x →
          (I ≤ RingHom.ker x ↔
            HasEqualGeneralizedHTWeights p K E
              ((Matrix.GeneralLinearGroup.map x).comp ρsq) a)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
      (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [CharP 𝔽 p]
      (ρbar : GalGroup p K →* Matrix.GeneralLinearGroup (Fin 2) 𝔽),
      IsContinuousModRep p K 𝔽 ρbar →
      ∀ a : ℤ, HasEqualGHTFramedDeformationRing p K 𝔽 ρbar a := by
  sorry

end OMA.S_mo_380625
