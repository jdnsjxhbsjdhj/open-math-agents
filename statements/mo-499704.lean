import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Signs of de Rham cycle class maps

Source: https://mathoverflow.net/questions/499704
Credit: @592pmp4wyd-dot

The source asks whether the Esnault–Viehweg cycle class of a subvariety
`Y ⊆ X` of codimension `p` in a smooth complex variety `X`, constructed
locally from the form `dt₁ ∧ ⋯ ∧ dtₚ / (t₁ ⋯ tₚ)` on the complement of
`Y` (where the `tᵢ` are local defining functions whose zero divisors are
nonsingular and meet transversally) by applying the boundary map into
local cohomology `H^p_Y(X(ℂ), Ω^p)`, coincides with the cycle class
defined by the integration current `ω ↦ ∫_{Y^sm(ℂ)} ω` — with the same
normalization by powers of `2πi` — or differs from it by a sign.  Their
Remark 6.4(b) asserts that it agrees with the Betti cycle class.  The
definite mathematical content formalized in `main` is that assertion:
the Esnault–Viehweg class equals the currents class, and under the
comparison isomorphism it equals `(2πi)^p` times the Betti class (the
sign is `+1`, for every `p`, including the `p = 1` case discussed in the
source via the Kerr–Lewis–Müller-Stach residue lemma).

Mathlib has no currents, local cohomology, or cycle class maps, so the
missing theory is recorded as explicit characterizing data that `main`
quantifies over, in the style of other statements in this repository:

* `X` is presented concretely: an analytic atlas of charts into `ℂ^n`
  with analytic transitions, together with a projective presentation by
  a homogeneous prime ideal (the analytification of a smooth projective
  variety; the affine case is included by taking the closure, the cycle
  class being local on `X`).
* `Y` is a closed analytic subset of codimension `p`: locally the common
  zero locus of `p` holomorphic functions `t₁, …, tₚ`, each cutting out
  a nonsingular divisor, with linearly independent differentials along
  `Y` (transverse intersection), and `Y^sm` is a dense open subset of
  `Y` over which the integration current integrates.
* The cohomology groups `H^p_Y(X, Ω^p)`, `H^{p-1}(X ∖ Y, Ω^p)`,
  `H^{2p}_Y(X; ℂ)`, the currents cohomology, and the test forms are
  recorded with their standard characterizing properties: the local
  cohomology long exact sequence (restriction, boundary, forget
  supports, exactness), the currents complex quasi-isomorphic to
  `Ω^•_X`, the integration current characterized by its pairing
  `η ↦ ∫_{Y^sm} η` with test forms (pairing determines the class), the
  Esnault–Viehweg class as the boundary of the local class represented
  by `dt₁ ∧ ⋯ ∧ dtₚ / (t₁ ⋯ tₚ)` (characterized by residue `1` along
  `Y` and invariance under change of defining functions), and the
  comparison isomorphism sending the currents class to `(2πi)^p` times
  the Betti class (Griffiths–Harris, p. 398; Voisin I, 11.1.2).

What is *not* assumed is any relation between the Esnault–Viehweg class
and the currents/Betti class: that equality, i.e. that Remark 6.4(b)
holds as stated with no sign, is exactly `main`.
-/

namespace OMA.S_mo_499704

/-- Scaling equivalence on `ℂ^{N+1}`, for the projective presentation. -/
def ScalingRel (N : ℕ) (z w : Fin (N + 1) → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ i, w i = c * z i

instance (N : ℕ) : Setoid (Fin (N + 1) → ℂ) where
  r := ScalingRel N
  iseqv :=
    { refl := fun z => ⟨1, one_ne_zero, fun i => by simp⟩
      symm := by
        rintro z w ⟨c, hc, h⟩
        exact ⟨c⁻¹, inv_ne_zero hc, fun i => by
          rw [h i]; field_simp⟩
      trans := by
        rintro z w u ⟨c, hc, h⟩ ⟨d, hd, h'⟩
        exact ⟨d * c, mul_ne_zero hd hc, fun i => by
          rw [h' i, h i]; ring⟩ }

/-- Projective space `ℙ^N(ℂ)` as nonzero vectors modulo scaling
(the zero vector is its own class and is excluded where used). -/
def ProjectiveSpace (N : ℕ) : Type :=
  Quotient (inferInstance : Setoid (Fin (N + 1) → ℂ))

/-- A smooth complex variety of dimension `n`, presented by its
analytification: an analytic atlas, and a projective presentation by a
homogeneous prime ideal. -/
structure SmoothComplexVariety (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  [nonempty : Nonempty X]
  ι : Type
  U : ι → Set X
  chart : ∀ i, X → EuclideanSpace ℂ (Fin n)
  U_open : ∀ i, IsOpen (U i)
  U_cover : ∀ x : X, ∃ i, x ∈ U i
  chart_inj : ∀ i, Set.InjOn (chart i) (U i)
  chart_image_open : ∀ i, IsOpen (chart i '' U i)
  chart_cont : ∀ i, ContinuousOn (chart i) (U i)
  chart_inv_cont : ∀ i,
    ContinuousOn (Function.invFunOn (chart i) (U i)) (chart i '' U i)
  transition_analytic : ∀ i j,
    AnalyticOn ℂ (chart j ∘ Function.invFunOn (chart i) (U i))
      (chart i '' (U i ∩ U j))
  N : ℕ
  ideal : Ideal (MvPolynomial (Fin (N + 1)) ℂ)
  ideal_prime : ideal.IsPrime
  ideal_homogeneous : ∀ f ∈ ideal, ∃ d, f.IsHomogeneous d
  projEmbed : X → ProjectiveSpace N
  projEmbed_inj : Function.Injective projEmbed
  projEmbed_image : ∀ z : Fin (N + 1) → ℂ, z ≠ 0 →
    ((Quotient.mk'' z : ProjectiveSpace N) ∈ Set.range projEmbed ↔
      ∀ f ∈ ideal, MvPolynomial.eval z f = 0)

instance {n : ℕ} (V : SmoothComplexVariety n) : TopologicalSpace V.X := V.top
instance {n : ℕ} (V : SmoothComplexVariety n) : Nonempty V.X := V.nonempty

/-- The full data of the two cycle class constructions for a subvariety
`Y` of codimension `p` in a smooth complex variety of dimension `n`,
with the standard characterizing properties of each construction, but
no assumed relation between the two classes. -/
structure CycleClassSystem (n p : ℕ) (V : SmoothComplexVariety n) where
  hp : p ≤ n
  Y : Set V.X
  Ysm : Set V.X
  Y_closed : IsClosed Y
  Ysm_subset : Ysm ⊆ Y
  Ysm_open_in_Y : ∃ W : Set V.X, IsOpen W ∧ W ∩ Y = Ysm
  Ysm_dense : Y ⊆ closure Ysm
  /-- Codimension `p`, Esnault–Viehweg local form: near every point of
  `Y`, `Y` is cut out by `p` holomorphic functions whose zero divisors
  are nonsingular and meet transversally. -/
  local_defining : ∀ x ∈ Y, ∃ i, x ∈ V.U i ∧
    ∃ t : Fin p → V.X → ℂ,
      (∀ k, AnalyticOn ℂ
        (t k ∘ Function.invFunOn (V.chart i) (V.U i)) (V.chart i '' V.U i)) ∧
      (∀ y ∈ V.U i, y ∈ Y ↔ ∀ k, t k y = 0) ∧
      (∀ k, ∀ y ∈ V.U i, t k y = 0 →
        fderiv ℂ (t k ∘ Function.invFunOn (V.chart i) (V.U i))
          (V.chart i y) ≠ 0) ∧
      (∀ y ∈ V.U i ∩ Y,
        LinearIndependent ℂ (fun k =>
          fderiv ℂ (t k ∘ Function.invFunOn (V.chart i) (V.U i))
            (V.chart i y)))
  /-- `H^p_Y(X(ℂ), Ω^p)`, de Rham cohomology with supports in `Y`. -/
  DeRhamLocal : Type
  [instAddDeRham : AddCommGroup DeRhamLocal]
  [instModuleDeRham : Module ℂ DeRhamLocal]
  /-- `H^{p-1}(X(ℂ) ∖ Y(ℂ), Ω^p)` (zero for `p = 0`). -/
  ComplementCohom : Type
  [instAddComplement : AddCommGroup ComplementCohom]
  [instModuleComplement : Module ℂ ComplementCohom]
  /-- `H^{p-1}(X(ℂ), Ω^p)` and `H^p(X(ℂ), Ω^p)`, for the long exact
  sequence of local cohomology. -/
  GlobalCohomPrev : Type
  [instAddGlobalPrev : AddCommGroup GlobalCohomPrev]
  [instModuleGlobalPrev : Module ℂ GlobalCohomPrev]
  GlobalCohom : Type
  [instAddGlobal : AddCommGroup GlobalCohom]
  [instModuleGlobal : Module ℂ GlobalCohom]
  /-- `H^{2p}_Y(X(ℂ); ℂ)`, Betti cohomology with supports. -/
  BettiLocal : Type
  [instAddBetti : AddCommGroup BettiLocal]
  [instModuleBetti : Module ℂ BettiLocal]
  /-- Cohomology of the currents complex with supports in `Y`,
  quasi-isomorphic to `Ω^•_X`. -/
  CurrentsCohom : Type
  [instAddCurrents : AddCommGroup CurrentsCohom]
  [instModuleCurrents : Module ℂ CurrentsCohom]
  /-- Compactly supported smooth test forms of bidegree `(n-p, n-p)`. -/
  TestForms : Type
  [instAddTest : AddCommGroup TestForms]
  [instModuleTest : Module ℂ TestForms]
  restriction : GlobalCohomPrev →ₗ[ℂ] ComplementCohom
  boundary : ComplementCohom →ₗ[ℂ] DeRhamLocal
  forgetSupports : DeRhamLocal →ₗ[ℂ] GlobalCohom
  exact_boundary_restriction :
    ∀ ξ, boundary (restriction ξ) = 0
  exact_forget_boundary :
    ∀ ξ, forgetSupports (boundary ξ) = 0
  exact_at_local :
    ∀ c : DeRhamLocal, forgetSupports c = 0 →
      ∃ ξ, boundary ξ = c
  currentsQuasiIso : CurrentsCohom ≃ₗ[ℂ] DeRhamLocal
  comparison : DeRhamLocal →ₗ[ℂ] BettiLocal
  comparison_bijective : Function.Bijective comparison
  bettiClass : BettiLocal
  currentsClass : CurrentsCohom
  /-- The currents cycle class, transported along the quasi-isomorphism
  between currents and holomorphic forms. -/
  currentClass : DeRhamLocal
  currentClass_eq : currentClass = currentsQuasiIso currentsClass
  /-- The currents class agrees with the Betti class, with the usual
  `(2πi)^p` normalization (Griffiths–Harris; Voisin). -/
  comparison_current :
    comparison currentClass = (2 * Real.pi * Complex.I) ^ p • bettiClass
  pairing : DeRhamLocal →ₗ[ℂ] (TestForms →ₗ[ℂ] ℂ)
  pairing_injective : Function.Injective pairing
  integralY : TestForms →ₗ[ℂ] ℂ
  /-- The integration current: `η ↦ ∫_{Y^sm(ℂ)} η`. -/
  current_pairing : ∀ η, pairing currentClass η = integralY η
  /-- Residue along `Y` of a class on the complement, and of a local
  cohomology class; the boundary map preserves residues. -/
  residueComplement : ComplementCohom →ₗ[ℂ] ℂ
  residueLocal : DeRhamLocal →ₗ[ℂ] ℂ
  residue_boundary :
    ∀ ξ, residueLocal (boundary ξ) = residueComplement ξ
  residue_current : residueLocal currentClass = 1
  /-- The local class represented by
  `dt₁ ∧ ⋯ ∧ dtₚ / (t₁ ⋯ tₚ)` on `X ∖ Y`, for local defining
  functions `t` as in `local_defining`. -/
  cechClass : (Fin p → V.X → ℂ) → ComplementCohom
  cechClass_residue :
    ∀ t : Fin p → V.X → ℂ, residueComplement (cechClass t) = 1
  /-- Independent of the choice of defining functions: two systems
  cutting out the same `Y` locally give the same class. -/
  cechClass_invariant :
    ∀ (i : V.ι) (t t' : Fin p → V.X → ℂ),
      (∀ y ∈ V.U i, y ∈ Y ↔ ∀ k, t k y = 0) →
      (∀ y ∈ V.U i, y ∈ Y ↔ ∀ k, t' k y = 0) →
      cechClass t = cechClass t'
  localClass : ComplementCohom
  localClass_eq :
    ∀ (i : V.ι) (t : Fin p → V.X → ℂ),
      (∀ y ∈ V.U i, y ∈ Y ↔ ∀ k, t k y = 0) →
      localClass = cechClass t
  /-- The Esnault–Viehweg cycle class: boundary of the local class. -/
  evClass : DeRhamLocal
  evClass_eq : evClass = boundary localClass
  /-- In codimension `0` both constructions give the fundamental class
  of the component `Y = X` by definition. -/
  evClass_codim_zero : p = 0 → evClass = currentClass

instance {n p : ℕ} {V : SmoothComplexVariety n}
    (S : CycleClassSystem n p V) : AddCommGroup S.DeRhamLocal :=
  S.instAddDeRham
instance {n p : ℕ} {V : SmoothComplexVariety n}
    (S : CycleClassSystem n p V) : Module ℂ S.DeRhamLocal :=
  S.instModuleDeRham
instance {n p : ℕ} {V : SmoothComplexVariety n}
    (S : CycleClassSystem n p V) : AddCommGroup S.BettiLocal :=
  S.instAddBetti
instance {n p : ℕ} {V : SmoothComplexVariety n}
    (S : CycleClassSystem n p V) : Module ℂ S.BettiLocal :=
  S.instModuleBetti

/-- The Esnault–Viehweg cycle class coincides with the currents cycle
class, with the same normalization by powers of `2πi` — Remark 6.4(b)
holds as stated, with no sign — for every smooth complex variety `X`
and subvariety `Y ⊆ X` of codimension `p`. -/
theorem main :
    ∀ (n p : ℕ) (V : SmoothComplexVariety n)
      (S : CycleClassSystem n p V),
      S.evClass = S.currentClass ∧
        S.comparison S.evClass =
          (2 * Real.pi * Complex.I) ^ p • S.bettiClass := by
  sorry

end OMA.S_mo_499704
