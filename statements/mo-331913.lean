import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.RingTheory.Ideal.Operations

open scoped ContDiff

/-!
# Kähler manifold not deformable to singular projective variety

Source: https://mathoverflow.net/questions/331913
Credit: @592pmp4wyd-dot

A family is a proper holomorphic map from a complex-analytic space
(presented by an analytic atlas: local models are zero loci of holomorphic
maps on open subsets of some `ℂ^N`, with holomorphic transition extensions)
to the unit disk, a submersion over the punctured disk.  A closed complex
manifold is a compact nonempty analytic manifold modelled on `ℂ^n`.  It is
Kähler when it has an open cover by chart domains carrying strictly
plurisubharmonic local potentials whose differences on overlaps are
pluriharmonic (so `i∂∂̄` of the potentials is a well-defined closed positive
`(1,1)`-form).  The central fibre is required to embed holomorphically in
some projective space with image the zero locus of a homogeneous radical
ideal, with holomorphic inverse in the sense of holomorphic functions; that
is, it is the analytification of a reduced projective `ℂ`-scheme.  Hodge
symmetry and Frölicher degeneration are recorded through a Hodge system:
finite Hodge numbers `h^{p,q}` and Betti numbers satisfying the Frölicher
inequality, with Kähler manifolds satisfying symmetry and degeneration.
The statement is the conjunction of the two questions in the source.
-/

namespace OMA.S_mo_331913

/-- A complex-analytic space presented by an analytic atlas. -/
structure AnalyticSpace where
  X : Type
  [top : TopologicalSpace X]
  ι : Type
  U : ι → Set X
  N : ι → ℕ
  V : ∀ i, Set (Fin (N i) → ℂ)
  F : ∀ i, (Fin (N i) → ℂ) → (Fin (N i) → ℂ)
  e : ∀ i, U i ≃ₜ {z // z ∈ V i ∧ F i z = 0}
  openU : ∀ i, IsOpen (U i)
  cover : ∀ x : X, ∃ i, x ∈ U i
  openV : ∀ i, IsOpen (V i)
  holomorphicF : ∀ i, DifferentiableOn ℂ (F i) (V i)
  transition : ∀ (i j : ι) (z : Fin (N i) → ℂ) (hzV : z ∈ V i) (hzF : F i z = 0),
    ((e i).symm ⟨z, hzV, hzF⟩).1 ∈ U j →
    ∃ W : Set (Fin (N i) → ℂ), IsOpen W ∧ z ∈ W ∧
      ∃ G : (Fin (N i) → ℂ) → (Fin (N j) → ℂ), DifferentiableOn ℂ G W ∧
        ∀ (w : Fin (N i) → ℂ) (_ : w ∈ W) (hwV : w ∈ V i) (hwF : F i w = 0)
          (hwj : ((e i).symm ⟨w, hwV, hwF⟩).1 ∈ U j),
          (e j ⟨((e i).symm ⟨w, hwV, hwF⟩).1, hwj⟩).1 = G w

instance (Y : AnalyticSpace) : TopologicalSpace Y.X := Y.top

/-- Holomorphic functions on an open subset of an analytic space: locally
restrictions of holomorphic functions on the ambient local model. -/
def HolomorphicOn (Y : AnalyticSpace) (S : Set Y.X) (g : Y.X → ℂ) : Prop :=
  ∀ x ∈ S, ∃ i, ∃ hx : x ∈ Y.U i, ∃ W : Set (Fin (Y.N i) → ℂ),
    IsOpen W ∧ (Y.e i ⟨x, hx⟩).1 ∈ W ∧
    ∃ G : (Fin (Y.N i) → ℂ) → ℂ, DifferentiableOn ℂ G W ∧
      ∀ y ∈ S, ∀ hy : y ∈ Y.U i, (Y.e i ⟨y, hy⟩).1 ∈ W →
        g y = G (Y.e i ⟨y, hy⟩).1

/-- A closed complex manifold of complex dimension `n`. -/
def IsClosedComplexManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] : Prop :=
  CompactSpace M ∧ Nonempty M ∧
    IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω M

/-- The real Hessian quadratic form of a function at a point, in direction
`v`. -/
noncomputable def hess {n : ℕ} (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (v : Fin n → ℂ) : ℝ :=
  iteratedFDeriv ℝ 2 f z (fun _ => v)

/-- Strict plurisubharmonicity on an open set, via positivity of the complex
Hessian. -/
def StrictlyPlurisubharmonicOn {n : ℕ} (f : (Fin n → ℂ) → ℝ)
    (U : Set (Fin n → ℂ)) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, ∀ v : Fin n → ℂ, v ≠ 0 →
    0 < hess f z v + hess f z (Complex.I • v)

/-- Pluriharmonicity at a point: vanishing complex Hessian. -/
def PluriharmonicAt {n : ℕ} (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Prop :=
  ∀ v : Fin n → ℂ, hess f z v + hess f z (Complex.I • v) = 0

/-- Kähler, via strictly plurisubharmonic local potentials on chart domains
whose differences on overlaps are pluriharmonic. -/
def IsKahler (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] : Prop :=
  ∃ (ι : Type) (U : ι → Set M) (e : ι → OpenPartialHomeomorph M (Fin n → ℂ))
      (f : ι → (Fin n → ℂ) → ℝ),
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    (∀ i, e i ∈ atlas (Fin n → ℂ) M) ∧ (∀ i, U i ⊆ (e i).source) ∧
    (∀ i, StrictlyPlurisubharmonicOn (f i) ((e i) '' U i)) ∧
    ∀ i j, ∀ x ∈ U i, x ∈ U j →
      PluriharmonicAt (fun z => f i z - f j ((e j) ((e i).symm z))) ((e i) x)

/-- Holomorphic functions on an open subset of a complex manifold, in
charts. -/
def HolomorphicOnManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (S : Set M) (g : M → ℂ) : Prop :=
  ∀ x ∈ S, ∃ e ∈ atlas (Fin n → ℂ) M, x ∈ e.source ∧
    DifferentiableOn ℂ (g ∘ e.symm) (e '' (S ∩ e.source))

/-- Holomorphic functions on a subset of an analytic space, locally
restrictions of holomorphic functions on ambient neighbourhoods. -/
def HolomorphicOnSubset (Y : AnalyticSpace) (A : Set Y.X) (S : Set A)
    (g : A → ℂ) : Prop :=
  ∀ x ∈ S, ∃ T : Set Y.X, IsOpen T ∧ (x : Y.X) ∈ T ∧
    ∃ G : Y.X → ℂ, HolomorphicOn Y T G ∧
      ∀ y ∈ S, (y : Y.X) ∈ T → g y = G y

/-- Projective space as the quotient of nonzero vectors by scaling. -/
def ProjectiveSpace (N : ℕ) : Type :=
  Quotient (Setoid.mk (fun z w : {z : Fin (N + 1) → ℂ // z ≠ 0} =>
    ∃ c : ℂ, c ≠ 0 ∧ w.1 = c • z.1)
    ⟨fun z => ⟨1, one_ne_zero, by simp⟩,
     fun h => by
       obtain ⟨c, hc, h⟩ := h
       refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
       rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul],
     fun h₁ h₂ => by
       obtain ⟨c, hc, h₁⟩ := h₁
       obtain ⟨d, hd, h₂⟩ := h₂
       exact ⟨d * c, mul_ne_zero hd hc, by rw [h₂, h₁, smul_smul]⟩⟩)

noncomputable instance (N : ℕ) : TopologicalSpace (ProjectiveSpace N) := by
  unfold ProjectiveSpace
  infer_instance

/-- The zero locus in projective space of a homogeneous ideal. -/
def ProjectiveZeroLocus (N : ℕ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ProjectiveSpace N) :=
  {p | ∀ z : {z : Fin (N + 1) → ℂ // z ≠ 0}, Quotient.mk _ z = p →
    ∀ q ∈ I, MvPolynomial.eval z.1 q = 0}

/-- Holomorphic functions on an open subset of projective space: locally
ratios of homogeneous polynomials of the same degree. -/
def HolomorphicOnProjective (N : ℕ) (S : Set (ProjectiveSpace N))
    (g : ProjectiveSpace N → ℂ) : Prop :=
  ∀ p ∈ S, ∃ (d : ℕ) (a b : MvPolynomial (Fin (N + 1)) ℂ),
    a.IsHomogeneous d ∧ b.IsHomogeneous d ∧
    ∃ T : Set (ProjectiveSpace N), IsOpen T ∧ p ∈ T ∧ T ⊆ S ∧
      ∀ q ∈ T, ∀ z : {z : Fin (N + 1) → ℂ // z ≠ 0}, Quotient.mk _ z = q →
        MvPolynomial.eval z.1 b ≠ 0 ∧
        g q = MvPolynomial.eval z.1 a / MvPolynomial.eval z.1 b

/-- A subset of an analytic space is the analytification of a reduced
projective `ℂ`-scheme: it embeds holomorphically in some projective space
with image the zero locus of a homogeneous radical ideal, and holomorphic
functions on it locally come from holomorphic functions on projective
space. -/
def IsProjectiveAnalytification (Y : AnalyticSpace) (A : Set Y.X) : Prop :=
  ∃ (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)),
    (∀ q ∈ I, ∃ d, q.IsHomogeneous d) ∧ I.IsRadical ∧
    ∃ Φ : A → ProjectiveSpace N,
      Continuous Φ ∧ Function.Injective Φ ∧
      Set.range Φ = ProjectiveZeroLocus N I ∧
      (∀ S : Set (ProjectiveSpace N), IsOpen S →
        ∀ g : ProjectiveSpace N → ℂ, HolomorphicOnProjective N S g →
          HolomorphicOnSubset Y A (Φ ⁻¹' S) (g ∘ Φ)) ∧
      ∀ S : Set A, IsOpen S → ∀ g : A → ℂ, HolomorphicOnSubset Y A S g →
        ∀ x ∈ S, ∃ T : Set (ProjectiveSpace N), IsOpen T ∧ Φ x ∈ T ∧
          ∃ G : ProjectiveSpace N → ℂ, HolomorphicOnProjective N T G ∧
            ∀ y ∈ S, Φ y ∈ T → g y = G (Φ y)

/-- A family over the unit disk: proper holomorphic map, submersion over the
punctured disk, with `n`-dimensional fibres. -/
structure Family (n : ℕ) where
  Y : AnalyticSpace
  π : Y.X → ℂ
  holomorphicπ : HolomorphicOn Y Set.univ π
  properπ : IsProperMap π
  disk : ∀ x, π x ∈ Metric.ball (0 : ℂ) 1
  submersion : ∀ x, π x ≠ 0 →
    ∃ i, ∃ hx : x ∈ Y.U i, Y.N i = n + 1 ∧
      ∃ W : Set (Fin (Y.N i) → ℂ), IsOpen W ∧ (Y.e i ⟨x, hx⟩).1 ∈ W ∧
        (∀ z ∈ W, z ∈ Y.V i → Y.F i z = 0) ∧
        ∃ G : (Fin (Y.N i) → ℂ) → ℂ, DifferentiableOn ℂ G W ∧
          (∀ y, ∀ hy : y ∈ Y.U i, (Y.e i ⟨y, hy⟩).1 ∈ W →
            π y = G (Y.e i ⟨y, hy⟩).1) ∧
          fderiv ℂ G (Y.e i ⟨x, hx⟩).1 ≠ 0

/-- A closed complex manifold can be put into a family whose central fibre
is the analytification of a reduced projective `ℂ`-scheme: it is
biholomorphic to a nonzero fibre of such a family. -/
def DeformableToProjective (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] : Prop :=
  ∃ (fam : Family n) (t : ℂ), t ≠ 0 ∧ t ∈ Metric.ball (0 : ℂ) 1 ∧
    IsProjectiveAnalytification fam.Y (fam.π ⁻¹' {0}) ∧
    ∃ h : M ≃ₜ (fam.π ⁻¹' {t}),
      (∀ S : Set (fam.π ⁻¹' {t}), IsOpen S →
        ∀ g : (fam.π ⁻¹' {t}) → ℂ,
          HolomorphicOnSubset fam.Y (fam.π ⁻¹' {t}) S g →
          HolomorphicOnManifold n M (h ⁻¹' S) (g ∘ h)) ∧
      ∀ S : Set M, IsOpen S → ∀ g : M → ℂ, HolomorphicOnManifold n M S g →
        HolomorphicOnSubset fam.Y (fam.π ⁻¹' {t}) (h.symm ⁻¹' S) (g ∘ h.symm)

/-- Hodge data for closed complex manifolds: Hodge numbers and Betti
numbers satisfying the Frölicher inequality, with Kähler manifolds
satisfying Hodge symmetry and degeneration of the Frölicher spectral
sequence. -/
structure HodgeSystem where
  hodge : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M], ℕ → ℕ → ℕ
  betti : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M], ℕ → ℕ
  finiteSupport : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (p q : ℕ),
    n < p ∨ n < q → hodge n M p q = 0
  frolicher : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (k : ℕ),
    betti n M k ≤ ∑ p ∈ Finset.range (k + 1), hodge n M p (k - p)
  kahlerSymmetry : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M],
    IsClosedComplexManifold n M → IsKahler n M →
    ∀ p q, hodge n M p q = hodge n M q p
  kahlerDegeneration : ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M],
    IsClosedComplexManifold n M → IsKahler n M →
    ∀ k, betti n M k = ∑ p ∈ Finset.range (k + 1), hodge n M p (k - p)

/-- Hodge symmetry and degeneration of the Frölicher spectral sequence, in
a given Hodge system. -/
def HodgeSymmetryDegeneration (sys : HodgeSystem) (n : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] : Prop :=
  (∀ p q, sys.hodge n M p q = sys.hodge n M q p) ∧
  ∀ k, sys.betti n M k = ∑ p ∈ Finset.range (k + 1), sys.hodge n M p (k - p)

theorem main :
    (∀ sys : HodgeSystem,
      ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (Fin n → ℂ) M),
        IsClosedComplexManifold n M ∧
        HodgeSymmetryDegeneration sys n M ∧
        ¬ DeformableToProjective n M) ∧
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (Fin n → ℂ) M),
      IsClosedComplexManifold n M ∧ IsKahler n M ∧
      ¬ DeformableToProjective n M := by
  sorry

end OMA.S_mo_331913
