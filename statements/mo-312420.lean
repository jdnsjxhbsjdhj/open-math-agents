import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.KrullDimension

/-!
# Singular cohomology ranks of singular non-compact varieties paved by affines

Source: https://mathoverflow.net/questions/312420

Let `X` be a complex algebraic variety (modeled as a quasi-projective subvariety of `ℙ^N(ℂ)`) that
is paved by affine spaces: `∅ = X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_n = X` is a filtration by Zariski-closed
subvarieties of `X` such that each difference `X_{i+1} \ X_i` is a finite disjoint union of copies
of complex affine spaces `ℂ^{d_{ij}}`. Assume `X` is neither compact (in the analytic topology) nor
nonsingular, and that the affine paving is compatible with the decomposition of `X` into its
irreducible components, recording for each cell its dimension `d_{ij}` and the irreducible
components to which it belongs (together with the dimension of each component).

Alexander Woo asks:
1. Are the ranks of the singular cohomology groups of `X` determined by this cell-dimension and
   component-incidence data?
2. Is it even true that the total rank of singular cohomology equals the number of cells?

We formalize the disjunction of these two statements (so a negation refutes both simultaneously).
-/

namespace OMA.S_mo_312420

/-- Complex projective `N`-space `ℙ^N(ℂ)`. -/
abbrev ProjSpace (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- The complex analytic quotient topology on `ℙ^N(ℂ)`. -/
noncomputable abbrev projAnalyticTopology (N : ℕ) : TopologicalSpace (ProjSpace N) :=
  TopologicalSpace.coinduced
    (fun v : {w : Fin (N + 1) → ℂ // w ≠ 0} => Projectivization.mk ℂ v.1 v.2)
    instTopologicalSpaceSubtype

/-- The induced complex analytic subspace topology on a subset `X ⊆ ℙ^N(ℂ)`. -/
noncomputable abbrev analyticSubspaceTopology {N : ℕ}
    (X : Set (ProjSpace N)) : TopologicalSpace X :=
  @instTopologicalSpaceSubtype (ProjSpace N) X (projAnalyticTopology N)

/-- Compactness of `X ⊆ ℙ^N(ℂ)` in the complex analytic topology. -/
def IsAnalyticCompact {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  @IsCompact (ProjSpace N) (projAnalyticTopology N) X

/-- Common projective zero locus of a set of polynomials in `N + 1` variables. -/
def HomogZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ProjSpace N) :=
  {p | ∀ f ∈ S, ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = p → MvPolynomial.eval v f = 0}

/-- A subset of `ℙ^N(ℂ)` is projective Zariski-closed if cut out by homogeneous polynomials. -/
def IsProjZariskiClosed {N : ℕ} (Z : Set (ProjSpace N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d) ∧ Z = HomogZeroLocus S

/-- A quasi-projective complex algebraic subvariety of `ℙ^N(ℂ)` (locally closed in the Zariski
topology). -/
def IsQuasiProjVariety {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  ∃ V W : Set (ProjSpace N), IsProjZariskiClosed V ∧ IsProjZariskiClosed W ∧ X = V \ W

/-- `Z` is a Zariski-closed subset of `X ⊆ ℙ^N(ℂ)`. -/
def IsZariskiClosedIn {N : ℕ} (X Z : Set (ProjSpace N)) : Prop :=
  Z ⊆ X ∧ ∃ F : Set (ProjSpace N), IsProjZariskiClosed F ∧ Z = X ∩ F

/-- The induced Zariski topology on `X ⊆ ℙ^N(ℂ)`. -/
abbrev zariskiTopology {N : ℕ} (X : Set (ProjSpace N)) : TopologicalSpace X :=
  TopologicalSpace.generateFrom
    {U : Set X | ∃ F : Set (ProjSpace N), IsProjZariskiClosed F ∧ U = {x : X | x.1 ∉ F}}

/-- The `i`-th standard affine chart `ℂ^N → ℂ^{N+1}` inserting `1` in coordinate `i`. -/
def affineChartVec {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  i.insertNth 1 x

/-- Preimage of `X ⊆ ℙ^N(ℂ)` in the `i`-th standard affine chart `U_i ≅ ℂ^N`. -/
def affineChartSlice {N : ℕ} (X : Set (ProjSpace N)) (i : Fin (N + 1)) : Set (Fin N → ℂ) :=
  {x | ∀ h : affineChartVec i x ≠ 0, Projectivization.mk ℂ (affineChartVec i x) h ∈ X}

/-- Nonsingularity of `X ⊆ ℙ^N(ℂ)` via the Jacobian criterion on standard affine charts. -/
def IsNonsingular {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  ∀ (i : Fin (N + 1)) (x : Fin N → ℂ), x ∈ affineChartSlice X i →
    ∃ (g : MvPolynomial (Fin N) ℂ) (m : ℕ) (f : Fin m → MvPolynomial (Fin N) ℂ),
      MvPolynomial.eval x g ≠ 0 ∧
      {y : Fin N → ℂ | y ∈ affineChartSlice X i ∧ MvPolynomial.eval y g ≠ 0} =
        {y : Fin N → ℂ | MvPolynomial.eval y g ≠ 0 ∧
          ∀ r : Fin m, MvPolynomial.eval y (f r) = 0} ∧
      LinearIndependent ℂ (fun (r : Fin m) (c : Fin N) =>
        MvPolynomial.eval x (MvPolynomial.pderiv c (f r)))

/-- `X ⊆ ℙ^N(ℂ)` is a quasi-projective complex variety that is neither compact nor nonsingular. -/
def IsSingularNoncompactVariety {N : ℕ} (X : Set (ProjSpace N)) : Prop :=
  IsQuasiProjVariety X ∧ ¬ IsAnalyticCompact X ∧ ¬ IsNonsingular X

/-- Algebraic isomorphism of a quasi-projective subvariety `C ⊆ ℙ^N(ℂ)` with complex affine space
`ℂ^d`: a bijection regular (locally polynomial / ratio of equal-degree homogeneous polynomials) in
both directions. -/
def IsIsoToAffineSpace {N : ℕ} (C : Set (ProjSpace N)) (d : ℕ) : Prop :=
  IsQuasiProjVariety C ∧
  ∃ e : (Fin d → ℂ) ≃ C,
    (∀ a : Fin d → ℂ, ∃ (g : MvPolynomial (Fin d) ℂ)
        (P : Fin (N + 1) → MvPolynomial (Fin d) ℂ),
      MvPolynomial.eval a g ≠ 0 ∧
      ∀ x : Fin d → ℂ, MvPolynomial.eval x g ≠ 0 →
        ∃ h : (fun k => MvPolynomial.eval x (P k)) ≠ 0,
          (e x).1 = Projectivization.mk ℂ (fun k => MvPolynomial.eval x (P k)) h) ∧
    (∀ (p : C) (j : Fin d), ∃ (m : ℕ) (A B : MvPolynomial (Fin (N + 1)) ℂ),
      A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
      (∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p.1 →
        MvPolynomial.eval v B ≠ 0) ∧
      (∀ (q : C) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = q.1 →
        MvPolynomial.eval v B ≠ 0 →
          e.symm q j = MvPolynomial.eval v A / MvPolynomial.eval v B))

/-- An affine paving `∅ = X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_n = X` of `X` by Zariski-closed subvarieties whose
successive differences `X_{i+1} \ X_i` are finite disjoint unions of affine spaces `ℂ^{d_{ij}}`. -/
structure AffinePaving {N : ℕ} (X : Set (ProjSpace N)) where
  steps : ℕ
  filt : Fin (steps + 1) → Set (ProjSpace N)
  filt_zero : filt 0 = ∅
  filt_last : filt (Fin.last steps) = X
  filt_mono : ∀ ⦃i j : Fin (steps + 1)⦄, i ≤ j → filt i ⊆ filt j
  filt_closed : ∀ i : Fin (steps + 1), IsZariskiClosedIn X (filt i)
  numCells : Fin steps → ℕ
  cellDim : (i : Fin steps) → Fin (numCells i) → ℕ
  cell : (i : Fin steps) → Fin (numCells i) → Set (ProjSpace N)
  stratum_eq : ∀ i : Fin steps,
    filt i.succ \ filt i.castSucc = ⋃ j : Fin (numCells i), cell i j
  cell_pairwise_disjoint : ∀ i : Fin steps,
    Pairwise (fun j₁ j₂ : Fin (numCells i) => Disjoint (cell i j₁) (cell i j₂))
  cell_closed_in_stratum : ∀ (i : Fin steps) (j : Fin (numCells i)),
    IsZariskiClosedIn (filt i.succ \ filt i.castSucc) (cell i j)
  cell_affine : ∀ (i : Fin steps) (j : Fin (numCells i)),
    IsIsoToAffineSpace (cell i j) (cellDim i j)

/-- Total number of affine cells in an affine paving. -/
def AffinePaving.totalCells {N : ℕ} {X : Set (ProjSpace N)} (P : AffinePaving X) : ℕ :=
  ∑ i : Fin P.steps, P.numCells i

/-- An affine paving of `X` compatible with its decomposition into Zariski irreducible components
(each irreducible component is a union of cells of the paving). -/
structure CompatibleAffinePaving {N : ℕ} (X : Set (ProjSpace N)) extends AffinePaving X where
  numComps : ℕ
  comp : Fin numComps → Set X
  comp_injective : Function.Injective comp
  comp_range : Set.range comp = @irreducibleComponents X (zariskiTopology X)
  comp_compatible : ∀ (c : Fin numComps) (i : Fin steps) (j : Fin (numCells i)),
    (Subtype.val '' comp c ∩ cell i j).Nonempty → cell i j ⊆ Subtype.val '' comp c

/-- Zariski Krull dimension of the `c`-th irreducible component in a compatible affine paving. -/
noncomputable def CompatibleAffinePaving.compDim {N : ℕ} {X : Set (ProjSpace N)}
    (P : CompatibleAffinePaving X) (c : Fin P.numComps) : WithBot ℕ∞ :=
  @topologicalKrullDim (P.comp c)
    (@instTopologicalSpaceSubtype X (P.comp c) (zariskiTopology X))

/-- Two component-compatible affine pavings have identical combinatorial data: filtration length,
cell counts, cell dimensions `d_{ij}`, component count and dimensions, and cell-to-component
membership (up to relabeling cells within each step and relabeling irreducible components). -/
def SamePavingData {N₁ N₂ : ℕ} {X : Set (ProjSpace N₁)} {Y : Set (ProjSpace N₂)}
    (P : CompatibleAffinePaving X) (Q : CompatibleAffinePaving Y) : Prop :=
  ∃ (hSteps : P.steps = Q.steps)
    (eCell : ∀ i : Fin P.steps, Fin (P.numCells i) ≃ Fin (Q.numCells (i.cast hSteps)))
    (eComp : Fin P.numComps ≃ Fin Q.numComps),
    (∀ c : Fin P.numComps, P.compDim c = Q.compDim (eComp c)) ∧
    (∀ (i : Fin P.steps) (j : Fin (P.numCells i)),
      P.cellDim i j = Q.cellDim (i.cast hSteps) (eCell i j)) ∧
    (∀ (i : Fin P.steps) (j : Fin (P.numCells i)) (c : Fin P.numComps),
      (P.cell i j ⊆ Subtype.val '' P.comp c) ↔
        (Q.cell (i.cast hSteps) (eCell i j) ⊆ Subtype.val '' Q.comp (eComp c)))

/-- The `k`-th singular chain `ℚ`-vector space of a topological space `T`. -/
noncomputable def SingularChains (T : Type) [TopologicalSpace T] (k : ℕ) : ModuleCat ℚ :=
  (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of T)).X k

/-- The singular cochain coboundary `d^k : C^k(T; ℚ) →ₗ[ℚ] C^{k+1}(T; ℚ)`. -/
noncomputable def singularCoboundary (T : Type) [TopologicalSpace T] (k : ℕ) :
    Module.Dual ℚ (SingularChains T k) →ₗ[ℚ] Module.Dual ℚ (SingularChains T (k + 1)) :=
  Module.Dual.transpose
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of T)).d (k + 1) k).hom

/-- The submodule of singular `k`-coboundaries inside the singular `k`-cocycles. -/
noncomputable def singularCoboundaries (T : Type) [TopologicalSpace T] :
    (k : ℕ) → Submodule ℚ (LinearMap.ker (singularCoboundary T k))
  | 0 => ⊥
  | m + 1 => (LinearMap.range (singularCoboundary T m)).comap
      (LinearMap.ker (singularCoboundary T (m + 1))).subtype

/-- Rank of the `k`-th singular cohomology group `H^k(T; ℚ)` of a topological space `T`. -/
noncomputable def singularCohomologyRank (T : Type) [TopologicalSpace T] (k : ℕ) : Cardinal :=
  Module.rank ℚ (LinearMap.ker (singularCoboundary T k) ⧸ singularCoboundaries T k)

/-- Question 1: the ranks of all singular cohomology groups of a singular, non-compact complex
variety with a component-compatible affine paving are determined by its cell dimensions and
component-membership/dimension data. -/
def CohomologyRanksDetermined : Prop :=
  ∀ (N₁ N₂ : ℕ) (X : Set (ProjSpace N₁)) (Y : Set (ProjSpace N₂)),
    IsSingularNoncompactVariety X → IsSingularNoncompactVariety Y →
    ∀ (P : CompatibleAffinePaving X) (Q : CompatibleAffinePaving Y),
      SamePavingData P Q →
      ∀ k : ℕ, @singularCohomologyRank X (analyticSubspaceTopology X) k =
        @singularCohomologyRank Y (analyticSubspaceTopology Y) k

/-- Question 2: for every singular, non-compact complex variety with a component-compatible affine
paving, the total rank of singular cohomology equals the number of affine cells. -/
def TotalCohomologyRankEqCells : Prop :=
  ∀ (N : ℕ) (X : Set (ProjSpace N)),
    IsSingularNoncompactVariety X →
    ∀ P : CompatibleAffinePaving X,
      Cardinal.sum (fun k : ℕ => @singularCohomologyRank X (analyticSubspaceTopology X) k) =
        (P.totalCells : Cardinal)

/-- For singular, non-compact complex varieties equipped with component-compatible affine pavings,
either the singular cohomology ranks are determined by the cell dimensions and component data, or
at least the total rank of singular cohomology always equals the number of cells. -/
theorem main : CohomologyRanksDetermined ∨ TotalCohomologyRankEqCells := by
  sorry

end OMA.S_mo_312420
