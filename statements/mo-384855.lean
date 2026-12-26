import Mathlib

/-!
# singular homology of manifold with corners

Source: https://mathoverflow.net/questions/384855

For a smooth manifold with corners `X` (modeled on `EuclideanQuadrant d`), a continuous singular
simplex `σ : Δ^k → X` is *transversally smooth* if in every corner chart of `Δ^k` and `X` it is
`C^∞` and, for every boundary defining coordinate `y_j` of `X` vanishing at `σ(p)`, the local zero
set of `y_j ∘ σ` is a corner face `{u | ∀ i ∈ S, u i = 0}` of `Δ^k` (possibly `S = ∅`, meaning
`y_j ∘ σ` vanishes identically near `p`) and every inward normal direction `e_i` (`i ∈ S`) maps to a
strictly inward normal direction `∂(y_j ∘ σ)/∂u_i > 0`.

The transversally smooth singular chains form a subcomplex of the full singular chain complex,
inducing a canonical homomorphism `H_k^{trans}(X) → H_k(X)` in every degree `k`. We state that
this homomorphism is an isomorphism (bijective) for every smooth manifold with corners `X` and
every `k : ℕ`.
-/

namespace OMA.S_mo_384855

/-- The standard topological `k`-simplex `Δ^k ⊆ ℝ^{k+1}`. -/
abbrev StdSimplex (k : ℕ) : Type :=
  stdSimplex ℝ (Fin (k + 1))

/-- Local corner chart coordinate map from `Δ^k` to `ℝ^k` dropping barycentric coordinate `r`. -/
noncomputable def simplexToQuadrant (k : ℕ) (r : Fin (k + 1)) (x : Fin (k + 1) → ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k => x (r.succAbove i))

/-- Inverse local corner chart map from `ℝ^k` into the affine hyperplane `{∑ λ = 1} ⊆ ℝ^{k+1}`. -/
noncomputable def quadrantToSimplex (k : ℕ) (r : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) :
    Fin (k + 1) → ℝ :=
  r.insertNth (1 - ∑ i : Fin k, u i) (fun i : Fin k => u i)

/-- Local coordinate representation of a continuous simplex `σ : Δ^k → X` in corner charts `r` on
`Δ^k` and `e` on `X`. -/
noncomputable def chartCoordRep (d : ℕ) (X : Type*) [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanQuadrant d))
    (k : ℕ) (σ : C(StdSimplex k, X)) (r : Fin (k + 1))
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) :=
  open Classical in
  if h : quadrantToSimplex k r u ∈ stdSimplex ℝ (Fin (k + 1)) then
    (e (σ ⟨quadrantToSimplex k r u, h⟩)).1
  else
    0

/-- A singular simplex `σ : Δ^k → X` into a smooth manifold with corners `X` is transversally
smooth if in every corner chart `r` of `Δ^k` around `p` and every atlas chart `e` of `X` around
`σ p`, the local coordinate representation `g` is `C^∞` on the quadrant and for every boundary
defining coordinate `j` vanishing at `σ p`, its zero set near `p` is a corner face
`{u | ∀ i ∈ S, u i = 0}` with strictly positive inward normal derivatives `∂g_j/∂u_i > 0` for all
`i ∈ S`. -/
def IsTransversallySmooth (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] {k : ℕ} (σ : C(StdSimplex k, X)) : Prop :=
  ∀ (p : StdSimplex k) (r : Fin (k + 1)), 0 < p.1 r →
    ∀ e ∈ atlas (EuclideanQuadrant d) X, σ p ∈ e.source →
      let u₀ := simplexToQuadrant k r p.1
      let g := chartCoordRep d X e k σ r
      let Qk := Set.range (modelWithCornersEuclideanQuadrant k)
      ContDiffWithinAt ℝ (⊤ : ℕ∞) g Qk u₀ ∧
      ∀ j : Fin d, (e (σ p)).1 j = 0 →
        ∃ S : Set (Fin k), (∀ i ∈ S, u₀ i = 0) ∧
          (∃ U ∈ nhdsWithin u₀ Qk, ∀ u ∈ U, g u j = 0 ↔ ∀ i ∈ S, u i = 0) ∧
          (∀ i ∈ S, 0 < fderivWithin ℝ g Qk u₀ (EuclideanSpace.single i 1) j)

/-- The `i`-th face inclusion `Δ^k → Δ^{k+1}`. -/
noncomputable def faceMap (k : ℕ) (i : Fin (k + 2)) :
    C(StdSimplex k, StdSimplex (k + 1)) :=
  ⟨stdSimplex.map (Fin.succAbove i), stdSimplex.continuous_map (Fin.succAbove i)⟩

/-- The `k`-th singular chain group `C_k(X; ℤ)` of a topological space `X`. -/
abbrev SingularChain (k : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  C(StdSimplex k, X) →₀ ℤ

/-- The singular boundary homomorphism `∂_{k+1} : C_{k+1}(X; ℤ) → C_k(X; ℤ)`. -/
noncomputable def singularBoundary (k : ℕ) (X : Type*) [TopologicalSpace X] :
    SingularChain (k + 1) X →+ SingularChain k X :=
  (Finsupp.lsum ℤ fun σ : C(StdSimplex (k + 1), X) =>
    LinearMap.toSpanSingleton ℤ (SingularChain k X)
      (∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (σ.comp (faceMap k i)) (1 : ℤ))).toAddMonoidHom

/-- The subgroup of singular `k`-cycles `Z_k(X; ℤ) ≤ C_k(X; ℤ)`. -/
noncomputable def singularCycles (k : ℕ) (X : Type*) [TopologicalSpace X] :
    AddSubgroup (SingularChain k X) :=
  match k with
  | 0 => ⊤
  | k' + 1 => (singularBoundary k' X).ker

/-- The subgroup of singular `k`-boundaries `B_k(X; ℤ) ≤ C_k(X; ℤ)`. -/
noncomputable def singularBoundaries (k : ℕ) (X : Type*) [TopologicalSpace X] :
    AddSubgroup (SingularChain k X) :=
  (singularBoundary k X).range

/-- The `k`-th singular homology group `H_k(X; ℤ) = Z_k(X) / B_k(X)`. -/
abbrev SingularHomology (k : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  (singularCycles k X) ⧸ ((singularBoundaries k X).addSubgroupOf (singularCycles k X))

/-- The subgroup of transversally smooth singular `k`-chains `C_k^{trans}(X; ℤ) ≤ C_k(X; ℤ)`. -/
noncomputable def transSubcomplex (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) : AddSubgroup (SingularChain k X) :=
  AddSubgroup.closure
    {c : SingularChain k X |
      ∃ σ : C(StdSimplex k, X), IsTransversallySmooth d X σ ∧ c = Finsupp.single σ (1 : ℤ)}

/-- The subgroup of transversally smooth `k`-cycles `Z_k^{trans}(X; ℤ) ≤ C_k(X; ℤ)`. -/
noncomputable def transCycles (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) : AddSubgroup (SingularChain k X) :=
  transSubcomplex d X k ⊓ singularCycles k X

/-- The subgroup of transversally smooth `k`-boundaries `B_k^{trans}(X; ℤ) ≤ C_k(X; ℤ)`. -/
noncomputable def transBoundaries (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) : AddSubgroup (SingularChain k X) :=
  (transSubcomplex d X (k + 1)).map (singularBoundary k X)

/-- The `k`-th transversally smooth singular homology group `H_k^{trans}(X; ℤ)`. -/
abbrev TransHomology (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) : Type _ :=
  (transCycles d X k) ⧸ ((transBoundaries d X k).addSubgroupOf (transCycles d X k))

/-- The canonical homomorphism `H_k^{trans}(X; ℤ) → H_k(X; ℤ)` induced by the inclusion of the
transversally smooth subcomplex into the full singular chain complex. -/
noncomputable def transHomologyMap (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) :
    TransHomology d X k →+ SingularHomology k X :=
  QuotientAddGroup.map
    ((transBoundaries d X k).addSubgroupOf (transCycles d X k))
    ((singularBoundaries k X).addSubgroupOf (singularCycles k X))
    (AddSubgroup.inclusion inf_le_right)
    (fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩)

theorem main :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X]
      [ChartedSpace (EuclideanQuadrant d) X]
      [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
      (k : ℕ),
      Function.Bijective (transHomologyMap d X k) := by
  sorry

end OMA.S_mo_384855
