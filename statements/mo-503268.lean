import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Natural chain maps and zigzags realizing Borel-Moore Poincare duality

Source: https://mathoverflow.net/questions/503268

For an oriented `n`-manifold `M`, let `C_•^{lf}(M; ℤ)` be the chain complex of locally finite
singular chains (computing Borel-Moore homology `H_•^{BM}(M; ℤ)`) and `C^•(M; ℤ)` be the cochain
complex of singular cochains (computing singular cohomology `H^•(M; ℤ)`). Poincare duality gives
natural isomorphisms `H^{n-k}(M; ℤ) ≅ H_k^{BM}(M; ℤ)` via cap product with the fundamental class.

MathOverflow 503268 asks two questions:
1. Is there a natural way to construct a chain map `C_•^{lf}(M) → C^{n-•}(M)` realizing this
   isomorphism?
2. If not, is there a simple zigzag of natural quasi-isomorphisms relating them?

The answer is:
1. No (`¬ ExistsNaturalDirectMap 2`): already in dimension `n = 2`, there is no family of chain
   maps `C_•^{lf}(M; ℤ) → C^{2-•}(M; ℤ)` over smooth oriented 2-manifolds, natural with respect to
   orientation-preserving smooth diffeomorphisms (even allowing any degreewise sign convention),
   that induces isomorphisms on homology.
2. Yes (`∀ n : ℕ, ExistsNaturalZigzag n`): for every dimension `n`, there is a 2-step strictly
   natural zigzag of quasi-isomorphisms `C^{n-•}(M; ℤ) ← D_•(M) → C_•^{lf}(M; ℤ)` over connected
   oriented `n`-manifolds (equipped with their Borel-Moore orientation and Poincare duality),
   functorial under all orientation-preserving homeomorphisms and realizing the cap-product
   Poincare duality isomorphism on homology.
-/

namespace OMA.S_mo_503268

open scoped BigOperators

/-- The standard topological `k`-simplex in `ℝ^{k+1}`. -/
def StdSimplex (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1}

/-- Pushforward of barycentric coordinates along a map of vertices `Fin (a+1) → Fin (b+1)`. -/
def pushSimplexFun {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (t : Fin (a + 1) → ℝ) (q : Fin (b + 1)) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => f p = q), t p

/-- Continuous map `StdSimplex a → StdSimplex b` induced by a vertex map `f`. -/
def pushSimplex {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    C(StdSimplex a, StdSimplex b) :=
  ⟨fun t =>
    ⟨pushSimplexFun f t.1,
      ⟨fun _ => Finset.sum_nonneg (fun p _ => t.2.1 p),
       (Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_univ (f p)) t.1).trans t.2.2⟩⟩,
   Continuous.subtype_mk
     (continuous_pi fun _ =>
       continuous_finsetSum _ fun p _ => (continuous_apply p).comp continuous_subtype_val) _⟩

/-- The `j`-th face inclusion `Δ^k → Δ^{k+1}`. -/
def faceMap (k : ℕ) (j : Fin (k + 2)) : C(StdSimplex k, StdSimplex (k + 1)) :=
  pushSimplex j.succAbove

/-- The front `q`-face inclusion `Δ^q → Δ^{q+p}` (vertices `0, ..., q`). -/
def frontFace (q p : ℕ) : C(StdSimplex q, StdSimplex (q + p)) :=
  pushSimplex (fun i => Fin.cast (Nat.add_right_comm q 1 p) (Fin.castAdd p i))

/-- The back `p`-face inclusion `Δ^p → Δ^{q+p}` (vertices `q, ..., q+p`). -/
def backFace (q p : ℕ) : C(StdSimplex p, StdSimplex (q + p)) :=
  pushSimplex (Fin.natAdd q)

/-- A singular `k`-simplex in a topological space `M`. -/
abbrev SingSimplex (M : Type*) [TopologicalSpace M] (k : ℕ) : Type _ :=
  C(StdSimplex k, M)

/-- A formal `ℤ`-linear combination of singular `k`-simplices is locally finite if every point of
`M` has an open neighborhood meeting the images of only finitely many simplices in its support. -/
def IsLocallyFiniteChain {M : Type*} [TopologicalSpace M] {k : ℕ}
    (c : SingSimplex M k → ℤ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    Set.Finite {σ : SingSimplex M k | c σ ≠ 0 ∧ (Set.range σ ∩ U).Nonempty}

/-- The `ℤ`-submodule of locally finite singular `k`-chains on `M`. -/
def LFChainSubmodule (M : Type*) [TopologicalSpace M] (k : ℕ) :
    Submodule ℤ (SingSimplex M k → ℤ) where
  carrier := {c | IsLocallyFiniteChain c}
  zero_mem' := fun _ =>
    ⟨Set.univ, isOpen_univ, trivial, Set.finite_empty.subset fun _ h => h.1 rfl⟩
  add_mem' := fun {a b} ha hb x =>
    let ⟨U, hU, hxU, hfinU⟩ := ha x
    let ⟨V, hV, hxV, hfinV⟩ := hb x
    ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
      (hfinU.union hfinV).subset fun σ h =>
        Classical.byCases
          (fun h0 : a σ = 0 =>
            Or.inr ⟨fun hb0 => h.1 ((congrArg (· + b σ) h0).trans ((zero_add _).trans hb0)),
                    ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.2⟩⟩)
          (fun h0 =>
            Or.inl ⟨h0, ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1⟩⟩)⟩
  smul_mem' := fun r _ ha x =>
    let ⟨U, hU, hxU, hfinU⟩ := ha x
    ⟨U, hU, hxU, hfinU.subset fun _ h =>
      ⟨fun h0 => h.1 (mul_eq_zero_of_right r h0), h.2⟩⟩

/-- `ℤ`-graded locally finite singular chain groups `C_k^{lf}(M; ℤ)` (zero for `k < 0`). -/
def LFChain (M : Type*) [TopologicalSpace M] : ℤ → Type _
  | Int.ofNat k => LFChainSubmodule M k
  | Int.negSucc _ => PUnit

instance instAddCommGroupLFChain (M : Type*) [TopologicalSpace M] :
    (k : ℤ) → AddCommGroup (LFChain M k)
  | Int.ofNat k => inferInstanceAs (AddCommGroup (LFChainSubmodule M k))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

/-- `ℤ`-graded singular cochain groups `C^p(M; ℤ)` (zero for `p < 0`). -/
def Cochain (M : Type*) [TopologicalSpace M] : ℤ → Type _
  | Int.ofNat p => SingSimplex M p → ℤ
  | Int.negSucc _ => PUnit

instance instAddCommGroupCochain (M : Type*) [TopologicalSpace M] :
    (p : ℤ) → AddCommGroup (Cochain M p)
  | Int.ofNat p => inferInstanceAs (AddCommGroup (SingSimplex M p → ℤ))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

/-- Singular coboundary in degree `k : ℕ`. -/
def cochainDiffNat {M : Type*} [TopologicalSpace M] (k : ℕ)
    (α : SingSimplex M k → ℤ) (σ : SingSimplex M (k + 1)) : ℤ :=
  ∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) * α (σ.comp (faceMap k j))

/-- Singular coboundary `d^p : C^p(M; ℤ) → C^{p+1}(M; ℤ)`. -/
def cochainDiff (M : Type*) [TopologicalSpace M] : (p : ℤ) → Cochain M p → Cochain M (p + 1)
  | Int.ofNat k => cochainDiffNat k
  | Int.negSucc 0 => fun _ => 0
  | Int.negSucc (_ + 1) => fun _ => PUnit.unit

/-- Underlying coefficient function of the locally finite boundary in degree `k + 1 → k`. -/
noncomputable def lfBoundaryFun {M : Type*} [TopologicalSpace M] (k : ℕ)
    (c : SingSimplex M (k + 1) → ℤ) (τ : SingSimplex M k) : ℤ :=
  ∑ j : Fin (k + 2),
    (-1 : ℤ) ^ (j : ℕ) *
      ∑ᶠ σ : SingSimplex M (k + 1),
        @ite ℤ (σ.comp (faceMap k j) = τ) (Classical.propDecidable _) (c σ) 0

/-- Boundary operator on locally finite chains in degree `k + 1 → k`. -/
noncomputable def lfBoundaryNat {M : Type*} [TopologicalSpace M] (k : ℕ)
    (c : LFChainSubmodule M (k + 1)) : LFChainSubmodule M k :=
  ⟨lfBoundaryFun k c.1, fun x =>
    let ⟨U, hU, hxU, hfin⟩ := c.2 x
    ⟨U, hU, hxU,
      (Set.finite_iUnion fun j : Fin (k + 2) =>
        hfin.image (fun σ : SingSimplex M (k + 1) => σ.comp (faceMap k j))).subset
        fun τ hτ =>
          Classical.by_contradiction fun hnot =>
            hτ.1 (Finset.sum_eq_zero fun j _ =>
              mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun σ =>
                Classical.byCases
                  (fun hcomp : σ.comp (faceMap k j) = τ =>
                    (if_pos hcomp).trans
                      (Classical.by_contradiction fun hc0 =>
                        hnot (Set.mem_iUnion.mpr ⟨j, σ,
                          ⟨hc0, ⟨hτ.2.choose,
                            let ⟨t, ht⟩ := hτ.2.choose_spec.1
                            ⟨faceMap k j t,
                              (congrArg (fun g : SingSimplex M k => g t) hcomp).trans ht⟩,
                            hτ.2.choose_spec.2⟩⟩,
                          hcomp⟩)))
                  (fun hcomp => if_neg hcomp)))⟩⟩

/-- Boundary operator `∂_{k+1} : C_{k+1}^{lf}(M; ℤ) → C_k^{lf}(M; ℤ)`. -/
noncomputable def lfBoundary (M : Type*) [TopologicalSpace M] :
    (k : ℤ) → LFChain M (k + 1) → LFChain M k
  | Int.ofNat k => lfBoundaryNat k
  | Int.negSucc _ => fun _ => PUnit.unit

/-- Continuous map underlying a homeomorphism. -/
def homeoToCont {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) : C(M, N) :=
  ⟨f, f.continuous⟩

/-- Pushforward of a locally finite `k`-chain along a homeomorphism `f : M ≃ₜ N`. -/
def lfPushforwardNat {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) (c : LFChainSubmodule M k) : LFChainSubmodule N k :=
  ⟨fun τ => c.1 ((homeoToCont f.symm).comp τ), fun y =>
    let ⟨U, hU, hyU, hfin⟩ := c.2 (f.symm y)
    ⟨f.symm ⁻¹' U, hU.preimage f.symm.continuous, hyU,
      (hfin.image (fun σ : SingSimplex M k => (homeoToCont f).comp σ)).subset fun τ hτ =>
        ⟨(homeoToCont f.symm).comp τ,
          ⟨hτ.1,
            let ⟨z, ⟨t, ht⟩, hz⟩ := hτ.2
            ⟨f.symm z, ⟨t, congrArg f.symm ht⟩, hz⟩⟩,
          ContinuousMap.ext fun t => f.apply_symm_apply (τ t)⟩⟩⟩

/-- `ℤ`-graded pushforward of locally finite chains along a homeomorphism `f : M ≃ₜ N`. -/
def lfPushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) : (k : ℤ) → LFChain M k → LFChain N k
  | Int.ofNat k => lfPushforwardNat f k
  | Int.negSucc _ => fun _ => PUnit.unit

/-- Pullback of singular cochains along a homeomorphism `f : M ≃ₜ N`. -/
def cochainPullback {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) : (p : ℤ) → Cochain N p → Cochain M p
  | Int.ofNat _ => fun α σ => α ((homeoToCont f).comp σ)
  | Int.negSucc _ => fun _ => PUnit.unit

/-- Covariant pushforward of singular cochains along a homeomorphism `f : M ≃ₜ N`,
defined as pullback along `f.symm`. -/
def cochainPushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (p : ℤ) (α : Cochain M p) : Cochain N p :=
  cochainPullback f.symm p α

/-- Underlying coefficient function of the Alexander-Whitney cap product
`C^p(M; ℤ) × C_{q+p}^{lf}(M; ℤ) → C_q^{lf}(M; ℤ)`. -/
noncomputable def capProductFun {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (c : SingSimplex M (q + p) → ℤ)
    (τ : SingSimplex M q) : ℤ :=
  ∑ᶠ σ : SingSimplex M (q + p),
    @ite ℤ (σ.comp (frontFace q p) = τ) (Classical.propDecidable _)
      (α (σ.comp (backFace q p)) * c σ) 0

/-- Alexander-Whitney cap product `C^p(M; ℤ) × C_{q+p}^{lf}(M; ℤ) → C_q^{lf}(M; ℤ)`. -/
noncomputable def capProductNat {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + p)) : LFChainSubmodule M q :=
  ⟨capProductFun q p α c.1, fun x =>
    let ⟨U, hU, hxU, hfin⟩ := c.2 x
    ⟨U, hU, hxU,
      (hfin.image (fun σ : SingSimplex M (q + p) => σ.comp (frontFace q p))).subset fun τ hτ =>
        Classical.by_contradiction fun hnot =>
          hτ.1 (finsum_eq_zero_of_forall_eq_zero fun σ =>
            Classical.byCases
              (fun hcomp : σ.comp (frontFace q p) = τ =>
                (if_pos hcomp).trans
                  (mul_eq_zero_of_right _ (Classical.by_contradiction fun hc0 =>
                    hnot ⟨σ, ⟨hc0, ⟨hτ.2.choose,
                      let ⟨t, ht⟩ := hτ.2.choose_spec.1
                      ⟨frontFace q p t,
                        (congrArg (fun g : SingSimplex M q => g t) hcomp).trans ht⟩,
                      hτ.2.choose_spec.2⟩⟩, hcomp⟩)))
              (fun hcomp => if_neg hcomp))⟩⟩

/-- Graded cap product `C^{n-k}(M; ℤ) × C_n^{lf}(M; ℤ) → C_k^{lf}(M; ℤ)`. -/
noncomputable def capProduct {M : Type*} [TopologicalSpace M] (n : ℕ) :
    (k : ℤ) → Cochain M ((n : ℤ) - k) → LFChain M (Int.ofNat n) → LFChain M k
  | Int.ofNat q =>
      if h : q ≤ n then
        fun α c =>
          let α' : SingSimplex M (n - q) → ℤ :=
            Eq.mp (congrArg (Cochain M) (Int.ofNat_sub h).symm) α
          let c' : LFChainSubmodule M (q + (n - q)) :=
            Eq.mp (congrArg (fun m => ↥(LFChainSubmodule M m)) (Nat.add_sub_of_le h).symm) c
          capProductNat q (n - q) α' c'
      else fun _ _ => 0
  | Int.negSucc _ => fun _ _ => PUnit.unit

/-- Locally finite `k`-cycles. -/
def IsLFCycle (M : Type*) [TopologicalSpace M] (k : ℤ) (c : LFChain M k) : Prop :=
  lfBoundary M (k - 1) (Eq.mp (congrArg (LFChain M) (sub_add_cancel k 1).symm) c) = 0

/-- Locally finite `k`-boundaries. -/
def IsLFBoundary (M : Type*) [TopologicalSpace M] (k : ℤ) (c : LFChain M k) : Prop :=
  ∃ b : LFChain M (k + 1), lfBoundary M k b = c

/-- Singular `p`-cocycles. -/
def IsCochainCocycle (M : Type*) [TopologicalSpace M] (p : ℤ) (α : Cochain M p) : Prop :=
  cochainDiff M p α = 0

/-- Singular `p`-coboundaries. -/
def IsCochainCoboundary (M : Type*) [TopologicalSpace M] (p : ℤ) (α : Cochain M p) : Prop :=
  ∃ β : Cochain M (p - 1),
    cochainDiff M (p - 1) β = Eq.mp (congrArg (Cochain M) (sub_add_cancel p 1).symm) α

/-- Transport a cochain across `((n : ℤ) - (k + 1)) + 1 = (n : ℤ) - k`. -/
def cochainShiftCast {M : Type*} [TopologicalSpace M] (n : ℕ) (k : ℤ)
    (α : Cochain M ((n : ℤ) - (k + 1) + 1)) : Cochain M ((n : ℤ) - k) :=
  Eq.mp
    (congrArg (Cochain M)
      ((congrArg (· + (1 : ℤ)) (sub_add_eq_sub_sub (n : ℤ) k 1)).trans
        (sub_add_cancel ((n : ℤ) - k) 1)))
    α

/-- An oriented smooth `n`-manifold: a Hausdorff second-countable topological space equipped with
an oriented smooth atlas (smooth transition functions with positive Jacobian determinant). -/
structure OrientedSmoothManifold (n : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  charts : Set (OpenPartialHomeomorph carrier (Fin n → ℝ))
  cover : ∀ x : carrier, ∃ e ∈ charts, x ∈ e.source
  oriented_atlas : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts,
    ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) ∧
    ∀ y ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target,
      0 < (fderiv ℝ (e₂ ∘ e₁.symm) y).toLinearMap.det

instance instTopOSM {n : ℕ} (M : OrientedSmoothManifold n) :
    TopologicalSpace M.carrier := M.top
instance instT2OSM {n : ℕ} (M : OrientedSmoothManifold n) :
    T2Space M.carrier := M.t2
instance instSCOSM {n : ℕ} (M : OrientedSmoothManifold n) :
    SecondCountableTopology M.carrier := M.secondCountable

/-- An orientation-preserving smooth diffeomorphism between oriented smooth `n`-manifolds. -/
def IsOrientationPreservingDiffeo {n : ℕ} (M N : OrientedSmoothManifold n)
    (f : M.carrier ≃ₜ N.carrier) : Prop :=
  ∀ e₁ ∈ M.charts, ∀ e₂ ∈ N.charts,
    ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ f ∘ e₁.symm)
      (e₁.symm ⁻¹' (f ⁻¹' e₂.source) ∩ e₁.target) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (e₁ ∘ f.symm ∘ e₂.symm)
      (e₂.symm ⁻¹' (f.symm ⁻¹' e₁.source) ∩ e₂.target) ∧
    ∀ y ∈ e₁.symm ⁻¹' (f ⁻¹' e₂.source) ∩ e₁.target,
      0 < (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) y).toLinearMap.det

/-- Question 1 of MO 503268 in dimension `n`: does there exist a natural chain map
`C_•^{lf}(M; ℤ) → C^{n-•}(M; ℤ)` over oriented smooth `n`-manifolds (allowing any degreewise sign
convention) realizing the Poincare duality isomorphism on homology? -/
def ExistsNaturalDirectMap (n : ℕ) : Prop :=
  ∃ (Φ : (M : OrientedSmoothManifold n) → (k : ℤ) →
      LFChain M.carrier k → Cochain M.carrier ((n : ℤ) - k))
    (s : ℤ → ℤ),
    (∀ k, s k = 1 ∨ s k = -1) ∧
    (∀ M k c₁ c₂, Φ M k (c₁ + c₂) = Φ M k c₁ + Φ M k c₂) ∧
    (∀ M k c,
      cochainShiftCast n k (cochainDiff M.carrier ((n : ℤ) - (k + 1)) (Φ M (k + 1) c)) =
      s k • Φ M k (lfBoundary M.carrier k c)) ∧
    (∀ M N (f : M.carrier ≃ₜ N.carrier), IsOrientationPreservingDiffeo M N f →
      ∀ k c, cochainPullback f ((n : ℤ) - k) (Φ N k (lfPushforward f k c)) = Φ M k c) ∧
    (∀ M k,
      (∀ α : Cochain M.carrier ((n : ℤ) - k), IsCochainCocycle M.carrier ((n : ℤ) - k) α →
        ∃ c : LFChain M.carrier k, IsLFCycle M.carrier k c ∧
          IsCochainCoboundary M.carrier ((n : ℤ) - k) (Φ M k c - α)) ∧
      (∀ c : LFChain M.carrier k, IsLFCycle M.carrier k c →
        IsCochainCoboundary M.carrier ((n : ℤ) - k) (Φ M k c) →
        IsLFBoundary M.carrier k c))

/-- A `ℤ`-graded chain complex of abelian groups with boundary `d k : X (k + 1) →+ X k`. -/
structure ZChainComplex where
  X : ℤ → Type
  [instAdd : ∀ k, AddCommGroup (X k)]
  d : ∀ k, X (k + 1) →+ X k
  d_sq : ∀ k x, d k (d (k + 1) x) = 0

instance instAddZCC (C : ZChainComplex) (k : ℤ) : AddCommGroup (C.X k) := C.instAdd k

/-- `k`-cycles of a `ZChainComplex`. -/
def IsZCycle (C : ZChainComplex) (k : ℤ) (x : C.X k) : Prop :=
  C.d (k - 1) (Eq.mp (congrArg C.X (sub_add_cancel k 1).symm) x) = 0

/-- `k`-boundaries of a `ZChainComplex`. -/
def IsZBoundary (C : ZChainComplex) (k : ℤ) (x : C.X k) : Prop :=
  ∃ y : C.X (k + 1), C.d k y = x

/-- A connected oriented topological `n`-manifold equipped with its Borel-Moore orientation
homomorphism `orientDeg : Z_n^{lf}(M; ℤ) → ℤ` and Poincare duality (cap product with any
fundamental cycle induces `H^{n-k}(M; ℤ) ≃ H_k^{BM}(M; ℤ)`, and `H_q^{BM}(M; ℤ) = 0` for
`q > n`). -/
structure OrientedPDManifold (n : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [pathConnected : PathConnectedSpace carrier]
  locallyEuclidean : ∀ x : carrier,
    ∃ e : OpenPartialHomeomorph carrier (Fin n → ℝ), x ∈ e.source
  orientDeg : {z : LFChain carrier (Int.ofNat n) // IsLFCycle carrier (Int.ofNat n) z} → ℤ
  orientDeg_add : ∀ z₁ z₂ (h : IsLFCycle carrier (Int.ofNat n) (z₁.1 + z₂.1)),
    orientDeg ⟨z₁.1 + z₂.1, h⟩ = orientDeg z₁ + orientDeg z₂
  orientDeg_surj :
    ∃ μ : {z : LFChain carrier (Int.ofNat n) // IsLFCycle carrier (Int.ofNat n) z},
      orientDeg μ = 1
  orientDeg_zero_iff :
    ∀ z : {z : LFChain carrier (Int.ofNat n) // IsLFCycle carrier (Int.ofNat n) z},
      orientDeg z = 0 ↔ IsLFBoundary carrier (Int.ofNat n) z.1
  top_vanishing : ∀ q : ℤ, (n : ℤ) < q → ∀ z : LFChain carrier q,
    IsLFCycle carrier q z → IsLFBoundary carrier q z
  poincare_duality :
    ∀ μ : {z : LFChain carrier (Int.ofNat n) // IsLFCycle carrier (Int.ofNat n) z},
      orientDeg μ = 1 → ∀ k : ℤ,
        (∀ z : LFChain carrier k, IsLFCycle carrier k z →
          ∃ α : Cochain carrier ((n : ℤ) - k),
            IsCochainCocycle carrier ((n : ℤ) - k) α ∧
            IsLFBoundary carrier k (capProduct n k α μ.1 - z)) ∧
        (∀ α : Cochain carrier ((n : ℤ) - k),
          IsCochainCocycle carrier ((n : ℤ) - k) α →
          IsLFBoundary carrier k (capProduct n k α μ.1) →
          IsCochainCoboundary carrier ((n : ℤ) - k) α)

instance instTopOPDM {n : ℕ} (M : OrientedPDManifold n) :
    TopologicalSpace M.carrier := M.top
instance instT2OPDM {n : ℕ} (M : OrientedPDManifold n) :
    T2Space M.carrier := M.t2
instance instSCOPDM {n : ℕ} (M : OrientedPDManifold n) :
    SecondCountableTopology M.carrier := M.secondCountable
instance instPCOPDM {n : ℕ} (M : OrientedPDManifold n) :
    PathConnectedSpace M.carrier := M.pathConnected

/-- An orientation-preserving homeomorphism between oriented Poincare-duality `n`-manifolds. -/
def IsOrientationPreservingHomeo {n : ℕ} (M N : OrientedPDManifold n)
    (f : M.carrier ≃ₜ N.carrier) : Prop :=
  ∀ z : {z : LFChain M.carrier (Int.ofNat n) // IsLFCycle M.carrier (Int.ofNat n) z},
    ∀ hz : IsLFCycle N.carrier (Int.ofNat n) (lfPushforward f (Int.ofNat n) z.1),
      N.orientDeg ⟨lfPushforward f (Int.ofNat n) z.1, hz⟩ = M.orientDeg z

/-- Question 2 of MO 503268 in dimension `n`: there exists a strictly functorial 2-step zigzag
of natural quasi-isomorphisms `C^{n-•}(M; ℤ) ← D_•(M) → C_•^{lf}(M; ℤ)` realizing Poincare duality
for every connected oriented `n`-manifold `M`. -/
def ExistsNaturalZigzag (n : ℕ) : Prop :=
  ∃ (D : OrientedPDManifold n → ZChainComplex)
    (DMap : ∀ {M N : OrientedPDManifold n} (f : M.carrier ≃ₜ N.carrier),
      IsOrientationPreservingHomeo M N f → ∀ k : ℤ, (D M).X k →+ (D N).X k)
    (leftMap : ∀ (M : OrientedPDManifold n) (k : ℤ),
      (D M).X k →+ Cochain M.carrier ((n : ℤ) - k))
    (rightMap : ∀ (M : OrientedPDManifold n) (k : ℤ),
      (D M).X k →+ LFChain M.carrier k),
    -- Functoriality of `DMap` and chain-map compatibility
    (∀ (M : OrientedPDManifold n) h k x, DMap (Homeomorph.refl M.carrier) h k x = x) ∧
    (∀ {M N P : OrientedPDManifold n}
      (f : M.carrier ≃ₜ N.carrier) (g : N.carrier ≃ₜ P.carrier) hf hg hfg k x,
      DMap (f.trans g) hfg k x = DMap g hg k (DMap f hf k x)) ∧
    (∀ {M N : OrientedPDManifold n} (f : M.carrier ≃ₜ N.carrier) hf k x,
      (D N).d k (DMap f hf (k + 1) x) = DMap f hf k ((D M).d k x)) ∧
    -- `leftMap` is a natural chain map (with signed coboundary `(-1)^(k+1) d`) and quasi-iso
    (∀ (M : OrientedPDManifold n) k x,
      cochainShiftCast n k (cochainDiff M.carrier ((n : ℤ) - (k + 1)) (leftMap M (k + 1) x)) =
      ((-1 : ℤ) ^ (k + 1).natAbs) • leftMap M k ((D M).d k x)) ∧
    (∀ {M N : OrientedPDManifold n} (f : M.carrier ≃ₜ N.carrier) hf k x,
      leftMap N k (DMap f hf k x) = cochainPushforward f ((n : ℤ) - k) (leftMap M k x)) ∧
    (∀ (M : OrientedPDManifold n) k,
      (∀ α : Cochain M.carrier ((n : ℤ) - k), IsCochainCocycle M.carrier ((n : ℤ) - k) α →
        ∃ x : (D M).X k, IsZCycle (D M) k x ∧
          IsCochainCoboundary M.carrier ((n : ℤ) - k) (leftMap M k x - α)) ∧
      (∀ x : (D M).X k, IsZCycle (D M) k x →
        IsCochainCoboundary M.carrier ((n : ℤ) - k) (leftMap M k x) →
        IsZBoundary (D M) k x)) ∧
    -- `rightMap` is a natural chain map and quasi-isomorphism
    (∀ (M : OrientedPDManifold n) k x,
      lfBoundary M.carrier k (rightMap M (k + 1) x) = rightMap M k ((D M).d k x)) ∧
    (∀ {M N : OrientedPDManifold n} (f : M.carrier ≃ₜ N.carrier) hf k x,
      rightMap N k (DMap f hf k x) = lfPushforward f k (rightMap M k x)) ∧
    (∀ (M : OrientedPDManifold n) k,
      (∀ z : LFChain M.carrier k, IsLFCycle M.carrier k z →
        ∃ x : (D M).X k, IsZCycle (D M) k x ∧
          IsLFBoundary M.carrier k (rightMap M k x - z)) ∧
      (∀ x : (D M).X k, IsZCycle (D M) k x →
        IsLFBoundary M.carrier k (rightMap M k x) →
        IsZBoundary (D M) k x)) ∧
    -- The zigzag realizes Poincare duality `α ↦ α ∩ [M]` on homology
    (∀ (M : OrientedPDManifold n) k (α : Cochain M.carrier ((n : ℤ) - k))
      (μ : {z : LFChain M.carrier (Int.ofNat n) // IsLFCycle M.carrier (Int.ofNat n) z}),
      IsCochainCocycle M.carrier ((n : ℤ) - k) α → M.orientDeg μ = 1 →
      ∀ x : (D M).X k, IsZCycle (D M) k x →
        IsCochainCoboundary M.carrier ((n : ℤ) - k) (leftMap M k x - α) →
        IsLFBoundary M.carrier k (rightMap M k x - capProduct n k α μ.1))

theorem main : (¬ ExistsNaturalDirectMap 2) ∧ (∀ n : ℕ, ExistsNaturalZigzag n) := by
  sorry

end OMA.S_mo_503268
