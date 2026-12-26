import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kashiwara-Schapira's Euler morphism and MacPherson's local Euler obstruction

Source: https://mathoverflow.net/questions/501507

Let `X` be a smooth complex algebraic variety. For an irreducible closed subvariety `W` of `X`,
MacPherson (Ann. of Math. 100 (1974), Section 3) defines the local Euler obstruction `Eu_p(W)` at
`p` in `W` (extended by `0` outside `W`), yielding a group homomorphism `T_X : Z_*(X) -> CF(X)`
from algebraic cycles to integer-valued constructible functions, characterized inductively via
complex links of Nash-transverse linear forms (Brasselet-Le-Seade, Duke Math. J. 101 (2000),
Theorem 3.1).

Let `L(T^* X)` be the group of closed conic complex Lagrangian cycles in the cotangent bundle
`T^* X`, and let `Eu : L(T^* X) -> CF(X)` be Kashiwara-Schapira's Euler morphism (Sheaves on
Manifolds (1990), Section 9.7, Theorem 9.7.11), sending the characteristic cycle `CC(F)` of a
constructible sheaf complex to its stalkwise Euler characteristic function. Let
`res : CF(T^* X) -> CF(X)` be restriction along the zero section `0_X : X -> T^* X`.

The question asks whether, for every closed subvariety `V` of `X`, one has
`Eu(closure(T^*_V X)) = res (T_{T^* X}(closure(T^*_V X)))`.
-/

namespace OMA.S_mo_501507

/-- The standard topological `k`-simplex in `Fin (k + 1) -> R`. -/
def StdSimplex (k : ℕ) : Type :=
  { x : Fin (k + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

noncomputable instance instTopologicalSpaceStdSimplex (k : ℕ) :
    TopologicalSpace (StdSimplex k) :=
  instTopologicalSpaceSubtype

/-- The `i`-th face inclusion `StdSimplex k -> StdSimplex (k + 1)`. -/
def simplexFace {k : ℕ} (i : Fin (k + 2)) : C(StdSimplex k, StdSimplex (k + 1)) :=
  ⟨fun x =>
    ⟨i.insertNth (α := fun _ => ℝ) (0 : ℝ) x.1,
      ⟨i.forall_iff_succAbove.2
        ⟨(i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) x.1).symm ▸ le_rfl,
          fun j => (i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) x.1 j).symm ▸ x.2.1 j⟩,
        (Fin.sum_univ_succAbove (i.insertNth (α := fun _ => ℝ) (0 : ℝ) x.1) i).trans
          ((congrArg₂ (· + ·) (i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) x.1)
            (Finset.sum_congr rfl (fun j _ =>
              i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) x.1 j))).trans
            ((zero_add _).trans x.2.2))⟩⟩,
    Continuous.subtype_mk
      (continuous_pi (i.forall_iff_succAbove.2
        ⟨(continuous_const : Continuous fun _ : StdSimplex k => (0 : ℝ)).congr
          (fun x => (i.insertNth_apply_same (α := fun _ => ℝ) (0 : ℝ) x.1).symm),
          fun j => ((continuous_apply j).comp (continuous_subtype_val (p := fun y :
              Fin (k + 1) → ℝ => (∀ r, 0 ≤ y r) ∧ ∑ r, y r = 1))).congr
            (fun x => (i.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : ℝ) x.1 j).symm)⟩)) _⟩

/-- Singular `k`-chains of `Y` with rational coefficients. -/
abbrev SingularChain (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Type _ :=
  C(StdSimplex k, Y) →₀ ℚ

/-- The singular boundary operator `C_{k+1}(Y; Q) -> C_k(Y; Q)`. -/
noncomputable def singularBoundary (Y : Type*) [TopologicalSpace Y] (k : ℕ) :
    SingularChain Y (k + 1) →ₗ[ℚ] SingularChain Y k :=
  Finsupp.linearCombination ℚ fun σ : C(StdSimplex (k + 1), Y) =>
    ∑ i : Fin (k + 2), ((-1 : ℚ) ^ (i : ℕ)) • Finsupp.single (σ.comp (simplexFace i)) (1 : ℚ)

/-- Singular homology `H_k(Y; Q)` in degree `k`. -/
def SingularHomology (Y : Type*) [TopologicalSpace Y] : ℕ → Type _
  | 0 => SingularChain Y 0 ⧸ LinearMap.range (singularBoundary Y 0)
  | k + 1 =>
      LinearMap.ker (singularBoundary Y k) ⧸
        Submodule.comap (LinearMap.ker (singularBoundary Y k)).subtype
          (LinearMap.range (singularBoundary Y (k + 1)))

noncomputable instance instAddCommGroupSingularHomology (Y : Type*) [TopologicalSpace Y] :
    ∀ k : ℕ, AddCommGroup (SingularHomology Y k)
  | 0 => Submodule.Quotient.addCommGroup _
  | _ + 1 => Submodule.Quotient.addCommGroup _

noncomputable instance instModuleSingularHomology (Y : Type*) [TopologicalSpace Y] :
    ∀ k : ℕ, Module ℚ (SingularHomology Y k)
  | 0 => Submodule.Quotient.module _
  | _ + 1 => Submodule.Quotient.module _

/-- Topological Euler characteristic `sum_k (-1)^k dim_Q H_k(Y; Q)`. -/
noncomputable def eulerChar (Y : Type*) [TopologicalSpace Y] : ℤ :=
  ∑' k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℚ (SingularHomology Y k) : ℤ)

/-- Integration of an integer-valued function against Euler characteristic over `S`. -/
noncomputable def eulerIntegral {X : Type*} [TopologicalSpace X] (S : Set X) (f : X → ℤ) : ℤ :=
  ∑' c : ℤ, c * eulerChar { x : X // x ∈ S ∧ f x = c }

/-- Squared standard Hermitian norm on `Fin m -> C`. -/
noncomputable def euclidNormSq {m : ℕ} (z : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖z i‖ ^ 2

/-- Common zero locus of a set of complex polynomials in `C^N`. -/
def IsAffineAlgSet {N : ℕ} (A : Set (Fin N → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin N) ℂ),
    A = { z : Fin N → ℂ | ∀ P ∈ F, MvPolynomial.eval z P = 0 }

/-- Regular (locally rational without poles) map between subsets of complex affine spaces. -/
def IsRegularMap {N₁ N₂ : ℕ} (S : Set (Fin N₁ → ℂ))
    (g : (Fin N₁ → ℂ) → (Fin N₂ → ℂ)) : Prop :=
  ∀ z ∈ S, ∃ (P Q : Fin N₂ → MvPolynomial (Fin N₁) ℂ),
    (∀ j, MvPolynomial.eval z (Q j) ≠ 0) ∧
    ∀ᶠ w in nhds z, w ∈ S → ∀ j,
      MvPolynomial.eval w (Q j) ≠ 0 ∧
        g w j = MvPolynomial.eval w (P j) / MvPolynomial.eval w (Q j)

/-- An affine algebraic chart identifying an open subset of `X` with a closed algebraic set in
`C^N` equipped with its analytic topology. -/
structure AffineChart (X : Type*) [TopologicalSpace X] (N : ℕ) where
  dom : Set X
  target : Set (Fin N → ℂ)
  toFun : X → (Fin N → ℂ)
  invFun : (Fin N → ℂ) → X
  isOpen_dom : IsOpen dom
  isAlg_target : IsAffineAlgSet target
  mapsTo : Set.MapsTo toFun dom target
  inv_mapsTo : Set.MapsTo invFun target dom
  left_inv : ∀ x ∈ dom, invFun (toFun x) = x
  right_inv : ∀ z ∈ target, toFun (invFun z) = z
  continuousOn_toFun : ContinuousOn toFun dom
  continuousOn_invFun : ContinuousOn invFun target

/-- A local holomorphic coordinate chart identifying an open subset of `X` with an open subset
of `C^m`. -/
structure HolomorphicChart (X : Type*) [TopologicalSpace X] (m : ℕ) where
  dom : Set X
  cod : Set (Fin m → ℂ)
  toFun : X → (Fin m → ℂ)
  invFun : (Fin m → ℂ) → X
  isOpen_dom : IsOpen dom
  isOpen_cod : IsOpen cod
  mapsTo : Set.MapsTo toFun dom cod
  inv_mapsTo : Set.MapsTo invFun cod dom
  left_inv : ∀ x ∈ dom, invFun (toFun x) = x
  right_inv : ∀ z ∈ cod, toFun (invFun z) = z
  continuousOn_toFun : ContinuousOn toFun dom
  continuousOn_invFun : ContinuousOn invFun cod

/-- A smooth irreducible complex algebraic variety of complex dimension `m`, equipped with its
Zariski topology, finite affine algebraic atlas, and compatible analytic manifold atlas. -/
structure SmoothComplexVariety (X : Type*) [TopologicalSpace X] (m : ℕ) where
  t2 : T2Space X
  nonempty : Nonempty X
  isZariskiClosed : Set X → Prop
  zariskiClosed_empty : isZariskiClosed ∅
  zariskiClosed_univ : isZariskiClosed Set.univ
  zariskiClosed_union : ∀ Z₁ Z₂, isZariskiClosed Z₁ → isZariskiClosed Z₂ →
    isZariskiClosed (Z₁ ∪ Z₂)
  zariskiClosed_sInter : ∀ F : Set (Set X), (∀ Z ∈ F, isZariskiClosed Z) →
    isZariskiClosed (⋂₀ F)
  isClosed_of_zariskiClosed : ∀ Z, isZariskiClosed Z → IsClosed Z
  zariski_irred : ∀ Z₁ Z₂, isZariskiClosed Z₁ → isZariskiClosed Z₂ →
    Set.univ ⊆ Z₁ ∪ Z₂ → Z₁ = Set.univ ∨ Z₂ = Set.univ
  isHolChart : HolomorphicChart X m → Prop
  holChart_around : ∀ p : X, ∃ c, isHolChart c ∧ p ∈ c.dom ∧ c.toFun p = 0
  holChart_compat : ∀ c₁ c₂, isHolChart c₁ → isHolChart c₂ →
    DifferentiableOn ℂ (c₂.toFun ∘ c₁.invFun) (c₁.toFun '' (c₁.dom ∩ c₂.dom))
  affine_cover : ∃ (k : ℕ) (N : Fin k → ℕ) (a : ∀ i : Fin k, AffineChart X (N i)),
    (⋃ i, (a i).dom) = Set.univ ∧
    (∀ i, isZariskiClosed (a i).domᶜ) ∧
    (∀ i j, IsRegularMap ((a i).toFun '' ((a i).dom ∩ (a j).dom))
      ((a j).toFun ∘ (a i).invFun)) ∧
    (∀ Z : Set X, isZariskiClosed Z ↔
      ∀ i, ∃ W, IsAffineAlgSet W ∧ (a i).toFun '' (Z ∩ (a i).dom) = W ∩ (a i).target) ∧
    (∀ (i : Fin k) (c : HolomorphicChart X m), isHolChart c →
      DifferentiableOn ℂ ((a i).toFun ∘ c.invFun) (c.toFun '' (c.dom ∩ (a i).dom)))

/-- Zariski closure of a subset `S` of `X`. -/
def zariskiClosure {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) (S : Set X) : Set X :=
  ⋂₀ { Z : Set X | hX.isZariskiClosed Z ∧ S ⊆ Z }

/-- Local `d`-dimensional complex submanifold condition at `z` in `C^m`. -/
def IsComplexSubmanifoldAt {m : ℕ} (S : Set (Fin m → ℂ)) (d : ℕ) (z : Fin m → ℂ) : Prop :=
  d ≤ m ∧ z ∈ S ∧
  ∃ (U V : Set (Fin m → ℂ)) (ψ ψInv : (Fin m → ℂ) → (Fin m → ℂ)),
    IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ ψ z = 0 ∧
    Set.MapsTo ψ U V ∧ Set.MapsTo ψInv V U ∧
    (∀ w ∈ U, ψInv (ψ w) = w) ∧ (∀ w ∈ V, ψ (ψInv w) = w) ∧
    DifferentiableOn ℂ ψ U ∧ DifferentiableOn ℂ ψInv V ∧
    ∀ w ∈ U, w ∈ S ↔ ∀ i : Fin m, d ≤ (i : ℕ) → ψ w i = 0

/-- Geometric holomorphic tangent vectors to `S` at `z` in `C^m`. -/
def holTangentSet {m : ℕ} (S : Set (Fin m → ℂ)) (z : Fin m → ℂ) : Set (Fin m → ℂ) :=
  { v : Fin m → ℂ | ∃ γ : ℂ → (Fin m → ℂ),
    γ 0 = z ∧ (∀ᶠ t in nhds (0 : ℂ), γ t ∈ S) ∧
      DifferentiableAt ℂ γ 0 ∧ fderiv ℂ γ 0 1 = v }

/-- Smooth `d`-dimensional locus of a subset `W` of `X`. -/
def regLocus {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) (W : Set X) (d : ℕ) : Set X :=
  { p : X | p ∈ W ∧ ∃ c, hX.isHolChart c ∧ p ∈ c.dom ∧
    IsComplexSubmanifoldAt (c.toFun '' (W ∩ c.dom)) d (c.toFun p) }

/-- Irreducible closed subvariety of `X` of complex dimension `d`. -/
def IsIrredClosedSubvariety {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) (W : Set X) (d : ℕ) : Prop :=
  W.Nonempty ∧ hX.isZariskiClosed W ∧
  (∀ Z₁ Z₂, hX.isZariskiClosed Z₁ → hX.isZariskiClosed Z₂ → W ⊆ Z₁ ∪ Z₂ → W ⊆ Z₁ ∨ W ⊆ Z₂) ∧
  d ≤ m ∧ (regLocus hX W d).Nonempty ∧ W ⊆ closure (regLocus hX W d)

/-- The group `Z_*(X)` of algebraic cycles on `X`. -/
abbrev AlgCycle {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) : Type _ :=
  { W : Set X // ∃ d : ℕ, IsIrredClosedSubvariety hX W d } →₀ ℤ

/-- Algebraically constructible subsets of `X` (Boolean closure of Zariski-closed sets). -/
inductive IsConstructibleSet {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) : Set X → Prop
  | of_zariskiClosed {Z : Set X} : hX.isZariskiClosed Z → IsConstructibleSet hX Z
  | compl {S : Set X} : IsConstructibleSet hX S → IsConstructibleSet hX Sᶜ
  | union {S₁ S₂ : Set X} :
      IsConstructibleSet hX S₁ → IsConstructibleSet hX S₂ → IsConstructibleSet hX (S₁ ∪ S₂)

/-- The abelian group `CF(X)` of integer-valued constructible functions on `X`. -/
def CF {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) : AddSubgroup (X → ℤ) :=
  AddSubgroup.closure
    { f : X → ℤ | ∃ S : Set X, IsConstructibleSet hX S ∧ f = S.indicator (fun _ => (1 : ℤ)) }

/-- Limiting `d`-dimensional tangent spaces in the fiber over `0` of the Nash blow-up of `S`. -/
def IsInNashFiber {m : ℕ} (S : Set (Fin m → ℂ)) (d : ℕ)
    (E : Submodule ℂ (Fin m → ℂ)) : Prop :=
  ∃ (z : ℕ → (Fin m → ℂ)) (b : ℕ → Fin d → (Fin m → ℂ)) (b₀ : Fin d → (Fin m → ℂ)),
    (∀ n, IsComplexSubmanifoldAt S d (z n) ∧
      (Submodule.span ℂ (Set.range (b n)) : Set (Fin m → ℂ)) = holTangentSet S (z n)) ∧
    Filter.Tendsto z Filter.atTop (nhds 0) ∧
    (∀ j, Filter.Tendsto (fun n => b n j) Filter.atTop (nhds (b₀ j))) ∧
    LinearIndependent ℂ b₀ ∧
    E = Submodule.span ℂ (Set.range b₀)

/-- Characterization of MacPherson's local Euler obstruction function `p |-> Eu_p(W)` on an
irreducible `d`-dimensional closed subvariety `W` of `X` (vanishing off `W`, equal to `1` on
`W_reg`, and satisfying the Brasselet-Le-Seade complex-link identity at every `p` in `W`). -/
def IsEulerObstructionFun {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) (W : Set X) (d : ℕ) (e : X → ℤ) : Prop :=
  e ∈ CF hX ∧
  (∀ p, p ∉ W → e p = 0) ∧
  (∀ p ∈ regLocus hX W d, e p = 1) ∧
  ∀ (p : X) (c : HolomorphicChart X m),
    p ∈ W → hX.isHolChart c → p ∈ c.dom → c.toFun p = 0 →
    ∀ ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ,
      (∀ E, IsInNashFiber (c.toFun '' (W ∩ c.dom)) d E → ∃ v ∈ E, ℓ v ≠ 0) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℂ, 0 < ‖δ‖ → ‖δ‖ ≤ δ₀ →
          e p = eulerIntegral
            { q : X | q ∈ W ∩ c.dom ∧ euclidNormSq (c.toFun q) ≤ ε ^ 2 ∧ ℓ (c.toFun q) = δ } e

/-- MacPherson's local Euler obstruction constructible function `p |-> Eu_p(W)`. -/
noncomputable def eulerObstructionCF {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) (W : Set X) : CF hX :=
  open Classical in
  if h : ∃ e : CF hX, ∃ d : ℕ,
      IsIrredClosedSubvariety hX W d ∧ IsEulerObstructionFun hX W d e.1
  then Classical.choose h
  else 0

/-- MacPherson's group homomorphism `T_X : Z_*(X) -> CF(X)`. -/
noncomputable def macphersonT {X : Type*} [TopologicalSpace X] {m : ℕ}
    (hX : SmoothComplexVariety X m) : AlgCycle hX →+ CF hX :=
  (Finsupp.linearCombination ℤ
    fun W : { W : Set X // ∃ d : ℕ, IsIrredClosedSubvariety hX W d } =>
      eulerObstructionCF hX W.1).toAddMonoidHom

/-- Combine base coordinates and fiber covector coordinates into `Fin (m + m) -> C`. -/
def cotPair {m : ℕ} (z ξ : Fin m → ℂ) : Fin (m + m) → ℂ :=
  Fin.addCases z ξ

/-- Canonical holomorphic symplectic pairing `sum_i (xi_i w_i - eta_i v_i)` on `T^* C^m`. -/
def canonicalSymplectic {m : ℕ} (u w : Fin (m + m) → ℂ) : ℂ :=
  ∑ i : Fin m,
    (u (Fin.natAdd m i) * w (Fin.castAdd m i) - w (Fin.natAdd m i) * u (Fin.castAdd m i))

/-- Algebraic cotangent bundle structure exhibiting `TX` as `T^* X` with projection, zero
section `0_X`, fiber scaling, and canonical induced cotangent coordinates. -/
structure CotangentBundleData {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    (hX : SmoothComplexVariety X m) (hTX : SmoothComplexVariety TX (m + m)) where
  proj : TX → X
  zeroSec : X → TX
  fiberSmul : ℂ → TX → TX
  covector : HolomorphicChart X m → TX → (Fin m → ℂ)
  proj_zeroSec : ∀ p, proj (zeroSec p) = p
  proj_fiberSmul : ∀ a q, proj (fiberSmul a q) = proj q
  fiberSmul_one : ∀ q, fiberSmul 1 q = q
  fiberSmul_mul : ∀ a b q, fiberSmul (a * b) q = fiberSmul a (fiberSmul b q)
  fiberSmul_zero : ∀ q, fiberSmul 0 q = zeroSec (proj q)
  continuous_proj : Continuous proj
  continuous_zeroSec : Continuous zeroSec
  zariski_proj : ∀ Z, hX.isZariskiClosed Z → hTX.isZariskiClosed (proj ⁻¹' Z)
  zariski_zeroSec : ∀ Z, hTX.isZariskiClosed Z → hX.isZariskiClosed (zeroSec ⁻¹' Z)
  zariski_fiberSmul : ∀ (a : ℂ) (Z : Set TX), a ≠ 0 → hTX.isZariskiClosed Z →
    hTX.isZariskiClosed ((fiberSmul a) ⁻¹' Z)
  covector_zeroSec : ∀ c, hX.isHolChart c → ∀ p ∈ c.dom, covector c (zeroSec p) = 0
  covector_fiberSmul : ∀ c, hX.isHolChart c → ∀ (a : ℂ), ∀ q, proj q ∈ c.dom →
    covector c (fiberSmul a q) = a • covector c q
  cotChart : ∀ c, hX.isHolChart c → ∃ C : HolomorphicChart TX (m + m),
    hTX.isHolChart C ∧ C.dom = proj ⁻¹' c.dom ∧
    C.cod = { w | (fun i : Fin m => w (Fin.castAdd m i)) ∈ c.cod } ∧
    ∀ q ∈ C.dom, C.toFun q = cotPair (c.toFun (proj q)) (covector c q)
  covector_change : ∀ c₁ c₂, hX.isHolChart c₁ → hX.isHolChart c₂ →
    ∀ q, proj q ∈ c₁.dom ∩ c₂.dom → ∀ v : Fin m → ℂ,
      ∑ i : Fin m, covector c₂ q i *
        fderiv ℂ (c₂.toFun ∘ c₁.invFun) (c₁.toFun (proj q)) v i =
      ∑ i : Fin m, covector c₁ q i * v i

/-- Restriction `res : CF(T^* X) -> CF(X)` to the zero section `0_X` of `T^* X`. -/
def zeroSectionRes {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) : CF hTX →+ CF hX :=
  { toFun := fun f =>
      ⟨f.1 ∘ D.zeroSec,
        AddSubgroup.closure_induction
          (fun _ hg =>
            let ⟨S, hS, hEq⟩ := hg
            AddSubgroup.subset_closure ⟨D.zeroSec ⁻¹' S,
              IsConstructibleSet.rec
                (fun hZ => .of_zariskiClosed (D.zariski_zeroSec _ hZ))
                (fun _ ih => .compl ih)
                (fun _ _ ih₁ ih₂ => .union ih₁ ih₂)
                hS,
              (congrArg (fun u : TX → ℤ => u ∘ D.zeroSec) hEq).trans
                (funext fun x => (Set.indicator_comp_right D.zeroSec
                  (s := S) (g := fun _ => (1 : ℤ)) (x := x)).symm)⟩)
          (CF hX).zero_mem
          (fun _ _ _ _ h₁ h₂ => (CF hX).add_mem h₁ h₂)
          (fun _ _ h₁ => (CF hX).neg_mem h₁)
          f.2⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

/-- The conormal bundle `T^*_{V_reg} X` over the smooth locus of a `d`-dimensional subvariety. -/
def smoothConormal {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) (V : Set X) (d : ℕ) : Set TX :=
  { q : TX | D.proj q ∈ regLocus hX V d ∧
    ∃ c, hX.isHolChart c ∧ D.proj q ∈ c.dom ∧
      IsComplexSubmanifoldAt (c.toFun '' (V ∩ c.dom)) d (c.toFun (D.proj q)) ∧
      ∀ v ∈ holTangentSet (c.toFun '' (V ∩ c.dom)) (c.toFun (D.proj q)),
        ∑ i : Fin m, D.covector c q i * v i = 0 }

/-- The closed conormal variety `closure(T^*_V X)` in `T^* X`. -/
def conormalClosure {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) (V : Set X) (d : ℕ) : Set TX :=
  zariskiClosure hTX (smoothConormal D V d)

/-- An irreducible closed conic complex Lagrangian subvariety of `T^* X`. -/
def IsIrredConicLagrangian {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) (Λ : Set TX) : Prop :=
  IsIrredClosedSubvariety hTX Λ m ∧
  (∀ q ∈ Λ, ∀ a : ℂ, a ≠ 0 → D.fiberSmul a q ∈ Λ) ∧
  ∀ q ∈ regLocus hTX Λ m, ∀ c, hX.isHolChart c → D.proj q ∈ c.dom →
    let φ : TX → (Fin (m + m) → ℂ) := fun r => cotPair (c.toFun (D.proj r)) (D.covector c r)
    let Tq := holTangentSet (φ '' (Λ ∩ D.proj ⁻¹' c.dom)) (φ q)
    ∀ u ∈ Tq, ∀ w ∈ Tq, canonicalSymplectic u w = 0

/-- The abelian group `L(T^* X)` of closed conic complex Lagrangian cycles on `T^* X`. -/
abbrev LagCycle {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) : Type _ :=
  { Λ : Set TX // IsIrredConicLagrangian D Λ } →₀ ℤ

/-- Graph embedding `z |-> (z, dg(z))` of the holomorphic differential of `g : C^m -> C`. -/
noncomputable def diffGraphMap {m : ℕ} (g : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    Fin (m + m) → ℂ :=
  cotPair z fun i : Fin m => fderiv ℂ g z (Pi.single i 1)

/-- Characteristic cycle relation `L = CC(F)` for a constructible function `f = chi(F)` and a
conic Lagrangian cycle `L` in `L(T^* X)`, via Kashiwara's microlocal Morse index formula at
generic smooth points of every irreducible closed conic Lagrangian. -/
def IsCharacteristicCycle {X TX : Type*} [TopologicalSpace X] [TopologicalSpace TX] {m : ℕ}
    {hX : SmoothComplexVariety X m} {hTX : SmoothComplexVariety TX (m + m)}
    (D : CotangentBundleData hX hTX) (f : CF hX) (L : LagCycle D) : Prop :=
  ∀ Λ : { Λ : Set TX // IsIrredConicLagrangian D Λ },
    ∃ Ω : Set TX, Ω ⊆ regLocus hTX Λ.1 m ∧
      IsOpen { q : regLocus hTX Λ.1 m | q.1 ∈ Ω } ∧
      regLocus hTX Λ.1 m ⊆ closure Ω ∧
      ∀ (q : TX) (c : HolomorphicChart X m),
        q ∈ Ω → hX.isHolChart c → D.proj q ∈ c.dom → c.toFun (D.proj q) = 0 →
        ∀ (W : Set (Fin m → ℂ)) (g : (Fin m → ℂ) → ℂ),
          IsOpen W → W ⊆ c.cod → (0 : Fin m → ℂ) ∈ W →
          DifferentiableOn ℂ g W → g 0 = 0 →
          (∀ i : Fin m, fderiv ℂ g 0 (Pi.single i 1) = D.covector c q i) →
          (let φ : TX → (Fin (m + m) → ℂ) :=
              fun r => cotPair (c.toFun (D.proj r)) (D.covector c r);
            LinearMap.range (fderiv ℂ (diffGraphMap g) 0).toLinearMap ⊔
              Submodule.span ℂ (holTangentSet (φ '' (Λ.1 ∩ D.proj ⁻¹' c.dom)) (φ q)) = ⊤) →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℂ, 0 < ‖δ‖ → ‖δ‖ ≤ δ₀ →
              L Λ = f.1 (D.proj q) - eulerIntegral
                { x : X | x ∈ c.dom ∧ euclidNormSq (c.toFun x) ≤ ε ^ 2 ∧ g (c.toFun x) = δ }
                f.1

/-- Kashiwara-Schapira's Euler morphism `Eu = chi o CC^{-1}` evaluated on a generator. -/
noncomputable def kashiwaraSchapiraEulerGen {X TX : Type*} [TopologicalSpace X]
    [TopologicalSpace TX] {m : ℕ} {hX : SmoothComplexVariety X m}
    {hTX : SmoothComplexVariety TX (m + m)} (D : CotangentBundleData hX hTX)
    (Λ : { Λ : Set TX // IsIrredConicLagrangian D Λ }) : CF hX :=
  open Classical in
  if h : ∃ f : CF hX, IsCharacteristicCycle D f (Finsupp.single Λ 1)
  then Classical.choose h
  else 0

/-- Kashiwara-Schapira's Euler morphism `Eu : L(T^* X) -> CF(X)` (Sheaves on Manifolds,
Section 9.7, Theorem 9.7.11). -/
noncomputable def kashiwaraSchapiraEuler {X TX : Type*} [TopologicalSpace X]
    [TopologicalSpace TX] {m : ℕ} {hX : SmoothComplexVariety X m}
    {hTX : SmoothComplexVariety TX (m + m)} (D : CotangentBundleData hX hTX) :
    LagCycle D →+ CF hX :=
  (Finsupp.linearCombination ℤ (kashiwaraSchapiraEulerGen D)).toAddMonoidHom

/-- Does `Eu(closure(T^*_V X)) = res (T_{T^* X}(closure(T^*_V X)))` hold for every irreducible
closed subvariety `V` of every smooth complex algebraic variety `X`? -/
theorem main :
    ∀ (m : ℕ) (X TX : Type) [TopologicalSpace X] [TopologicalSpace TX]
      (hX : SmoothComplexVariety X m) (hTX : SmoothComplexVariety TX (m + m))
      (D : CotangentBundleData hX hTX) (d : ℕ) (V : Set X),
      IsIrredClosedSubvariety hX V d →
      ∀ hLag : IsIrredConicLagrangian D (conormalClosure D V d),
        kashiwaraSchapiraEuler D (Finsupp.single ⟨conormalClosure D V d, hLag⟩ 1) =
          zeroSectionRes D
            (macphersonT hTX
              (Finsupp.single ⟨conormalClosure D V d, ⟨m, hLag.1⟩⟩ 1)) := by
  sorry

end OMA.S_mo_501507
