import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spin smooth complex projective 6-fold with signature ±16

Source: https://mathoverflow.net/questions/430112

Asks whether there exists a spin (i.e. `c₁(T_M) / 2 ∈ H²(M, ℤ)`) smooth complex projective
6-fold `M` with topological signature `σ(M) = ±16` (motivated by the Rochlin–Ochanine theorem).
The author notes that an answer for either `-16` or `+16` resolves the question.

We formalize this affirmatively: there exists a concrete compact connected smooth complex
projective 6-fold `M` (a smooth complex 6-manifold holomorphically embedded as a projective
zero locus of homogeneous polynomials in some `ℂℙ^N`) together with a holomorphic square root
line bundle `L` of `det(T_M)` (`L ⊗ L ≅ det(T_M)`), such that for every cohomology and
signature theory on smooth complex projective manifolds satisfying the standard Chern-class,
Künneth/projective-space evaluation, transverse hypersurface fundamental-class, and
Hirzebruch signature axioms, `c₁(T_M) ∈ 2 H²(M, ℤ)` and `σ(M) = 16 ∨ σ(M) = -16`.
-/

open scoped BigOperators ContDiff Manifold Topology

namespace OMA.S_mo_430112

/-- Complex `d`-dimensional coordinate space `ℂ^d`. -/
abbrev Coordinates (d : ℕ) := Fin d → ℂ

/-- Nonzero vectors in `ℂ^{n+1}`. -/
abbrev NonzeroVec (n : ℕ) := {v : Fin (n + 1) → ℂ // v ≠ 0}

/-- Projective scaling equivalence on `ℂ^{n+1} \ {0}`. -/
def cpSetoid (n : ℕ) : Setoid (NonzeroVec n) where
  r u v := ∃ c : ℂˣ, (c : ℂ) • u.1 = v.1
  iseqv :=
    ⟨fun _ => ⟨1, one_smul ℂ _⟩,
     fun ⟨c, hc⟩ =>
       ⟨c⁻¹, hc ▸ ((mul_smul (c⁻¹ : ℂˣ).val (c : ℂ) _).symm.trans
         ((congrArg (· • _) c.inv_mul).trans (one_smul ℂ _)))⟩,
     fun ⟨c, hc⟩ ⟨d, hd⟩ =>
       ⟨d * c, (mul_smul (d : ℂ) (c : ℂ) _).trans ((congrArg ((d : ℂ) • ·) hc).trans hd)⟩⟩

/-- Complex projective space `ℂℙ^n` with its quotient topology. -/
abbrev CP (n : ℕ) := Quotient (cpSetoid n)

/-- Canonical projection `ℂ^{n+1} \ {0} → ℂℙ^n`. -/
def cpMk {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) : CP n :=
  Quotient.mk (cpSetoid n) ⟨v, hv⟩

/-- Standard affine open `U_k = {[z] ∈ ℂℙ^n | z_k ≠ 0}`. -/
def cpOpen (n : ℕ) (k : Fin (n + 1)) : Set (CP n) :=
  {p | ∀ v : Fin (n + 1) → ℂ, ∀ hv : v ≠ 0, cpMk v hv = p → v k ≠ 0}

/-- Standard affine parametrization `ℂ^n → ℂℙ^n` inserting `1` at coordinate `k`. -/
def cpAffine (n : ℕ) (k : Fin (n + 1)) (w : Coordinates n) : CP n :=
  cpMk (k.insertNth (α := fun _ => ℂ) (1 : ℂ) w) fun h =>
    one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) k (1 : ℂ) w).symm.trans
      (congrFun h k))

/-- Standard affine coordinate map `ℂℙ^n → ℂ^n` on `U_k` (`z_j / z_k` for `j ≠ k`). -/
noncomputable def cpCoord (n : ℕ) (k : Fin (n + 1)) (p : CP n) : Coordinates n :=
  fun i => (Quotient.out p).1 (k.succAbove i) / (Quotient.out p).1 k

/-- Homogeneous coordinate ratio `z_b / z_a` on `U_a ⊂ ℂℙ^n`. -/
noncomputable def cpRatio (n : ℕ) (a b : Fin (n + 1)) (p : CP n) : ℂ :=
  (Quotient.out p).1 b / (Quotient.out p).1 a

/-- Common projective zero locus of a finite set of homogeneous polynomials in `ℂℙ^N`. -/
def cpZeroLocus {N : ℕ} (P : Finset (MvPolynomial (Fin (N + 1)) ℂ)) : Set (CP N) :=
  {p | ∀ f ∈ P, ∀ v : Fin (N + 1) → ℂ, ∀ hv : v ≠ 0, cpMk v hv = p → MvPolynomial.eval v f = 0}

/-- Predicate that a `ChartedSpace` on `CP n` gives the standard holomorphic structure. -/
def IsStandardCPManifold (n : ℕ) [ChartedSpace (Coordinates n) (CP n)] : Prop :=
  IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) ∧
  ∀ k : Fin (n + 1),
    ContMDiff 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) ω (cpAffine n k) ∧
    ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) ω (cpCoord n k) (cpOpen n k)

/-- A compact connected smooth complex projective `d`-fold embedded in some `ℂℙ^N`. -/
structure SmoothProj (d : ℕ) where
  Carrier : Type
  [top : TopologicalSpace Carrier]
  [t2 : T2Space Carrier]
  [compact : CompactSpace Carrier]
  [connected : ConnectedSpace Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [charted : ChartedSpace (Coordinates d) Carrier]
  [manifold : IsManifold 𝓘(ℂ, Coordinates d) ω Carrier]
  ambDim : ℕ
  [cpCharted : ChartedSpace (Coordinates ambDim) (CP ambDim)]
  cpStandard : IsStandardCPManifold ambDim
  polys : Finset (MvPolynomial (Fin (ambDim + 1)) ℂ)
  polys_homog : ∀ f ∈ polys, ∃ deg : ℕ, 0 < deg ∧ f.IsHomogeneous deg
  emb : Carrier → CP ambDim
  emb_holo : ContMDiff 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates ambDim) ω emb
  emb_inj : Function.Injective emb
  emb_range : Set.range emb = cpZeroLocus polys
  emb_immersion : ∀ x : Carrier,
    Function.Injective (mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates ambDim) emb x)

/-- Local trivialization / transition-cocycle data for a rank-`r` complex vector bundle. -/
structure BundleData (X : Type) (r : ℕ) where
  Idx : Type
  openSet : Idx → Set X
  trans : Idx → Idx → X → Matrix (Fin r) (Fin r) ℂ

/-- Holomorphicity and cocycle conditions making `E` a genuine holomorphic vector bundle. -/
def IsHolVecBundle (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {r : ℕ} (E : BundleData X r) : Prop :=
  (∀ i, IsOpen (E.openSet i)) ∧
  (∀ x : X, ∃ i, x ∈ E.openSet i) ∧
  (∀ i j p q, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
    (fun x => E.trans i j x p q) (E.openSet i ∩ E.openSet j)) ∧
  (∀ i x, x ∈ E.openSet i → E.trans i i x = 1) ∧
  (∀ i j k x, x ∈ E.openSet i ∩ E.openSet j ∩ E.openSet k →
    E.trans i j x * E.trans j k x = E.trans i k x)

/-- Holomorphic tangent bundle cocycle of a `d`-dimensional complex manifold. -/
noncomputable def tangentBundleData (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] : BundleData X d where
  Idx := X
  openSet a := (chartAt (Coordinates d) a).source
  trans a b x := Matrix.of fun p q =>
    fderiv ℂ ((chartAt (Coordinates d) a) ∘ (chartAt (Coordinates d) b).symm)
      (chartAt (Coordinates d) b x) (Pi.single q 1) p

/-- Pullback of bundle data along a map `f : X → Y`. -/
def pullbackData {X Y : Type} {r : ℕ} (f : X → Y) (E : BundleData Y r) : BundleData X r where
  Idx := E.Idx
  openSet i := f ⁻¹' E.openSet i
  trans i j x := E.trans i j (f x)

/-- Determinant line bundle data `det(E)`. -/
def detData {X : Type} {r : ℕ} (E : BundleData X r) : BundleData X 1 where
  Idx := E.Idx
  openSet := E.openSet
  trans i j x := Matrix.of fun _ _ => (E.trans i j x).det

/-- Tensor product of two line bundles `L₁ ⊗ L₂`. -/
def tensorLineData {X : Type} (L₁ L₂ : BundleData X 1) : BundleData X 1 where
  Idx := L₁.Idx × L₂.Idx
  openSet p := L₁.openSet p.1 ∩ L₂.openSet p.2
  trans p q x := Matrix.of fun _ _ => L₁.trans p.1 q.1 x 0 0 * L₂.trans p.2 q.2 x 0 0

/-- Direct sum of two vector bundles `E₁ ⊕ E₂`. -/
def directSumData {X : Type} {r₁ r₂ : ℕ}
    (E₁ : BundleData X r₁) (E₂ : BundleData X r₂) : BundleData X (r₁ + r₂) where
  Idx := E₁.Idx × E₂.Idx
  openSet p := E₁.openSet p.1 ∩ E₂.openSet p.2
  trans p q x := Matrix.of fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => E₁.trans p.1 q.1 x i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => E₂.trans p.2 q.2 x i₂ j₂) j)
      i

/-- Trivial rank-1 holomorphic line bundle `𝒪_X`. -/
def trivialLineData (X : Type) : BundleData X 1 where
  Idx := Unit
  openSet _ := Set.univ
  trans _ _ _ := 1

/-- Hyperplane line bundle `𝒪_{ℂℙ^n}(1)` with transition `z_b / z_a` on `U_a ∩ U_b`. -/
noncomputable def oLineCPData (n : ℕ) : BundleData (CP n) 1 where
  Idx := Fin (n + 1)
  openSet k := cpOpen n k
  trans a b p := Matrix.of fun _ _ => cpRatio n a b p

/-- Holomorphic morphism between vector bundles on a complex `d`-manifold. -/
structure HolBundleHom (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {r₁ r₂ : ℕ} (E₁ : BundleData X r₁) (E₂ : BundleData X r₂) where
  map : E₂.Idx → E₁.Idx → X → Matrix (Fin r₂) (Fin r₁) ℂ
  map_holo : ∀ i j p q, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
    (fun x => map i j x p q) (E₂.openSet i ∩ E₁.openSet j)
  map_compat : ∀ i i' j j' x,
    x ∈ E₂.openSet i ∩ E₂.openSet i' ∩ E₁.openSet j ∩ E₁.openSet j' →
    map i j x = E₂.trans i i' x * map i' j' x * E₁.trans j' j x

/-- Holomorphic isomorphism between rank-`r` vector bundles. -/
def HolBundleIso (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {r : ℕ} (E₁ E₂ : BundleData X r) : Prop :=
  ∃ (φ : HolBundleHom d E₁ E₂) (ψ : HolBundleHom d E₂ E₁),
    (∀ i j x, x ∈ E₁.openSet i ∩ E₂.openSet j → ψ.map i j x * φ.map j i x = 1) ∧
    (∀ i j x, x ∈ E₂.openSet i ∩ E₁.openSet j → φ.map i j x * ψ.map j i x = 1)

/-- Short exact sequence `0 → E' → E → E'' → 0` of holomorphic vector bundles (`r = r' + r''`). -/
def HolBundleSES (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {r' r'' : ℕ} (E' : BundleData X r') (E : BundleData X (r' + r''))
    (E'' : BundleData X r'') : Prop :=
  ∃ (ι : HolBundleHom d E' E) (π : HolBundleHom d E E''),
    ∀ i' i i'' x, x ∈ E'.openSet i' ∩ E.openSet i ∩ E''.openSet i'' →
      π.map i'' i x * ι.map i i' x = 0 ∧
      Function.Injective (Matrix.mulVecLin (ι.map i i' x)) ∧
      Function.Surjective (Matrix.mulVecLin (π.map i'' i x))

/-- Holomorphic section of a line bundle `L` on a complex `d`-manifold. -/
structure HolSection (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    (L : BundleData X 1) where
  sec : L.Idx → X → ℂ
  sec_holo : ∀ i, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (sec i) (L.openSet i)
  sec_compat : ∀ i j x, x ∈ L.openSet i ∩ L.openSet j →
    sec i x = L.trans i j x 0 0 * sec j x

/-- `j : M → V` exhibits `M` as the smooth transverse zero locus of a section `s` of `L`. -/
def IsTransverseZeroLocus {d : ℕ} (M : SmoothProj d) (V : SmoothProj (d + 1))
    (j : M.Carrier → V.Carrier) (L : BundleData V.Carrier 1) : Prop :=
  letI := M.top; letI := M.charted; letI := M.manifold
  letI := V.top; letI := V.charted; letI := V.manifold
  ContMDiff 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) ω j ∧
  Function.Injective j ∧
  (∀ x : M.Carrier,
    Function.Injective (mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) j x)) ∧
  IsHolVecBundle (d + 1) L ∧
  ∃ s : HolSection (d + 1) L,
    Set.range j = {v : V.Carrier | ∀ i, v ∈ L.openSet i → s.sec i v = 0} ∧
    ∀ (x : M.Carrier) (i : L.Idx), j x ∈ L.openSet i →
      mfderiv 𝓘(ℂ, Coordinates (d + 1)) 𝓘(ℂ) (s.sec i) (j x) ≠ 0

/-- Standard axioms for integral cohomology, Chern classes, fundamental-class evaluation,
and the Hirzebruch signature theorem on smooth complex projective manifolds. -/
structure ProjectiveCohomologyTheory where
  H : ∀ {d : ℕ}, SmoothProj d → Type
  [ring : ∀ {d : ℕ} (X : SmoothProj d), CommRing (H X)]
  H2 : ∀ {d : ℕ} (X : SmoothProj d), Set (H X)
  pullback : ∀ {d₁ d₂ : ℕ} (X : SmoothProj d₁) (Y : SmoothProj d₂)
    (f : X.Carrier → Y.Carrier),
    letI := X.top; letI := X.charted; letI := Y.top; letI := Y.charted
    ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f → H Y →+* H X
  eval : ∀ {d : ℕ} (X : SmoothProj d), H X →+ ℤ
  sig : ∀ {d : ℕ}, SmoothProj d → ℤ
  c : ∀ {d r : ℕ} (X : SmoothProj d), BundleData X.Carrier r → ℕ → H X
  c_zero : ∀ {d r : ℕ} (X : SmoothProj d) (E : BundleData X.Carrier r),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E → c X E 0 = 1
  c_gt : ∀ {d r : ℕ} (X : SmoothProj d) (E : BundleData X.Carrier r) (k : ℕ),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E → r < k → c X E k = 0
  c_one_mem_H2 : ∀ {d r : ℕ} (X : SmoothProj d) (E : BundleData X.Carrier r),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E → c X E 1 ∈ H2 X
  c_pullback : ∀ {d₁ d₂ r : ℕ} (X : SmoothProj d₁) (Y : SmoothProj d₂)
    (f : X.Carrier → Y.Carrier)
    (hf : letI := X.top; letI := X.charted; letI := Y.top; letI := Y.charted
      ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f)
    (E : BundleData Y.Carrier r) (k : ℕ),
    letI := Y.top; letI := Y.charted; letI := Y.manifold
    IsHolVecBundle d₂ E → c X (pullbackData f E) k = pullback X Y f hf (c Y E k)
  c_iso : ∀ {d r : ℕ} (X : SmoothProj d) (E₁ E₂ : BundleData X.Carrier r) (k : ℕ),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E₁ → IsHolVecBundle d E₂ → HolBundleIso d E₁ E₂ → c X E₁ k = c X E₂ k
  c_ses : ∀ {d r' r'' : ℕ} (X : SmoothProj d)
    (E' : BundleData X.Carrier r') (E : BundleData X.Carrier (r' + r''))
    (E'' : BundleData X.Carrier r'') (k : ℕ),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E' → IsHolVecBundle d E → IsHolVecBundle d E'' →
    HolBundleSES d E' E E'' →
    c X E k = ∑ i ∈ Finset.range (k + 1), c X E' i * c X E'' (k - i)
  c1_det : ∀ {d r : ℕ} (X : SmoothProj d) (E : BundleData X.Carrier r),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d E → c X (detData E) 1 = c X E 1
  c1_tensor : ∀ {d : ℕ} (X : SmoothProj d) (L₁ L₂ : BundleData X.Carrier 1),
    letI := X.top; letI := X.charted; letI := X.manifold
    IsHolVecBundle d L₁ → IsHolVecBundle d L₂ →
    c X (tensorLineData L₁ L₂) 1 = c X L₁ 1 + c X L₂ 1
  eval_CP_prod : ∀ {a b : ℕ} (X : SmoothProj (a + b))
    (_ : ChartedSpace (Coordinates a) (CP a))
    (_ : ChartedSpace (Coordinates b) (CP b)),
    IsStandardCPManifold a → IsStandardCPManifold b →
    ∀ (p₁ : X.Carrier → CP a) (p₂ : X.Carrier → CP b),
      (letI := X.top; letI := X.charted
        ContMDiff 𝓘(ℂ, Coordinates (a + b)) 𝓘(ℂ, Coordinates a) ω p₁ ∧
        ContMDiff 𝓘(ℂ, Coordinates (a + b)) 𝓘(ℂ, Coordinates b) ω p₂) →
      Function.Bijective (fun x => (p₁ x, p₂ x)) →
      ∀ (i j : ℕ),
        eval X (c X (pullbackData p₁ (oLineCPData a)) 1 ^ i *
                c X (pullbackData p₂ (oLineCPData b)) 1 ^ j) =
          if i = a ∧ j = b then 1 else 0
  eval_hypersurface : ∀ {d : ℕ} (M : SmoothProj d) (V : SmoothProj (d + 1))
    (j : M.Carrier → V.Carrier) (L : BundleData V.Carrier 1)
    (hj : IsTransverseZeroLocus M V j L) (α : H V),
    eval M (pullback M V j hj.1 α) = eval V (α * c V L 1)
  hirzebruch_sig6 : ∀ (M : SmoothProj 6),
    letI := M.top; letI := M.charted
    let T := tangentBundleData 6 M.Carrier
    let c1 := c M T 1
    let c2 := c M T 2
    let c3 := c M T 3
    let c4 := c M T 4
    let c5 := c M T 5
    let c6 := c M T 6
    let p1 := c1 ^ 2 - 2 * c2
    let p2 := c2 ^ 2 - 2 * c1 * c3 + 2 * c4
    let p3 := c3 ^ 2 - 2 * c2 * c4 + 2 * c1 * c5 - 2 * c6
    945 * sig M = eval M (62 * p3 - 13 * p2 * p1 + 2 * p1 ^ 3)

/-- Main theorem (MO 430112): there exists a spin smooth complex projective 6-fold
with topological signature `±16`. -/
theorem main :
    ∃ (M : SmoothProj 6) (L : BundleData M.Carrier 1),
      (letI := M.top; letI := M.charted; letI := M.manifold
        IsHolVecBundle 6 L ∧
        HolBundleIso 6 (tensorLineData L L) (detData (tangentBundleData 6 M.Carrier))) ∧
      ∀ T : ProjectiveCohomologyTheory,
        (letI := M.top; letI := M.charted; letI := T.ring M
          ∃ η ∈ T.H2 M, T.c M (tangentBundleData 6 M.Carrier) 1 = 2 * η) ∧
        (T.sig M = 16 ∨ T.sig M = -16) := by
  sorry

end OMA.S_mo_430112
