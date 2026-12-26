import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

open scoped ContDiff Manifold Topology
open TopologicalSpace ContinuousMap Function Set Metric CategoryTheory AlgebraicTopology TopCat
open CategoryTheory.Limits

private abbrev S (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E := S 7
private abbrev R := S 8
private abbrev H := EuclideanHalfSpace
private abbrev J := (𝓡 6).prod (𝓡∂ 1)
private abbrev I := 𝓡∂ 7
private abbrev S2 := sphere (0 : S 3) 1

private noncomputable def basepoint : S2 :=
  ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), by
    simp [PiLp.norm_single]⟩

private def K (P : Type) [TopologicalSpace P] : Prop :=
  CompactSpace P ∧ T2Space P ∧ SecondCountableTopology P

private def μ (v : E) (x : R) : R :=
  WithLp.toLp 2 (Fin.cons (-∑ k, v k * x k.succ) fun k =>
    let s := Pi.single k (1 : ℝ)
    let y j := x j.succ
    let d i j l := v i * (y j * s l - y l * s j) -
      v j * (y i * s l - y l * s i) + v l * (y i * s j - y j * s i)
    v k * x 0 + (d 0 1 6 + d 2 3 6 + d 4 5 6 + d 0 2 4 -
      d 0 3 5 - d 1 2 5 - d 1 3 4))

private def Z (W : Type) [TopologicalSpace W] [ChartedSpace (H 7) W] : Prop :=
  let c := extChartAt I
  let t p q u := c q ((c p).symm u)
  ∃ (U : W → Set E) (F : W → E → E →L[ℝ] E) (G : W → W → E → R →L[ℝ] R),
    let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
    (∀ p, IsOpen (I ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target ∧
      ContDiffOn ℝ ∞ (F p) (U p) ∧ ∀ z ∈ U p, Bijective (F p z)) ∧
    ∀ p q, ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q,
      let g := G p q z
      (∀ x, ‖g x‖ = ‖x‖) ∧
      (∀ w x, g (μ (F p z w) x) =
        μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x)) ∧
      ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (g x) = G p r z x

private def L (P : Type) [TopologicalSpace P] [ChartedSpace (S 6) P] : Prop :=
  IsManifold (𝓡 6) ∞ P ∧ K P ∧ SimplyConnectedSpace P ∧
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (H 7) Q)
      (_ : (P × H 1) ≃ₘ⟮J, I⟯ Q), IsManifold I ∞ Q ∧ Z Q

private abbrev Homology2 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

private noncomputable abbrev sphereMap {P : Type} [TopologicalSpace P] (f : C(S2, P)) :=
  Homology2.map (ofHom f)

private def TwoTorsion {P : Type} [TopologicalSpace P] (f : C(S2, P)) : Prop :=
  (2 : ℕ) • sphereMap f = 0

private structure Ends (M N P : Type)
    [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P] where
  W : Type
  [top : TopologicalSpace W]
  [charts : ChartedSpace (H 7) W]
  U : Opens W
  V : Opens W
  a : (M × H 1) ≃ₘ⟮J, I⟯ U
  b : (N × H 1) ≃ₘ⟮J, I⟯ V
  F : C(W, P)
  smooth : IsManifold I ∞ W
  compactHausdorff : K W
  spin : Z W
  disjointEnds : (U : Set W) ∩ V = ∅

private instance {M N P : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P]
    (d : Ends M N P) : TopologicalSpace d.W := d.top

private instance {M N P : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P]
    (d : Ends M N P) : ChartedSpace (H 7) d.W := d.charts

section Boundary

variable {M N P : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P]

private def atZero {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
    {U : Opens W} (c : (B × H 1) ≃ₜ U) : C(B, W) :=
  ⟨fun x => (c (x, 0)).1, by fun_prop⟩

private def Ends.leftMap (d : Ends M N P) : C(M, P) :=
  d.F.comp (atZero d.a.toHomeomorph)

private def Ends.rightMap (d : Ends M N P) : C(N, P) :=
  d.F.comp (atZero d.b.toHomeomorph)

private structure Piece (d : Ends M N P) where
  B : Type
  [top : TopologicalSpace B]
  [charts : ChartedSpace (S 6) B]
  O : Opens d.W
  collar : (B × H 1) ≃ₘ⟮J, I⟯ O
  smooth : IsManifold (𝓡 6) ∞ B
  compactHausdorff : K B
  disjointEnds : ((d.U : Set d.W) ∪ d.V) ∩ O = ∅

private instance {d : Ends M N P} (c : Piece d) : TopologicalSpace c.B := c.top
private instance {d : Ends M N P} (c : Piece d) : ChartedSpace (S 6) c.B := c.charts

private def Piece.boundary {d : Ends M N P} (c : Piece d) : C(c.B, d.W) :=
  atZero c.collar.toHomeomorph

private def Piece.map {d : Ends M N P} (c : Piece d) : C(c.B, P) := d.F.comp c.boundary

private abbrev S3 := sphere (0 : S 4) 1
private abbrev D3 := closedBall (0 : S 3) 1

private def inclusion : TopCat.of S2 ⟶ TopCat.of D3 :=
  ofHom ⟨fun z => ⟨z.1, sphere_subset_closedBall z.2⟩, by fun_prop⟩

private def DegreeTwo (δ : C(S2, S2)) : Prop :=
  sphereMap δ = (2 : ℕ) • 𝟙 (Homology2.obj (TopCat.of S2))

private abbrev Moore (δ : C(S2, S2)) := pushout (ofHom δ) inclusion

private def core (δ : C(S2, S2)) : C(S2, Moore δ) :=
  (pushout.inl (ofHom δ) inclusion).hom

private inductive Label
  | sphere
  | moore
  | resolved
  deriving DecidableEq

private def ReplacedMap (f : C(S2, P)) : Prop :=
  (∃ x : P, f = .const S2 x) ∨
    ∃ (δ : C(S2, S2)) (g : C(Moore δ, P)), DegreeTwo δ ∧ f = g.comp (core δ)

private def Piece.Matches {d : Ends M N P} (c : Piece d) : Label → Prop
  | .sphere => ∃ (q : C(c.B, S3)) (f : C(S3, P)), c.map.Homotopic (f.comp q)
  | .moore => ∃ (δ : C(S2, S2)) (q : C(c.B, Moore δ)) (f : C(Moore δ, P)),
      DegreeTwo δ ∧ c.map.Homotopic (f.comp q)
  | .resolved => ∃ (q : C(c.B, S2)) (f : C(S2, P)),
      ReplacedMap f ∧ c.map.Homotopic (f.comp q)

private structure Family {n : ℕ} (u : C(M, P)) (v : C(N, P)) (k : Fin n → Label) where
  ends : Ends M N P
  pieces : Fin n → Piece ends
  disjoint : ∀ i j, i ≠ j → ((pieces i).O : Set ends.W) ∩ (pieces j).O = ∅
  covers : range (atZero ends.a.toHomeomorph) ∪ range (atZero ends.b.toHomeomorph) ∪
    (⋃ i, range (pieces i).boundary) = I.boundary ends.W
  left : ends.leftMap.Homotopic u
  right : ends.rightMap.Homotopic v
  factors : ∀ i, (pieces i).Matches (k i)

end Boundary

private def Replace (l : Label) : Prop :=
  ∀ (M N P : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P]
    (u : C(M, P)) (v : C(N, P)) (n : ℕ) (k : Fin n → Label) (i : Fin n),
    k i = l → Nonempty (Family u v k) →
      Nonempty (Family u v (Function.update k i Label.resolved))

/-- Relative smoothing of a topological cylinder. Represent the dual of the relative
Kirby–Siebenmann class by disjoint embedded three-spheres and degree-two Moore spaces.
The integral part is spherical by the degree-three Hurewicz surjection. The Bockstein
part is carried by Moore spaces. Removing regular neighborhoods leaves a cylinder
complement with vanishing relative obstruction and provides the correction maps. -/
def H1 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N), L M → L N →
    ∃ (n : ℕ) (k : Fin n → Label),
      (∀ i, k i ≠ Label.resolved) ∧
      Nonempty (Family (.id M) (⟨h.symm, h.symm.continuous⟩ : C(N, M)) k)

/-- Resolve a single correction over a three-sphere. Spin bordism in degree six
over a three-sphere has coefficient summands in degrees six and three, both zero. -/
def H2 : Prop := Replace Label.sphere

/-- Resolve a single correction over a degree-two Moore space. The cofiber sequence
gives surjectivity of spin bordism in degree six from the core two-sphere, since
reduced spin bordism in degree five of the two-sphere is zero. -/
def H3 : Prop := Replace Label.moore

/-- Homotopy extension at one point of the two-sphere. -/
def H4 : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [PathConnectedSpace P]
    (b : S2) (f : C(S2, P)) (x : P), ∃ g : C(S2, P), g b = x ∧ f.Homotopic g

section Proof

private theorem sphereMap_eq_of_homotopic {P : Type} [TopologicalSpace P]
    {f g : C(S2, P)} (h : f.Homotopic g) : sphereMap f = sphereMap g := by
  obtain ⟨h⟩ := h
  exact (show TopCat.Homotopy (ofHom f) (ofHom g) from h)
    |>.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 2

private theorem sphereMap_const {P : Type} [TopologicalSpace P] (x : P) :
    sphereMap (ContinuousMap.const S2 x) = 0 := by
  let a : TopCat.of S2 ⟶ TopCat.of PUnit.{1} := ofHom (ContinuousMap.const S2 PUnit.unit)
  let b : TopCat.of PUnit.{1} ⟶ TopCat.of P := ofHom (ContinuousMap.const PUnit x)
  change Homology2.map (a ≫ b) = 0
  rw [Functor.map_comp]
  have ha : Homology2.map a = 0 :=
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ ℤ) (X := TopCat.of PUnit.{1})
      (n := 2) (by decide)).eq_of_tgt _ 0
  rw [ha, Limits.zero_comp]

private theorem sphereMap_inclusion : Homology2.map inclusion = 0 := by
  let _ : ContractibleSpace D3 := contractibleSpace_closedBall zero_le_one
  obtain ⟨p, hp⟩ := (id_nullhomotopic D3).comp_left inclusion.hom
  exact (sphereMap_eq_of_homotopic hp).trans (sphereMap_const p)

private theorem moore_torsion {P : Type} [TopologicalSpace P]
    (δ : C(S2, S2)) (hδ : DegreeTwo δ) (g : C(Moore δ, P)) :
    TwoTorsion (g.comp (core δ)) := by
  have hpush := pushout.condition (f := ofHom δ) (g := inclusion)
  have heq := congrArg Homology2.map hpush
  rw [Functor.map_comp, Functor.map_comp, sphereMap_inclusion, Limits.zero_comp] at heq
  change Homology2.map (ofHom δ) = _ at hδ
  rw [hδ, Preadditive.nsmul_comp, Category.id_comp] at heq
  change (2 : ℕ) • Homology2.map (pushout.inl (ofHom δ) inclusion ≫ ofHom g) = 0
  rw [Functor.map_comp, ← Preadditive.nsmul_comp, heq, Limits.zero_comp]

private theorem replacement_torsion {P : Type} [TopologicalSpace P]
    {f : C(S2, P)} (h : ReplacedMap f) : TwoTorsion f := by
  rcases h with ⟨x, rfl⟩ | ⟨δ, g, hδ, rfl⟩
  · simp [TwoTorsion, sphereMap_const]
  · exact moore_torsion δ hδ g

private theorem resolve_all
    (hs : H2) (hm : H3)
    {M N P : Type} [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P]
    {u : C(M, P)} {v : C(N, P)} {n : ℕ} (k : Fin n → Label)
    (hf : Nonempty (Family u v k)) : Nonempty (Family u v fun _ : Fin n => .resolved) := by
  classical
  have build : ∀ s : Finset (Fin n),
      Nonempty (Family u v fun j => if j ∈ s then .resolved else k j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | @insert i s hi ih =>
      let k' (j : Fin n) := if j ∈ s then Label.resolved else k j
      have hnew : Function.update k' i .resolved =
          (fun j => if j ∈ insert i s then Label.resolved else k j) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [k', Finset.mem_insert, hj]
      rw [← hnew]
      cases hk : k i with
      | sphere => exact hs M N P u v n k' i (by simp [k', hi, hk]) ih
      | moore => exact hm M N P u v n k' i (by simp [k', hi, hk]) ih
      | resolved =>
        have hsame : Function.update k' i .resolved = k' := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [k', hk]
          · exact Function.update_of_ne hj _ _
        rwa [hsame]
  simpa using build Finset.univ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 M N tM cM tN cN h hM hN
  let _ := tM
  let _ := cM
  let _ := tN
  let _ := cN
  have hM' : L M := hM
  have hN' : L N := hN
  let _ : SimplyConnectedSpace M := hM'.2.2.1
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨n, k, _, w⟩ := h1 M N h hM' hN'
  obtain ⟨w⟩ := resolve_all h2 h3 k w
  have parts (i : Fin n) : ∃ (q : C((w.pieces i).B, S2)) (f : C(S2, M)),
      f basepoint = x ∧ TwoTorsion f ∧ (w.pieces i).map.Homotopic (f.comp q) := by
    obtain ⟨q, f, hf, hq⟩ := w.factors i
    obtain ⟨g, hg, hfg⟩ := h4 M basepoint f x
    refine ⟨q, g, hg, ?_, hq.trans (hfg.comp (.refl q))⟩
    unfold TwoTorsion
    rw [← sphereMap_eq_of_homotopic hfg]
    exact replacement_torsion hf
  choose q f hb ht hq using parts
  refine ⟨?ends, n, ?pieces, x, ?cover, ?torsion, ?left, ?right⟩
  case ends =>
    use! w.ends.W, w.ends.U, w.ends.V, w.ends.a, w.ends.b, w.ends.F,
      w.ends.smooth, w.ends.compactHausdorff, w.ends.spin, w.ends.disjointEnds
  case pieces =>
    intro i
    use! (w.pieces i).B, (w.pieces i).O, (w.pieces i).collar, q i, f i, hq i,
      (w.pieces i).disjointEnds
  case cover => exact ⟨w.disjoint, w.covers⟩
  case torsion => exact fun i => ⟨hb i, ht i⟩
  case left => exact w.left
  case right => exact w.right

end Proof

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
