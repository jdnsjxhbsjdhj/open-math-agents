import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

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

private structure Correction (d : Ends M N P) where
  B : Type
  [top : TopologicalSpace B]
  [charts : ChartedSpace (S 6) B]
  O : Opens d.W
  collar : (B × H 1) ≃ₘ⟮J, I⟯ O
  q : C(B, S2)
  f : C(S2, P)
  agreed : (d.F.comp (atZero collar.toHomeomorph)).Homotopic (f.comp q)
  disjointEnds : ((d.U : Set d.W) ∪ d.V) ∩ O = ∅

private instance {d : Ends M N P} (c : Correction d) : TopologicalSpace c.B := c.top

private instance {d : Ends M N P} (c : Correction d) : ChartedSpace (S 6) c.B := c.charts

private def Correction.boundaryImage {d : Ends M N P} (c : Correction d) : Set d.W :=
  range (atZero c.collar.toHomeomorph)

private def Ends.boundaryImages (d : Ends M N P) : Set d.W :=
  range (atZero d.a.toHomeomorph) ∪ range (atZero d.b.toHomeomorph)

private def CoversBoundary (d : Ends M N P) {n : ℕ} (c : Fin n → Correction d) : Prop :=
  (∀ i j, i ≠ j → ((c i).O : Set d.W) ∩ (c j).O = ∅) ∧
    d.boundaryImages ∪ (⋃ i, (c i).boundaryImage) = I.boundary d.W

end Boundary

private noncomputable def pt : TopCat.of PUnit.{1} ⟶ TopCat.of S2 :=
  ofHom (ContinuousMap.const PUnit basepoint)

private noncomputable abbrev Wedge := pushout pt pt

private def constPt : TopCat.of S2 ⟶ TopCat.of S2 :=
  ofHom (ContinuousMap.const S2 basepoint)

private def collapseL : Wedge ⟶ TopCat.of S2 :=
  pushout.desc (𝟙 _) constPt (by ext x; rfl)

private def collapseR : Wedge ⟶ TopCat.of S2 :=
  pushout.desc constPt (𝟙 _) (by ext x; rfl)

/-- Smooth replacement of the topological cylinder with finitely many based spherical
corrections. -/
def H1 : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] (h : M ≃ₜ N), L M → L N →
    ∃ (d : Ends M N M) (n : ℕ) (c : Fin n → Correction d) (x : M),
      CoversBoundary d c ∧ (∀ i, (c i).f basepoint = x ∧ TwoTorsion (c i).f) ∧
        d.leftMap.Homotopic (.id M) ∧ d.rightMap.Homotopic ⟨h.symm, h.symm.continuous⟩

/-- The smooth replacement of the correction boundary depends on a signed sum in degree
two. The coefficients come from the spin four-dimensional classes of the correction
components. -/
def H2 : Prop :=
  ∀ (M N P : Type) [TopologicalSpace M] [ChartedSpace (S 6) M]
    [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace P] [SimplyConnectedSpace P]
    (d : Ends M N P) (n : ℕ) (c : Fin n → Correction d), CoversBoundary d c →
    ∃ k : Fin n → ℤ, ∀ f : C(S2, P), sphereMap f = ∑ i, k i • sphereMap (c i).f →
      ∃ (d' : Ends M N P) (c' : Correction d'),
        c'.f = f ∧ L c'.B ∧ d'.boundaryImages ∪ c'.boundaryImage = I.boundary d'.W ∧
          d'.leftMap.Homotopic d.leftMap ∧ d'.rightMap.Homotopic d.rightMap

/-- The collapsed projections detect degree-two homology of the wedge. -/
def H3 : Prop :=
  ∀ (a b : Homology2.obj (TopCat.of S2) ⟶ Homology2.obj Wedge),
    a ≫ Homology2.map collapseL = b ≫ Homology2.map collapseL →
      a ≫ Homology2.map collapseR = b ≫ Homology2.map collapseR → a = b

/-- A based geometric pinch whose two collapsed projections have degree one. -/
def H4 : Prop :=
  ∃ p : TopCat.of S2 ⟶ Wedge,
    p basepoint = (pushout.inl pt pt) basepoint ∧
    Nonempty (TopCat.Homotopy (p ≫ collapseL) (𝟙 _)) ∧
    Nonempty (TopCat.Homotopy (p ≫ collapseR) (𝟙 _))

section Proof

private def PinchAdds : Prop :=
  ∃ p : TopCat.of S2 ⟶ Wedge,
    p basepoint = (pushout.inl pt pt) basepoint ∧
      Homology2.map p = Homology2.map (pushout.inl pt pt) + Homology2.map (pushout.inr pt pt)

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

private theorem pinch_adds (detect : H3) (geom : H4) : PinchAdds := by
  obtain ⟨p, hp, ⟨hL⟩, ⟨hR⟩⟩ := geom
  have hl : pushout.inl pt pt ≫ collapseL = 𝟙 _ := pushout.inl_desc _ _ _
  have hr : pushout.inr pt pt ≫ collapseL = constPt := pushout.inr_desc _ _ _
  have hl' : pushout.inl pt pt ≫ collapseR = constPt := pushout.inl_desc _ _ _
  have hr' : pushout.inr pt pt ≫ collapseR = 𝟙 _ := pushout.inr_desc _ _ _
  have h0 : Homology2.map constPt = 0 := sphereMap_const basepoint
  refine ⟨p, hp, detect _ _ ?_ ?_⟩
  · rw [← Functor.map_comp, Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp,
      hl, hr, h0, add_zero]
    exact hL.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 2
  · rw [← Functor.map_comp, Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp,
      hl', hr', h0, zero_add]
    exact hR.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 2

private theorem sphereMap_add (pinch : PinchAdds) {P : Type} [TopologicalSpace P] {x : P}
    (f g : C(S2, P)) (hf : f basepoint = x) (hg : g basepoint = x) :
    ∃ h : C(S2, P), h basepoint = x ∧ sphereMap h = sphereMap f + sphereMap g := by
  obtain ⟨p, hpt, hH⟩ := pinch
  have heq : pt ≫ ofHom f = pt ≫ ofHom g := by
    ext a
    exact hf.trans hg.symm
  let j := pushout.desc (ofHom f) (ofHom g) heq
  have hL : pushout.inl pt pt ≫ j = ofHom f := pushout.inl_desc _ _ _
  have hR : pushout.inr pt pt ≫ j = ofHom g := pushout.inr_desc _ _ _
  refine ⟨(p ≫ j).hom, ?_, ?_⟩
  · change j (p basepoint) = x
    rw [hpt]
    exact (congrArg (fun m : TopCat.of S2 ⟶ TopCat.of P => m basepoint) hL).trans hf
  · change Homology2.map (p ≫ j) = _
    rw [Functor.map_comp, hH, Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp,
      hL, hR]

private theorem zsmul_torsion {A : Type*} [AddCommGroup A] (a : A)
    (ha : (2 : ℕ) • a = 0) (k : ℤ) : k • a = 0 ∨ k • a = a := by
  have hz : (2 : ℤ) • a = 0 := by exact_mod_cast ha
  have hmod : k • a = (k % 2) • a := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
    rw [add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hz, smul_zero, add_zero]
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left
    rw [hmod, hk, zero_smul]
  · right
    rw [hmod, hk, one_smul]

private theorem sphereMap_sum (pinch : PinchAdds) {P : Type} [TopologicalSpace P] {n : ℕ}
    (x : P) (f : Fin n → C(S2, P)) (k : Fin n → ℤ)
    (h : ∀ i, f i basepoint = x ∧ TwoTorsion (f i)) :
    ∃ g : C(S2, P), g basepoint = x ∧ sphereMap g = ∑ i, k i • sphereMap (f i) := by
  classical
  suffices ∀ s : Finset (Fin n),
      ∃ g : C(S2, P), g basepoint = x ∧ sphereMap g = ∑ i ∈ s, k i • sphereMap (f i) by
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.const _ x, rfl, by simp [sphereMap_const]⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hsum⟩ := ih
    rw [Finset.sum_insert hi]
    rcases zsmul_torsion (sphereMap (f i)) (h i).2 (k i) with hzero | hone
    · exact ⟨g, hg, by rwa [hzero, zero_add]⟩
    · rw [hone, ← hsum]
      exact sphereMap_add pinch (f i) g (h i).1 hg

private theorem torsion_sum {P : Type} [TopologicalSpace P] {n : ℕ}
    (f : Fin n → C(S2, P)) (k : Fin n → ℤ) (h : ∀ i, TwoTorsion (f i)) :
    (2 : ℕ) • (∑ i, k i • sphereMap (f i)) = 0 := by
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_comm, h i, smul_zero]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 M N tM cM tN cN h hM hN
  let _ := tM
  let _ := cM
  let _ := tN
  let _ := cN
  have hM' : L M := hM
  have hN' : L N := hN
  have _ : SimplyConnectedSpace M := hM'.2.2.1
  obtain ⟨d, n, c, x, hcov, hc, hm, hn⟩ := h1 M N h hM' hN'
  obtain ⟨k, hk⟩ := h2 M N M d n c hcov
  obtain ⟨f, _, hf⟩ := sphereMap_sum (pinch_adds h3 h4) x (fun i => (c i).f) k hc
  obtain ⟨d', c', hcf, hl, hbd, hm', hn'⟩ := hk f hf
  have ht : TwoTorsion c'.f := by
    unfold TwoTorsion
    rw [hcf, hf]
    exact torsion_sum (fun i => (c i).f) k (fun i => (hc i).2)
  exact ⟨c'.B, d'.W, c'.top, c'.charts, c'.q, c'.f, d'.top, d'.charts,
    d'.U, d'.V, c'.O, d'.a, d'.b, c'.collar, d'.F,
    hl, ht, d'.smooth, d'.compactHausdorff, d'.spin, d'.disjointEnds, c'.disjointEnds,
    hbd, hm'.trans hm, hn'.trans hn, c'.agreed⟩

end Proof

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
