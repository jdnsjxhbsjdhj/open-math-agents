import OMAStatements.S_mo_327215
import Mathlib

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open OMA.S_mo_327215

noncomputable section

namespace Translation

variable {G W X : VarietyOver} [GrpObj G]

-- On a common chart W of G and X, use ordered pairs (destination, source).
-- The translating element is destination / source.
def dom (k : W ⟶ G) (j : W ⟶ X) : W ⊗ W ⟶ G ⊗ X :=
  lift ((fst W W ≫ k) / (snd W W ≫ k)) (snd W W ≫ j)

def divide (k : W ⟶ G) : G ⊗ W ≅ G ⊗ W where
  hom := lift (fst G W / (snd G W ≫ k)) (snd G W)
  inv := lift (fst G W * (snd G W ≫ k)) (snd G W)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [GrpObj.comp_div]

def inversion (G : VarietyOver) [GrpObj G] : G ≅ G where
  hom := (𝟙 G)⁻¹
  inv := (𝟙 G)⁻¹
  hom_inv_id := by rw [GrpObj.comp_inv, Category.comp_id, inv_inv]
  inv_hom_id := by rw [GrpObj.comp_inv, Category.comp_id, inv_inv]

variable (k : W ⟶ G) (j : W ⟶ X)

lemma isoOpen {A B : VarietyOver} (f : A ⟶ B) [IsIso f] : IsOpenImmersion f.left := by
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget Base).map f))
  infer_instance

lemma dom_open [IsOpenImmersion k.left] [IsOpenImmersion j.left] :
    IsOpenImmersion (dom k j).left := by
  have e : dom k j = (k ▷ W) ≫ (divide k).hom ≫ (G ◁ j) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [dom, divide, GrpObj.comp_div]
  have o₁ : IsOpenImmersion (k ▷ W).left := by rw [Over.whiskerRight_left]; infer_instance
  have o₂ : IsOpenImmersion (G ◁ j).left := by rw [Over.whiskerLeft_left]; infer_instance
  have o₃ := isoOpen (divide k).hom
  rw [e, Over.comp_left, Over.comp_left]
  infer_instance

lemma dense_open {A B : VarietyOver} [Nonempty A.left] [IrreducibleSpace B.left]
    (f : A ⟶ B) [IsOpenImmersion f.left] : IsDominant f.left :=
  ⟨f.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

lemma graph_open [IsOpenImmersion k.left] [IsOpenImmersion j.left] :
    IsOpenImmersion (lift (dom k j ≫ fst G X) (fst W W ≫ j)).left := by
  have e : lift (dom k j ≫ fst G X) (fst W W ≫ j) =
      (β_ W W).hom ≫ dom k j ≫ ((inversion G).hom ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [dom, inversion, GrpObj.comp_inv, GrpObj.comp_div]
    · simp [dom]
  rw [e, Over.comp_left, Over.comp_left]
  have := dom_open k j
  have o₁ := isoOpen (β_ W W).hom
  have o₂ := isoOpen ((inversion G).hom ▷ X)
  infer_instance

lemma step {T : VarietyOver} (u : T ⟶ W ⊗ W) (g : T ⟶ G) (x : T ⟶ X)
    (h : u ≫ dom k j = lift g x) :
    (u ≫ fst W W) ≫ k = g * ((u ≫ snd W W) ≫ k) ∧ (u ≫ snd W W) ≫ j = x := by
  constructor
  · apply div_eq_iff_eq_mul.mp
    simpa only [dom, Category.assoc, lift_fst, GrpObj.comp_div] using
      congrArg (fun z => z ≫ fst G X) h
  · simpa only [dom, Category.assoc, lift_snd] using congrArg (fun z => z ≫ snd G X) h

lemma monoOver {T Z : VarietyOver} (i : T ⟶ Z) [IsOpenImmersion i.left] : Mono i :=
  (Over.forget Base).mono_of_mono_map (inferInstanceAs (Mono i.left))

set_option maxHeartbeats 800000 in
def action [IsOpenImmersion k.left] [IsOpenImmersion j.left]
    [Nonempty (W ⊗ W).left] [IrreducibleSpace (G ⊗ X).left] [IsDominant j.left] :
    RationalAction G X where
  U := W ⊗ W
  domain := dom k j
  act := fst W W ≫ j
  open_domain := dom_open k j
  dense_domain := by
    have := dom_open k j
    exact dense_open _
  dominant_graph := by
    have := graph_open k j
    exact dense_open _
  dense_identity := by
    refine Dense.mono ?_ (show Dense (Set.range j.left) from j.left.denseRange)
    rintro _ ⟨w, rfl⟩
    refine ⟨(lift (𝟙 W) (𝟙 W)).left w, ?_⟩
    have e : lift (𝟙 W) (𝟙 W) ≫ dom k j = j ≫ lift (toUnit X ≫ η[G]) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [dom, GrpObj.comp_div, Hom.one_def]
    exact congrArg (fun f : W ⟶ G ⊗ X => f.left w) e
  identity := by
    intro T x u h
    have := monoOver k
    obtain ⟨h₁, h₂⟩ := step k j u _ _ h
    change _ = (1 : T ⟶ G) * _ at h₁
    rw [one_mul] at h₁
    rw [← Category.assoc, (cancel_mono k).mp h₁, h₂]
  associative := by
    intro T g h x u v w hu hv hw
    have := monoOver k
    have := monoOver j
    obtain ⟨hu₁, hu₂⟩ := step k j u _ _ hu
    obtain ⟨hv₁, hv₂⟩ := step k j v _ _ hv
    obtain ⟨hw₁, hw₂⟩ := step k j w _ _ hw
    rw [← Category.assoc] at hv₂
    change _ = (g * h) * _ at hw₁
    rw [← Category.assoc, ← Category.assoc w]
    apply congrArg (fun z => z ≫ j)
    apply (cancel_mono k).mp
    rw [hv₁, (cancel_mono j).mp hv₂, hu₁, hw₁, mul_assoc,
      (cancel_mono j).mp (hu₂.trans hw₂.symm)]


-- A birational map into X meets the chart in a complex point.
set_option maxHeartbeats 800000 in
lemma hits [IsOpenImmersion j.left] [Nonempty W.left] [IsProper X.hom]
    {Y : VarietyOver} (f : Y ⟶ X) (hf : Birational f) :
    ∃ (w : 𝟙_ VarietyOver ⟶ W) (y : 𝟙_ VarietyOver ⟶ Y), y ≫ f = w ≫ j := by
  obtain ⟨e, he⟩ := hf
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) X.hom
  have hne : (Set.range j.left ∩ (e.target : Set X.left)).Nonempty :=
    e.dense_target.inter_open_nonempty _ j.left.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  obtain ⟨x, ⟨hx, hx'⟩, hxc⟩ := nonempty_inter_closedPoints hne
    (j.left.isOpenEmbedding.isOpen_range.inter e.target.isOpen).isLocallyClosed
  let a : Base ⟶ X.left := pointOfClosedPoint X.hom x hxc
  have hax (z : Base) : a z = x := pointOfClosedPoint_apply _ _ _ _
  have h₁ : Set.range a ⊆ Set.range j.left := by
    rintro _ ⟨z, rfl⟩
    rwa [hax]
  have h₂ : Set.range a ⊆ Set.range e.target.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [hax]
  let b := IsOpenImmersion.lift j.left a h₁
  let c := IsOpenImmersion.lift e.target.ι a h₂ ≫ e.iso.inv ≫ e.source.ι
  have hb : b ≫ j.left = a := IsOpenImmersion.lift_fac _ _ _
  have hc : c ≫ f.left = a := by
    simp only [c, Category.assoc, he, Iso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
  have ha : a ≫ X.hom = 𝟙 Base := pointOfClosedPoint_comp _ _ _
  refine ⟨Over.homMk b ?_, Over.homMk c ?_, Over.OverMorphism.ext (hc.trans hb.symm)⟩
  · change b ≫ W.hom = 𝟙 _
    rw [← Over.w j, ← Category.assoc, hb, ha]
  · change c ≫ Y.hom = 𝟙 _
    rw [← Over.w f, ← Category.assoc, hc, ha]

-- An orbit map would extend the inverse rational chart to all of G.
set_option maxHeartbeats 1000000 in
lemma extension [IsOpenImmersion k.left] [IsOpenImmersion j.left]
    [Nonempty (W ⊗ W).left] [IrreducibleSpace (G ⊗ X).left] [IsDominant j.left]
    [Nonempty W.left] [IsProper X.hom]
    {Y : VarietyOver} [ModObj G Y] (f : Y ⟶ X) (hf : Birational f)
    (he : Equivariant (action k j) f) :
    ∃ r : G ⟶ X, k ≫ r = j := by
  obtain ⟨w, y, hy⟩ := hits j f hf
  let r := lift ((𝟙 G) / (toUnit G ≫ w ≫ k)) (toUnit G ≫ y) ≫ γ[G, Y] ≫ f
  let u := lift (𝟙 W) (toUnit W ≫ w)
  have hu : u ≫ dom k j =
      lift (k / (toUnit W ≫ w ≫ k)) ((toUnit W ≫ y) ≫ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [dom, u, GrpObj.comp_div, hy]
  have h := he (k / (toUnit W ≫ w ≫ k)) (toUnit W ≫ y) u hu
  change _ = u ≫ fst W W ≫ j at h
  refine ⟨r, ?_⟩
  unfold r
  rw [← Category.assoc, comp_lift]
  simpa [u, GrpObj.comp_div] using h

end Translation


namespace Compactify

open MvPolynomial HomogeneousLocalization

abbrev A := MvPolynomial (Option Bool) ℂ
abbrev P := MvPolynomial Bool ℂ
abbrev grading := homogeneousSubmodule (Option Bool) ℂ
local instance : GradedAlgebra grading := MvPolynomial.gradedAlgebra
abbrev z : A := X none
lemma hz : z ∈ grading 1 := isHomogeneous_X _ _

def constants : ℂ →+* grading 0 where
  toFun c := ⟨C c, isHomogeneous_C _ c⟩
  map_one' := Subtype.ext (map_one C)
  map_zero' := Subtype.ext (map_zero C)
  map_add' x y := Subtype.ext (map_add C x y)
  map_mul' x y := Subtype.ext (map_mul C x y)

lemma surj_constants : Function.Surjective constants := by
  rintro ⟨p, hp⟩
  change p ∈ homogeneousSubmodule (Option Bool) ℂ 0 at hp
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hp
  obtain ⟨c, hc⟩ := hp
  exact ⟨c, Subtype.ext hc⟩

def substZ : A →+* P := eval₂Hom C (fun i => Option.elim i 1 X)
lemma substZ_one : substZ z * 1 = 1 := by simp [substZ, z]

def dehom : Away grading z →+* P :=
  (Localization.awayLift substZ z (isUnit_iff_exists_inv.mpr ⟨1, substZ_one⟩)).comp
    (algebraMap (Away grading z) (Localization.Away z))

lemma dehom_mk (n : ℕ) (x : A) (hx : x ∈ grading (n • 1)) :
    dehom (Away.mk grading hz n x hx) = substZ x := by
  rw [dehom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.awayLift_mk, one_pow, mul_one]
  exact substZ_one

lemma dehom_const (c : ℂ) :
    dehom (fromZeroRingHom grading (.powers z) (constants c)) = C c := by
  have h : C c ∈ grading (0 • (1 : ℕ)) := by
    rw [zero_smul]
    exact isHomogeneous_C _ _
  have e : fromZeroRingHom grading (.powers z) (constants c) =
      Away.mk grading hz 0 (C c) h := by
    apply HomogeneousLocalization.val_injective (.powers z)
    rw [Away.val_mk]
    change Localization.mk (C c) (1 : Submonoid.powers z) = _
    congr 1
  rw [e, dehom_mk]
  simp [substZ]

lemma surj_dehom : Function.Surjective dehom := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨_, dehom_const c⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨p, rfl⟩ := hp
    have hi : X (some i) ∈ grading (1 • (1 : ℕ)) := by
      rw [one_smul]
      exact isHomogeneous_X _ _
    refine ⟨p * Away.mk grading hz 1 _ hi, ?_⟩
    rw [map_mul, dehom_mk]
    simp [substZ]

-- A dense open immersion into an integral proper scheme is obtained by
-- taking the scheme-theoretic image of an immersion into a proper scheme.
set_option maxHeartbeats 1000000 in
lemma closureChart {T : VarietyOver} [IsIntegral T.left]
    {Z : Scheme} (p : Z ⟶ Base) [IsProper p] (f : T.left ⟶ Z)
    [IsImmersion f] [QuasiCompact f] (h : f ≫ p = T.hom) :
    ∃ (X : VarietyOver) (j : T ⟶ X), IsIntegral X.left ∧ IsProper X.hom ∧
      IsOpenImmersion j.left ∧ IsDominant j.left := by
  let X : VarietyOver := Over.mk (f.imageι ≫ p)
  let j : T ⟶ X := Over.homMk f.toImage (by
    change f.toImage ≫ f.imageι ≫ p = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, h])
  have : IrreducibleSpace f.image :=
    { toNonempty := Nonempty.map f.toImage inferInstance
      isPreirreducible_univ := by
        rw [← f.toImage.denseRange.closure_eq, ← Set.image_univ]
        exact (PreirreducibleSpace.isPreirreducible_univ.image _
          f.toImage.continuous.continuousOn).closure }
  have : IsReduced f.image := by
    constructor
    intro U
    apply isReduced_of_injective (f.toImage.app U).hom
    exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
      (F := f.image.sheaf) f.toImage.c U (fun x _ => f.stalkFunctor_toImage_injective x)
  exact ⟨X, j, isIntegral_of_irreducibleSpace_of_isReduced f.image,
    inferInstanceAs (IsProper (f.imageι ≫ p)), inferInstanceAs (IsOpenImmersion f.toImage),
    inferInstanceAs (IsDominant f.toImage)⟩

abbrev plane : VarietyOver := Over.mk (𝔸(Bool; Base) ↘ Base)

set_option maxHeartbeats 1800000 in
lemma compactification :
    ∃ (X : VarietyOver) (j : plane ⟶ X), IsIntegral X.left ∧ IsProper X.hom ∧
      IsOpenImmersion j.left ∧ IsDominant j.left := by
  have : Algebra.FiniteType (grading 0) A := by
    have h : ((algebraMap (grading 0) A).comp constants).FiniteType := by
      change (algebraMap ℂ A).FiniteType
      rw [RingHom.finiteType_algebraMap]
      infer_instance
    exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType h)
  let p := Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom constants)) :=
    IsClosedImmersion.spec_of_surjective _ surj_constants
  have : IsProper p := by unfold p; infer_instance
  let e := AffineSpace.SpecIso Bool (CommRingCat.of ℂ)
  let f := e.hom ≫ Spec.map (CommRingCat.ofHom dehom) ≫ Proj.awayι grading z hz (by decide)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom dehom)) :=
    IsClosedImmersion.spec_of_surjective _ surj_dehom
  have : IsImmersion f := by unfold f; infer_instance
  have : QuasiSeparatedSpace (Proj grading) := by
    exact quasiSeparatedSpace_of_quasiSeparated p
  have : IsIntegral plane.left := inferInstanceAs (IsIntegral 𝔸(Bool; Base))
  apply closureChart (T := plane) p f
  apply (cancel_epi e.inv).mp
  dsimp only [f, p, plane, Over.mk_hom]
  rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, AffineSpace.SpecIso_inv_over]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact dehom_const c

end Compactify

namespace Plane

open Compactify

variable {T R : VarietyOver}

def vec (v : Bool → Γ(T.left, ⊤)) : T ⟶ plane :=
  Over.homMk (AffineSpace.homOfVector T.hom v) (AffineSpace.homOfVector_over _ _)

def coord (p : T ⟶ plane) (i : Bool) : Γ(T.left, ⊤) :=
  p.left.appTop (AffineSpace.coord Base i)

lemma ext {p q : T ⟶ plane} (h : ∀ i, coord p i = coord q i) : p = q :=
  Over.OverMorphism.ext (AffineSpace.hom_ext ((Over.w p).trans (Over.w q).symm) h)

lemma cv (v : Bool → Γ(T.left, ⊤)) (i) : coord (vec v) i = v i :=
  AffineSpace.homOfVector_appTop_coord _ _ _

lemma cc (f : R ⟶ T) (p : T ⟶ plane) (i) :
    coord (f ≫ p) i = f.left.appTop (coord p i) := rfl

def add (p q : T ⟶ plane) : T ⟶ plane := vec fun i => coord p i + coord q i
def neg (p : T ⟶ plane) : T ⟶ plane := vec fun i => -coord p i
def zeroPt (T : VarietyOver) : T ⟶ plane := vec fun _ => 0

lemma add_comp (f : R ⟶ T) (p q : T ⟶ plane) : f ≫ add p q = add (f ≫ p) (f ≫ q) := by
  apply ext
  intro i
  simp only [add, cc, cv, map_add]

lemma neg_comp (f : R ⟶ T) (p : T ⟶ plane) : f ≫ neg p = neg (f ≫ p) := by
  apply ext
  intro i
  simp only [neg, cc, cv, map_neg]

lemma zero_comp (f : R ⟶ T) : f ≫ zeroPt T = zeroPt R := by
  apply ext
  intro i
  simp only [zeroPt, cc, cv, map_zero]

set_option maxHeartbeats 1200000 in
abbrev groupPlane : GrpObj plane where
  one := zeroPt _
  mul := add (fst _ _) (snd _ _)
  inv := neg (𝟙 _)
  one_mul := by
    rw [add_comp, whiskerRight_fst, whiskerRight_snd, zero_comp, leftUnitor_hom]
    apply ext
    intro i
    rw [add, cv, zeroPt, cv, zero_add]
  mul_one := by
    rw [add_comp, whiskerLeft_fst, whiskerLeft_snd, zero_comp, rightUnitor_hom]
    apply ext
    intro i
    rw [add, cv, zeroPt, cv, add_zero]
  mul_assoc := by
    simp only [add_comp, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd, associator_hom_fst, associator_hom_snd_fst,
      associator_hom_snd_snd]
    apply ext
    intro i
    simp only [add, cv, add_assoc]
  left_inv := by
    rw [add_comp, lift_fst, lift_snd, zero_comp]
    apply ext
    intro i
    rw [add, cv, neg, cv, zeroPt, cv, neg_add_cancel]
  right_inv := by
    rw [add_comp, lift_fst, lift_snd, zero_comp]
    apply ext
    intro i
    rw [add, cv, neg, cv, zeroPt, cv, add_neg_cancel]

-- A birational self-map that contracts a line.
def contract : plane ⟶ plane :=
  vec fun i => if i then coord (𝟙 plane) false * coord (𝟙 plane) true
    else coord (𝟙 plane) false

lemma cx (p : T ⟶ plane) : coord (p ≫ contract) false = coord p false := by
  rw [contract, cc, cv]
  exact (cc p (𝟙 plane) false).symm.trans (by rw [Category.comp_id])

lemma cy (p : T ⟶ plane) :
    coord (p ≫ contract) true = coord p false * coord p true := by
  rw [contract, cc, cv, if_pos rfl, map_mul, ← cc, ← cc, Category.comp_id]

lemma nonmono : ¬ Mono contract := by
  intro h
  let a : 𝟙_ VarietyOver ⟶ plane := zeroPt _
  let b : 𝟙_ VarietyOver ⟶ plane := vec fun i => if i then 1 else 0
  have e : a ≫ contract = b ≫ contract := by
    apply ext
    intro i
    cases i <;> simp [cx, cy, a, b, zeroPt, cv]
  have bad := congrArg (fun p => coord p true) ((cancel_mono contract).mp e)
  have : Nontrivial Γ((𝟙_ VarietyOver).left, ⊤) :=
    inferInstanceAs (Nontrivial Γ(Base, ⊤))
  simp [a, b, zeroPt, cv] at bad

def U : plane.left.Opens := plane.left.basicOpen (AffineSpace.coord Base false)
abbrev W : VarietyOver := Over.mk (U.ι ≫ plane.hom)
def inc : W ⟶ plane := Over.homMk U.ι rfl

lemma unitX : IsUnit (coord inc false) := by
  change IsUnit (U.ι.appTop (AffineSpace.coord Base false))
  rw [Scheme.Opens.ι_appTop]
  have aux (V : plane.left.Opens) (h : V = U) :
      IsUnit (plane.left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (AffineSpace.coord Base false)) := by
    subst V
    exact plane.left.toRingedSpace.isUnit_res_basicOpen (AffineSpace.coord Base false)
  exact aux _ U.ι_image_top

lemma liftU (p : T ⟶ plane) (h : IsUnit (coord p false)) : ∃ r : T ⟶ W, r ≫ inc = p := by
  have he : p.left ⁻¹ᵁ U = ⊤ := by
    rw [U, Scheme.preimage_basicOpen_top]
    exact Scheme.basicOpen_of_isUnit _ h
  have hs : Set.range p.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change z ∈ p.left ⁻¹ᵁ U
    rw [he]
    trivial
  let r := IsOpenImmersion.lift U.ι p.left hs
  have hr : r ≫ U.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk r ?_, Over.OverMorphism.ext hr⟩
  change r ≫ U.ι ≫ plane.hom = _
  rw [← Category.assoc, hr, Over.w]

lemma hasPoint : Nonempty (𝟙_ VarietyOver ⟶ W) := by
  let p : 𝟙_ VarietyOver ⟶ plane := vec fun _ => 1
  obtain ⟨r, _⟩ := liftU p (by unfold p; rw [cv]; exact isUnit_one)
  exact ⟨r⟩


lemma cancel_on_U (p q : T ⟶ plane) (hp : IsUnit (coord p false))
    (h : p ≫ contract = q ≫ contract) : p = q := by
  have hx := congrArg (fun a => coord a false) h
  have hy := congrArg (fun a => coord a true) h
  simp only [cx] at hx
  simp only [cy, ← hx] at hy
  apply ext
  intro i
  cases i
  · exact hx
  · exact hp.mul_right_inj.mp hy

set_option maxHeartbeats 1000000 in
lemma open_contract : IsOpenImmersion (inc ≫ contract).left := by
  have o : IsOpenImmersion inc.left := inferInstanceAs (IsOpenImmersion U.ι)
  have := Translation.monoOver inc
  obtain ⟨r, hr⟩ := liftU (inc ≫ contract) (by rw [cx]; exact unitX)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp unitX
  let p : W ⟶ plane := vec fun i => if i then v * coord inc true else coord inc false
  have hp : coord p false = coord inc false := by simp [p, cv]
  have ep : p ≫ contract = inc := by
    apply ext
    intro i
    cases i
    · rw [cx, hp]
    · have ht : coord p true = v * coord inc true := by simp [p, cv]
      rw [cy, hp, ht, ← mul_assoc, hv, one_mul]
  obtain ⟨s, hs⟩ := liftU p (by rw [hp]; exact unitX)
  have es : s ≫ r = 𝟙 W := by
    apply (cancel_mono inc).mp
    rw [Category.assoc, hr, ← Category.assoc, hs, ep, Category.id_comp]
  have er : r ≫ s = 𝟙 W := by
    apply (cancel_mono inc).mp
    rw [Category.assoc, hs, Category.id_comp]
    symm
    apply cancel_on_U _ _ unitX
    rw [Category.assoc, ep, hr]
  have : IsIso r := ⟨⟨s, er, es⟩⟩
  have : IsIso r.left := inferInstanceAs (IsIso ((Over.forget Base).map r))
  rw [← hr, Over.comp_left]
  infer_instance

end Plane

open Plane Compactify Translation

set_option maxHeartbeats 2500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327215.main) := by
  intro h
  let _ : GrpObj plane := groupPlane
  have ip : IsIntegral plane.left := inferInstanceAs (IsIntegral 𝔸(Bool; Base))
  have ha : IsAffine plane.left := inferInstanceAs (IsAffine 𝔸(Bool; Base))
  have hr : IsReduced plane.left := inferInstanceAs (IsReduced 𝔸(Bool; Base))
  have hf : LocallyOfFiniteType plane.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝔸(Bool; Base) ↘ Base))
  obtain ⟨X, j, hx, hp, hj, _⟩ := compactification
  have hn : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hgi : GeometricallyIntegral plane.hom :=
    inferInstanceAs (GeometricallyIntegral (𝔸(Bool; Base) ↘ Base))
  have hi : IsIntegral (plane ⊗ X).left := by
    rw [Over.tensorObj_left]
    infer_instance
  have oi : IsOpenImmersion inc.left := inferInstanceAs (IsOpenImmersion U.ι)
  have ok := open_contract
  have oj : IsOpenImmersion (inc ≫ j).left := by rw [Over.comp_left]; infer_instance
  obtain ⟨w⟩ := hasPoint
  let x : (𝟙_ VarietyOver).left := IsLocalRing.closedPoint ℂ
  have nw : Nonempty W.left := ⟨w.left x⟩
  have nww : Nonempty (W ⊗ W).left := ⟨(lift w w).left x⟩
  have di : IsDominant inc.left := dense_open inc
  have dj : IsDominant (inc ≫ j).left := dense_open _
  obtain ⟨Y, m, f, _, _, _, _, hb, he⟩ :=
    h plane X ha hf hr hx hp (action (inc ≫ contract) (inc ≫ j))
  obtain ⟨r, e⟩ := extension (inc ≫ contract) (inc ≫ j) f hb he
  have eq : contract ≫ r = j := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated (f := (contract ≫ r).left) (g := j.left)
      X.hom ((Over.w _).trans (Over.w _).symm) inc.left
    rw [Category.assoc] at e
    exact congrArg (fun z => z.left) e
  have := monoOver j
  exact nonmono (mono_of_mono_fac eq)

end
