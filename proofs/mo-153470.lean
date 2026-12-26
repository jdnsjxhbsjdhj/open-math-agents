import OMAStatements.S_mo_153470
import Mathlib

namespace Aux153470
open CategoryTheory
open OMA.S_mo_153470

universe w u v u' v' u'' v''

section trunc
variable {k : Type w} [CommRing k] (B : DGCat.{w, u, v} k)

theorem d_id (X : B.Obj) (m : ℤ) : B.d 0 m (B.id X) = 0 := by
  by_cases hm : (0 : ℤ) + 1 = m
  · subst hm
    have h := B.leibniz (add_zero 0) (by norm_num) (by norm_num) (B.id X) (B.id X)
    rw [B.id_comp, B.id_comp (n := 0 + 1)] at h
    have h2 : B.comp (X := X) (Y := X) (Z := X) (show (0 : ℤ) + 1 + 0 = 0 + 1 by norm_num) (B.d 0 (0 + 1) (B.id X)) (B.id X) = B.d 0 (0 + 1) (B.id X) := B.comp_id _
    rw [h2, Int.negOnePow_zero, one_smul] at h
    exact (left_eq_add.1 h)
  · exact B.d_shape _ _ _ hm

theorem d_eq_zero {X Y : B.Obj} {n : ℤ} {z : B.Hom X Y n} (hz : z ∈ B.cocycles X Y n) (m : ℤ) : B.d n m z = 0 := by
  by_cases hm : n + 1 = m
  · subst hm; exact hz
  · exact B.d_shape _ _ _ hm

theorem comp_cocycle {X Y Z : B.Obj} {a b c : ℤ} (h : a + b = c) {f : B.Hom X Y a} {g : B.Hom Y Z b} (hf : f ∈ B.cocycles X Y a)
    (hg : g ∈ B.cocycles Y Z b) : B.comp h f g ∈ B.cocycles X Z c := by
  have h1 : B.d a (a + 1) f = 0 := hf
  have h2 : B.d b (b + 1) g = 0 := hg
  change B.d c (c + 1) _ = 0
  rw [B.leibniz h (by omega) (by omega), h1, h2, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- the canonical truncation in degrees at most 0 -/
def tr (X Y : B.Obj) (n : ℤ) : Submodule k (B.Hom X Y n) where
  carrier := {z | (0 < n → z = 0) ∧ (n = 0 → z ∈ B.cocycles X Y n)}
  zero_mem' := ⟨fun _ => rfl, fun _ => zero_mem _⟩
  add_mem' := fun {x y} hx hy => ⟨fun h => by rw [hx.1 h, hy.1 h, add_zero], fun h => add_mem (hx.2 h) (hy.2 h)⟩
  smul_mem' := fun c {x} hx => ⟨fun h => by rw [hx.1 h, smul_zero], fun h => Submodule.smul_mem _ c (hx.2 h)⟩

theorem d_mem {X Y : B.Obj} (n m : ℤ) (z : B.Hom X Y n) (hz : z ∈ tr B X Y n) : B.d n m z ∈ tr B X Y m := by
  refine ⟨fun hm => ?_, fun _ => B.d_d _ _ _ _⟩
  by_cases h : n + 1 = m
  · rcases (show 0 < n ∨ n = 0 by omega) with h0 | h0
    · rw [hz.1 h0, map_zero]
    · exact d_eq_zero B (hz.2 h0) m
  · exact B.d_shape _ _ _ h

theorem comp_mem {X Y Z : B.Obj} {a b c : ℤ} (h : a + b = c) (f : B.Hom X Y a) (g : B.Hom Y Z b) (hf : f ∈ tr B X Y a) (hg : g ∈ tr B Y Z b) :
    B.comp h f g ∈ tr B X Z c := by
  by_cases ha : 0 < a
  · rw [hf.1 ha, map_zero, LinearMap.zero_apply]; exact zero_mem _
  by_cases hb : 0 < b
  · rw [hg.1 hb, map_zero]; exact zero_mem _
  exact ⟨fun hc => by omega, fun hc => comp_cocycle B h (hf.2 (by omega)) (hg.2 (by omega))⟩

abbrev tau : DGCat.{w, u, v} k where
  Obj := B.Obj
  Hom X Y n := tr B X Y n
  d n m := ((B.d n m).comp (tr B _ _ n).subtype).codRestrict _ fun z => d_mem B n m z.1 z.2
  comp {X Y Z a b c} h := LinearMap.mk₂ k (fun f g => ⟨B.comp h f.1 g.1, comp_mem B h _ _ f.2 g.2⟩)
    (fun f f' g => Subtype.ext (by simp)) (fun c f g => Subtype.ext (by simp))
    (fun f g g' => Subtype.ext (by simp)) (fun c f g => Subtype.ext (by simp))
  id X := ⟨B.id X, fun h => absurd h (lt_irrefl _), fun _ => d_id B X _⟩
  d_shape n m f h := Subtype.ext (B.d_shape n m f.1 h)
  d_d n m p f := Subtype.ext (B.d_d n m p f.1)
  assoc h₁ h₂ h₃ h₄ f g e := Subtype.ext (B.assoc h₁ h₂ h₃ h₄ f.1 g.1 e.1)
  id_comp f := Subtype.ext (B.id_comp f.1)
  comp_id f := Subtype.ext (B.comp_id f.1)
  leibniz h h₁ h₂ f g := Subtype.ext (B.leibniz h h₁ h₂ f.1 g.1)

def tauInc : DGFunctor (tau B) B where
  obj X := X
  map n := (tr B _ _ n).subtype
  map_d _ _ _ := rfl
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem hequiv_refl (X : B.Obj) : B.HEquiv X X :=
  ⟨B.id X, B.id X, d_id B X _, d_id B X _, ⟨0, by rw [map_zero, B.id_comp, sub_self]⟩, ⟨0, by rw [map_zero, B.id_comp, sub_self]⟩⟩

theorem tau_cocycle {X Y : B.Obj} {n : ℤ} (z : tr B X Y n) : z ∈ (tau B).cocycles X Y n ↔ z.1 ∈ B.cocycles X Y n :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem tau_boundary {X Y : B.Obj} {n : ℤ} (z : tr B X Y n) (h : B.IsBoundary z.1) : (tau B).IsBoundary (X := X) (Y := Y) z := by
  obtain ⟨y, hy⟩ := h
  by_cases hn : 0 < n
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Subtype.ext (z.2.1 hn).symm
  · exact ⟨⟨y, fun h => by omega, fun h => by omega⟩, Subtype.ext hy⟩

/-- acyclicity of the complexes of morphisms outside degree 0 -/
def Conc : Prop := ∀ (X Y : B.Obj) (n : ℤ), n ≠ 0 → ∀ z ∈ B.cocycles X Y n, B.IsBoundary z

theorem tauInc_qe (h : Conc B) : (tauInc B).IsQuasiEquivalence := by
  refine ⟨fun X Y n z _ hb => tau_boundary B z hb, fun X Y n z hz => ?_, fun Y => ⟨Y, hequiv_refl B Y⟩⟩
  by_cases hn : 0 < n
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, zero_sub]
    exact h X Y n (by omega) _ (neg_mem hz)
  · refine ⟨⟨z, fun h => absurd h hn, fun _ => hz⟩, (tau_cocycle B _).2 hz, ⟨0, ?_⟩⟩
    rw [map_zero]
    exact (sub_self z).symm
end trunc

section graded
variable (k : Type w) [CommRing k] {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor T n).Linear k] (S : ObjectProperty T)

/-- the graded category of the objects in S -/
noncomputable abbrev gr : DGCat.{w, u, v} k where
  Obj := {X : T // S X}
  Hom X Y n := X.1 ⟶ Y.1⟦n⟧
  d _ _ := 0
  comp {X Y Z a b c} h := LinearMap.mk₂ k (fun (f : ShiftedHom X.1 Y.1 a) (g : ShiftedHom Y.1 Z.1 b) => f.comp g ((add_comm b a).trans h))
    (fun f f' g => ShiftedHom.add_comp _ _ _ _) (fun c f g => by simp [ShiftedHom.comp])
    (fun f g g' => ShiftedHom.comp_add _ _ _ _) (fun c f g => by simp [ShiftedHom.comp])
  id X := ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X.1)
  d_shape _ _ _ _ := rfl
  d_d _ _ _ _ := rfl
  assoc {X Y Z U a b c ab bc abc} h₁ h₂ h₃ h₄ f g e := ShiftedHom.comp_assoc (X := X.1) (Y := Y.1) (Z := Z.1) (T := U.1) f g e _ _ (by omega)
  id_comp f := ShiftedHom.mk₀_id_comp _ rfl _
  comp_id f := ShiftedHom.comp_mk₀_id _ _ rfl
  leibniz {X Y Z a b c} h h₁ h₂ f g := by
    simp

variable {k S} {P : ObjectProperty T} (E : Enhancement.{w, u, v, u', v'} k P)

theorem conc_full (hv : ∀ (X Y : T) (n : ℤ), S X → S Y → n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) : Conc (E.B.full fun X => S (E.obj X)) :=
  fun X Y n hn z hz => (E.map_eq_zero_iff X.1 Y.1 n ⟨z, hz⟩).1 (hv _ _ n X.2 Y.2 hn _)

noncomputable def toGrMap (X Y : (E.B.full fun X => S (E.obj X)).Obj) (n : ℤ) :
    tr (E.B.full fun X => S (E.obj X)) X Y n →ₗ[k] (E.obj X.1 ⟶ (E.obj Y.1)⟦n⟧) :=
  if h : n = 0 then (E.map X.1 Y.1 n).comp ((tr (E.B.full fun X => S (E.obj X)) X Y n).subtype.codRestrict (E.B.cocycles X.1 Y.1 n) fun z => z.2.2 h) else 0

theorem toGrMap_zero (X Y : (E.B.full fun X => S (E.obj X)).Obj) (z : tr (E.B.full fun X => S (E.obj X)) X Y 0) :
    toGrMap E X Y 0 z = E.map X.1 Y.1 0 ⟨z.1, z.2.2 rfl⟩ := by
  rw [toGrMap, dif_pos rfl]; rfl

noncomputable def toGr (hv : ∀ (X Y : T) (n : ℤ), S X → S Y → n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) :
    DGFunctor (tau (E.B.full fun X => S (E.obj X))) (gr k S) where
  obj X := ⟨E.obj X.1, X.2⟩
  map {X Y} n := toGrMap E X Y n
  map_d {X Y} n m f := by
    change toGrMap E X Y m _ = 0
    by_cases hm : m = 0
    · subst hm
      refine (toGrMap_zero E X Y _).trans ?_
      rw [E.map_eq_zero_iff]
      by_cases hn : n + 1 = 0
      · obtain rfl : n = 0 - 1 := by omega
        exact ⟨f.1, rfl⟩
      · exact ⟨0, (map_zero _).trans (E.B.d_shape n 0 f.1 hn).symm⟩
    · exact hv _ _ m X.2 Y.2 hm _
  map_id X := (toGrMap_zero E X X _).trans (E.map_id X.1 _)
  map_comp {X Y Z a b c} h f g := by
    by_cases hc : c = 0
    · by_cases ha : a = 0
      · obtain rfl : b = 0 := by omega
        subst ha hc
        refine (toGrMap_zero E X Z _).trans ?_
        refine (E.map_comp h ⟨f.1, f.2.2 rfl⟩ ⟨g.1, g.2.2 rfl⟩ _).trans ?_
        change _ = ShiftedHom.comp (toGrMap E X Y 0 f) (toGrMap E Y Z 0 g) _
        rw [toGrMap_zero, toGrMap_zero]
      · have : f = 0 ∨ g = 0 := by
          rcases (show 0 < a ∨ 0 < b by omega) with h1 | h1
          · exact Or.inl (Subtype.ext (f.2.1 h1))
          · exact Or.inr (Subtype.ext (g.2.1 h1))
        rcases this with rfl | rfl
        · simp only [map_zero, LinearMap.zero_apply]
        · simp only [map_zero]
    · exact (hv _ _ c X.2 Z.2 hc _).trans (hv _ _ c X.2 Z.2 hc _).symm

theorem toGr_qe [S.IsClosedUnderIsomorphisms] (hSP : S ≤ P) (hv : ∀ (X Y : T) (n : ℤ), S X → S Y → n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) :
    (toGr E hv).IsQuasiEquivalence := by
  refine ⟨fun X Y n z hz hb => ?_, fun X Y n z _ => ?_, fun Y => ?_⟩
  · apply tau_boundary
    by_cases hn : n = 0
    · subst hn
      obtain ⟨y, hy⟩ := hb
      have h1 : toGrMap E X Y 0 z = 0 := hy.symm
      rw [toGrMap_zero, E.map_eq_zero_iff] at h1
      exact h1
    · exact conc_full E hv X Y n hn _ ((tau_cocycle _ z).1 hz)
  · by_cases hn : n = 0
    · subst hn
      obtain ⟨y, hy⟩ := E.map_surjective X.1 Y.1 0 z
      refine ⟨⟨y.1, fun h => absurd h (lt_irrefl _), fun _ => y.2⟩, (tau_cocycle _ _).2 y.2, ⟨0, ?_⟩⟩
      rw [map_zero]
      refine (sub_eq_zero.2 ?_).symm
      exact (toGrMap_zero E X Y _).trans hy
    · refine ⟨0, zero_mem _, ⟨0, ?_⟩⟩
      exact (hv _ _ n X.2 Y.2 hn _).trans (hv _ _ n X.2 Y.2 hn _).symm
  · obtain ⟨X, ⟨i⟩⟩ := E.essSurj Y.1 (hSP _ Y.2)
    refine ⟨⟨X, S.prop_of_iso i.symm Y.2⟩, ShiftedHom.mk₀ (0 : ℤ) rfl i.hom, ShiftedHom.mk₀ (0 : ℤ) rfl i.inv, rfl, rfl, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [map_zero]
      refine (sub_eq_zero.2 ?_).symm
      refine (ShiftedHom.mk₀_comp_mk₀ i.hom i.inv _ rfl rfl).trans ?_
      rw [i.hom_inv_id] <;> rfl
    · rw [map_zero]
      refine (sub_eq_zero.2 ?_).symm
      refine (ShiftedHom.mk₀_comp_mk₀ i.inv i.hom _ rfl rfl).trans ?_
      rw [i.inv_hom_id] <;> rfl

theorem agree [S.IsClosedUnderIsomorphisms] (E₁ : Enhancement.{w, u, v, u', v'} k P) (E₂ : Enhancement.{w, u, v, u'', v''} k P) (hSP : S ≤ P)
    (hv : ∀ (X Y : T) (n : ℤ), S X → S Y → n ≠ 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) : AgreeOn E₁ E₂ S :=
  ⟨_, _, _, tauInc _, toGr E₁ hv, toGr E₂ hv, tauInc _, tauInc_qe _ (conc_full E₁ hv), toGr_qe E₁ hSP hv, toGr_qe E₂ hSP hv, tauInc_qe _ (conc_full E₂ hv)⟩
end graded

section
open CochainComplex HomComplex


section derived
variable (k : Type w) [CommRing k] {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [Linear k 𝒜]

/-- the dg category of complexes -/
noncomputable abbrev cpx : DGCat.{w, max u v, v} k where
  Obj := CochainComplex 𝒜 ℤ
  Hom K L n := Cochain K L n
  d {K L} n m := δ_hom k K L n m
  comp {K L M a b c} h := LinearMap.mk₂ k (fun f g => Cochain.comp f g h)
    (fun _ _ _ => Cochain.add_comp _ _ _ _) (fun _ _ _ => Cochain.smul_comp _ _ _ _)
    (fun _ _ _ => Cochain.comp_add _ _ _ _) (fun _ _ _ => Cochain.comp_smul _ _ _ _)
  id K := Cochain.ofHom (𝟙 K)
  d_shape n m f h := δ_shape n m h f
  d_d n m p f := δ_δ n m p f
  assoc h₁ h₂ h₃ h₄ f g e := Cochain.comp_assoc f g e h₁ h₂ (by omega)
  id_comp f := Cochain.id_comp f
  comp_id f := Cochain.comp_id f
  leibniz h h₁ h₂ f g := δ_comp f g h _ _ _ rfl rfl rfl

variable [HasDerivedCategory.{v'} 𝒜] (P : ObjectProperty (DerivedCategory 𝒜))

/-- the class of complexes in the enhancement -/
def inj (K : CochainComplex 𝒜 ℤ) : Prop := K.IsKInjective ∧ P (DerivedCategory.Q.obj K)

variable {k}
/-- a closed cochain as a cocycle -/
def toC {K L : CochainComplex 𝒜 ℤ} {n : ℤ} (z : (cpx k (𝒜 := 𝒜)).cocycles K L n) : Cocycle K L n := Cocycle.mk z.1 _ rfl z.2

noncomputable def mor {K L : CochainComplex 𝒜 ℤ} {n : ℤ} (z : Cocycle K L n) : ShiftedHom K L n := Cocycle.equivHomShift.symm z

theorem mor_f {K L : CochainComplex 𝒜 ℤ} {n : ℤ} (z : Cocycle K L n) (p : ℤ) :
    (mor z).f p = z.1.v p (p + n) rfl ≫ (L.shiftFunctorObjXIso n p (p + n) rfl).inv := by
  rw [← Cochain.rightShift_v z.1 n 0 (zero_add n) p p (add_zero p) (p + n) rfl]
  simp [mor, Cocycle.equivHomShift]
  rfl

theorem mor_smul {K L : CochainComplex 𝒜 ℤ} {n : ℤ} (c : k) (z : Cocycle K L n) : mor (c • z) = c • mor z := by
  ext p
  rw [HomologicalComplex.smul_f_apply, mor_f, mor_f, Cocycle.coe_smul, Cochain.smul_v, Linear.smul_comp]

theorem mor_comp {K L M : CochainComplex 𝒜 ℤ} {a b c : ℤ} (h : a + b = c) (f : Cocycle K L a) (g : Cocycle L M b)
    (hc : δ c (c + 1) (f.1.comp g.1 h) = 0) :
    mor (Cocycle.mk (f.1.comp g.1 h) _ rfl hc) = ShiftedHom.comp (mor f) (mor g) ((add_comm b a).trans h) := by
  ext p
  rw [mor_f, ShiftedHom.comp, HomologicalComplex.comp_f, HomologicalComplex.comp_f, mor_f]
  have h1 : (((mor g)⟦a⟧').f p) = (mor g).f (p + a) := rfl
  rw [h1, mor_f, CochainComplex.shiftFunctorAdd'_inv_app_f']
  change (f.1.comp g.1 h).v p (p + c) _ ≫ _ = _
  rw [Cochain.comp_v _ _ h p (p + a) (p + c) rfl (by omega)]
  subst h
  refine Eq.trans (Category.comp_id _) ?_
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (Category.comp_id (f.1.v p (p + a) rfl)).symm
    (congrArg (· ≫ (M.XIsoOfEq (show p + a + b = p + (a + b) by ring)).hom) (Category.comp_id (g.1.v (p + a) (p + a + b) rfl)).symm))
  exact congrArg (fun t => f.1.v p (p + a) rfl ≫ t) (Cochain.v_comp_XIsoOfEq_hom g.1 (p + a) (p + a + b) (p + (a + b)) rfl (by ring)).symm

noncomputable def Qm {K L : CochainComplex 𝒜 ℤ} {n : ℤ} (z : Cocycle K L n) : DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj L)⟦n⟧ :=
  ShiftedHom.map (mor z) DerivedCategory.Q

theorem Q_zero_iff {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective] (f : K ⟶ L) :
    DerivedCategory.Q.map f = 0 ↔ (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map f = 0 := by
  have h1 := (DerivedCategory.quotientCompQhIso 𝒜).hom.naturality f
  have h2 := CochainComplex.IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj K) L
  constructor
  · intro h
    apply h2.1
    rw [Functor.map_zero]
    rw [h, Limits.comp_zero] at h1
    exact (cancel_mono ((DerivedCategory.quotientCompQhIso 𝒜).hom.app L)).1 (h1.trans Limits.zero_comp.symm)
  · intro h
    rw [Functor.comp_map, h, Functor.map_zero, Limits.zero_comp] at h1
    exact (cancel_epi ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K)).1 (h1.symm.trans Limits.comp_zero.symm)

theorem Q_surj {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective] (g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ f : K ⟶ L, DerivedCategory.Q.map f = g := by
  have h2 := CochainComplex.IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj K) L
  obtain ⟨f', hf'⟩ := h2.2 ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K ≫ g ≫ (DerivedCategory.quotientCompQhIso 𝒜).inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map_surjective f'
  refine ⟨f, ?_⟩
  have h1 := (DerivedCategory.quotientCompQhIso 𝒜).hom.naturality f
  rw [Functor.comp_map, hf'] at h1
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K)).1
  rw [← h1]
  simp

theorem Qm_zero_iff {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective] {n : ℤ} (z : Cocycle K L n) :
    Qm z = 0 ↔ ∃ y : Cochain K L (n - 1), δ (n - 1) n y = z.1 := by
  have h1 : Qm z = 0 ↔ DerivedCategory.Q.map (mor z) = 0 := by
    rw [Qm, ShiftedHom.map]
    constructor
    · intro h
      exact (cancel_mono ((DerivedCategory.Q.commShiftIso n).hom.app L)).1 (h.trans Limits.zero_comp.symm)
    · intro h; rw [h, Limits.zero_comp]
  rw [h1]
  refine (Q_zero_iff _).trans ?_
  exact (CohomologyClass.toHom_mk_eq_zero_iff z).trans (mem_coboundaries_iff z (n - 1) (by omega))

theorem Qm_surj {K L : CochainComplex 𝒜 ℤ} [L.IsKInjective] {n : ℤ} (g : DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj L)⟦n⟧) :
    ∃ z : Cocycle K L n, Qm z = g := by
  obtain ⟨f, hf⟩ := Q_surj (K := K) (L := L⟦n⟧) (g ≫ (DerivedCategory.Q.commShiftIso n).inv.app L)
  refine ⟨Cocycle.equivHomShift f, ?_⟩
  rw [Qm, ShiftedHom.map, mor, AddEquiv.symm_apply_apply, hf, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

theorem mor_id (K : CochainComplex 𝒜 ℤ) (hc) : mor (Cocycle.mk (Cochain.ofHom (𝟙 K)) (0 + 1) rfl hc) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 K) := by
  ext p
  rw [mor_f, ShiftedHom.mk₀, Category.id_comp]
  change (Cochain.ofHom (𝟙 K)).v p (p + 0) _ ≫ _ = _
  simp [Cochain.ofHom, Cochain.ofHoms, CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]
  exact Category.comp_id _

theorem cone_mem {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (hK : inj P K) (hL : inj P L) :
    inj P (mappingCone f) := by
  constructor
  · have hK' := hK.1
    have hL' := hL.1
    rw [isKInjective_iff_rightOrthogonal] at hK' hL' ⊢
    exact ((HomotopyCategory.subcategoryAcyclic 𝒜).rightOrthogonal).ext_of_isTriangulatedClosed₃ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f) hK' hL'
  · exact P.ext_of_isTriangulatedClosed₃ _ (DerivedCategory.mappingCone_triangle_distinguished f) hK.2 hL.2

theorem shift_mem {K : CochainComplex 𝒜 ℤ} (n : ℤ) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (hK : inj P K) : inj P (K⟦n⟧) := by
  have := hK.1
  exact ⟨inferInstance, P.prop_of_iso ((DerivedCategory.Q.commShiftIso n).app K).symm (P.le_shift n _ hK.2)⟩

theorem pre [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : ((cpx k (𝒜 := 𝒜)).full (inj P)).IsPretriangulated := by
  constructor
  · rintro ⟨K, hK⟩ n
    let u : Cochain K (K⟦-n⟧) n := (Cochain.ofHom (𝟙 K)).rightShift (-n) n (by omega)
    let v : Cochain (K⟦-n⟧) K (-n) := (Cochain.ofHom (𝟙 (K⟦-n⟧))).rightUnshift (-n) (by omega)
    refine ⟨⟨K⟦-n⟧, shift_mem P (-n) hK⟩, u, v, ?_, ?_, ?_, ?_⟩
    · change δ n (n + 1) u = 0
      rw [Cochain.δ_rightShift _ (-n) n (n + 1) (by omega) 1 (by omega), δ_ofHom, Cochain.rightShift_zero, smul_zero]
    · change δ (-n) (-n + 1) v = 0
      rw [Cochain.δ_rightUnshift _ (-n) (by omega) (-n + 1) 1 (by omega), δ_ofHom, Cochain.rightUnshift_zero, smul_zero]
    · change u.comp v (add_neg_cancel n) = Cochain.ofHom (𝟙 K)
      ext p
      rw [Cochain.comp_v _ _ _ p (p + n) p rfl (by omega), Cochain.rightShift_v _ _ _ _ p (p + n) rfl p (by omega),
        Cochain.rightUnshift_v _ _ _ (p + n) p (by omega) (p + n) (by omega)]
      simp
    · change v.comp u (neg_add_cancel n) = Cochain.ofHom (𝟙 _)
      ext p
      rw [Cochain.comp_v _ _ _ p (p + -n) p rfl (by omega), Cochain.rightShift_v _ _ _ _ (p + -n) p (by omega) (p + -n) (by omega),
        Cochain.rightUnshift_v _ _ _ p (p + -n) rfl p (by omega)]
      simp
      exact (Category.id_comp _).trans (Category.id_comp _)
  · rintro ⟨K, hK⟩ ⟨L, hL⟩ f hf
    obtain ⟨φ, hφ⟩ := (Cocycle.equivHom K L).surjective (Cocycle.mk f _ rfl hf)
    have hφ' : Cochain.ofHom φ = f := congrArg Subtype.val hφ
    refine ⟨⟨mappingCone φ, cone_mem P φ hK hL⟩, mappingCone.inl φ, Cochain.ofHom (mappingCone.inr φ), (mappingCone.fst φ).1,
      mappingCone.snd φ, δ_ofHom _, (mappingCone.fst φ).δ_eq_zero _, ?_, mappingCone.inl_fst φ, mappingCone.inr_snd φ, mappingCone.inl_snd φ,
      mappingCone.inr_fst φ, mappingCone.id φ⟩
    change δ (-1) 0 (mappingCone.inl φ) = Cochain.comp f (Cochain.ofHom (mappingCone.inr φ)) (add_zero 0)
    rw [mappingCone.δ_inl, Cochain.ofHom_comp, hφ']

variable (k) in
noncomputable def enhOf (hP : ∀ Y, P Y → ∃ K : CochainComplex 𝒜 ℤ, inj P K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Y)) :
    Enhancement.{w, max u v, v', max u v, v} k P where
  B := (cpx k (𝒜 := 𝒜)).full (inj P)
  obj K := DerivedCategory.Q.obj K.1
  prop K := K.2.2
  map K L n :=
    { toFun := fun z => Qm (toC (k := k) (K := K.1) (L := L.1) z)
      map_add' := fun x y => by
        have : toC (k := k) (K := K.1) (L := L.1) (x + y) = toC (k := k) (K := K.1) (L := L.1) x + toC (k := k) (K := K.1) (L := L.1) y := rfl
        rw [this, Qm, mor, map_add, ShiftedHom.map_add]
        rfl
      map_smul' := fun c x => by
        have : toC (k := k) (K := K.1) (L := L.1) (c • x) = c • toC (k := k) (K := K.1) (L := L.1) x := rfl
        rw [this, Qm, mor_smul, ShiftedHom.map, Functor.map_smul, Linear.smul_comp]
        rfl }
  map_surjective K L n g := by
    have := L.2.1
    obtain ⟨z, hz⟩ := Qm_surj (K := K.1) (L := L.1) g
    exact ⟨⟨z.1, z.δ_eq_zero _⟩, hz⟩
  map_eq_zero_iff K L n z := by
    have := L.2.1
    exact Qm_zero_iff _
  map_id K h := by
    refine (congrArg (fun f => ShiftedHom.map f DerivedCategory.Q) (mor_id K.1 h)).trans ?_
    rw [ShiftedHom.map_mk₀, CategoryTheory.Functor.map_id]
  map_comp h f g hfg := by
    refine (congrArg (fun f => ShiftedHom.map f DerivedCategory.Q) (mor_comp h (toC (k := k) f) (toC (k := k) g) hfg)).trans ?_
    exact ShiftedHom.map_comp _ _ _ _
  essSurj Y hY := by
    obtain ⟨K, hK, i⟩ := hP Y hY
    exact ⟨⟨K, hK⟩, i⟩

theorem proj_vanish (A A' : 𝒜) [Projective A] (n : ℤ) (hn : n ≠ 0)
    (f : (DerivedCategory.singleFunctor 𝒜 0).obj A ⟶ ((DerivedCategory.singleFunctor 𝒜 0).obj A')⟦n⟧) : f = 0 := by
  let K := (CochainComplex.singleFunctor 𝒜 0).obj A
  let L := (CochainComplex.singleFunctor 𝒜 0).obj A'
  have hKX : ∀ i, Projective (K.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).symm inferInstance
    · have := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i hi
      exact Projective.of_iso this.isoZero.symm inferInstance
  have hK : K.IsKProjective := CochainComplex.isKProjective_of_projective K 0
  have h2 := CochainComplex.IsKProjective.Qh_map_bijective K ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj (L⟦n⟧))
  have h3 : ∀ g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (L⟦n⟧), g = 0 := by
    intro g
    obtain ⟨g', hg'⟩ := h2.2 ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K ≫ g ≫ (DerivedCategory.quotientCompQhIso 𝒜).inv.app (L⟦n⟧))
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).map_surjective g'
    have hφ : φ = 0 := by
      ext i
      by_cases hi : i = 0
      · have : Limits.IsZero ((L⟦n⟧).X i) := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A' (i + n) (by omega)
        exact this.eq_of_tgt _ _
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i hi).eq_of_src _ _
    rw [hφ, Functor.map_zero, Functor.map_zero] at hg'
    have h4 := (cancel_epi ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K)).1 (hg'.symm.trans Limits.comp_zero.symm)
    exact (cancel_mono ((DerivedCategory.quotientCompQhIso 𝒜).inv.app (L⟦n⟧))).1 (h4.trans Limits.zero_comp.symm)
  let i := (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).app A
  let j := (DerivedCategory.singleFunctorIsoCompQ 𝒜 0).app A'
  have h5 := h3 (i.inv ≫ f ≫ j.hom⟦n⟧' ≫ (DerivedCategory.Q.commShiftIso n).inv.app L)
  have h6 := (cancel_epi i.inv).1 (h5.trans Limits.comp_zero.symm)
  exact (cancel_mono (j.hom⟦n⟧' ≫ (DerivedCategory.Q.commShiftIso n).inv.app L)).1 (h6.trans Limits.zero_comp.symm)

theorem exists_inj [EnoughInjectives 𝒜] (Y : DerivedCategory 𝒜) (hY : DerivedCategory.TStructure.t.plus Y) :
    ∃ K : CochainComplex 𝒜 ℤ, K.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj K ≅ Y) := by
  obtain ⟨n, hn⟩ := hY
  let Y' : DerivedCategory.Plus 𝒜 := ⟨Y, n, hn⟩
  have : Y'.IsGE n := (Y'.isGE_ι_obj_iff n).1 hn
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y' n
  exact ⟨((InjectiveObject.ι 𝒜).mapHomologicalComplex (.up ℤ)).obj L.obj, inferInstance, ⟨DerivedCategory.Plus.ι.mapIso e⟩⟩
instance isProj_iso : (IsProj 𝒜).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e ⟨A, hA, ⟨i⟩⟩
    exact ⟨A, hA, ⟨e.symm ≪≫ i⟩⟩

theorem isProj_vanish (X Y : DerivedCategory 𝒜) (n : ℤ) (hX : IsProj 𝒜 X) (hY : IsProj 𝒜 Y) (hn : n ≠ 0) (f : X ⟶ Y⟦n⟧) : f = 0 := by
  obtain ⟨A, hA, ⟨i⟩⟩ := hX
  obtain ⟨A', _, ⟨j⟩⟩ := hY
  have h := proj_vanish A A' n hn (i.inv ≫ f ≫ j.hom⟦n⟧')
  have h1 := (cancel_epi i.inv).1 (h.trans Limits.comp_zero.symm)
  exact (cancel_mono (j.hom⟦n⟧')).1 (h1.trans Limits.zero_comp.symm)
end derived
end

end Aux153470

open Aux153470 in
theorem OMA.solution : type_of% @OMA.S_mo_153470.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ 𝒜 _ _ _ _ _ P _ hP
    refine ⟨enhOf k P (fun Y hY => ?_), fun h1 => pre P⟩
    obtain ⟨K, hK, ⟨i⟩⟩ := exists_inj Y (hP Y hY)
    exact ⟨K, ⟨hK, P.prop_of_iso i.symm hY⟩, ⟨i⟩⟩
  · intro k _ T _ _ _ _ _ _ P S _ E₁ E₂ hSP hv
    exact agree E₁ E₂ hSP hv
  · intro k _ 𝒜 _ _ _ _ P _ E₁ E₂
    exact agree E₁ E₂ inf_le_left fun X Y n hX hY hn f => isProj_vanish X Y n hX.2 hY.2 hn f
