import Mathlib

namespace OMA.S_mo_109619

open CategoryTheory

universe u

/- A Fontaine triple (L, M, r) over a commutative ring A with endomorphism sigma and element p:
L is a finite free A-module, M is an A-module equipped with an injective sigma-semilinear
endomorphism F satisfying p M ⊆ F M, and r : L → M is an A-linear map inducing a bijection
L / p L ≃ M / F M. -/
structure FontaineTriple (A : Type u) [CommRing A] (σ : A →+* A) (p : A) where
  L : Type u
  instAddL : AddCommGroup L
  instModL : Module A L
  instFreeL : Module.Free A L
  instFinL : Module.Finite A L
  M : Type u
  instAddM : AddCommGroup M
  instModM : Module A M
  F : M →ₛₗ[σ] M
  hF_inj : Function.Injective F
  hF_cover : ∀ m : M, ∃ m' : M, p • m = F m'
  r : L →ₗ[A] M
  hr_surj : ∀ m : M, ∃ l : L, ∃ m' : M, m - r l = F m'
  hr_inj : ∀ l : L, (∃ m' : M, r l = F m') → ∃ l' : L, l = p • l'

namespace FontaineTriple

variable {A : Type u} [CommRing A] {σ : A →+* A} {p : A}

instance instAddL' (X : FontaineTriple A σ p) : AddCommGroup X.L := X.instAddL
instance instModL' (X : FontaineTriple A σ p) : Module A X.L := X.instModL
instance instFreeL' (X : FontaineTriple A σ p) : Module.Free A X.L := X.instFreeL
instance instFinL' (X : FontaineTriple A σ p) : Module.Finite A X.L := X.instFinL
instance instAddM' (X : FontaineTriple A σ p) : AddCommGroup X.M := X.instAddM
instance instModM' (X : FontaineTriple A σ p) : Module A X.M := X.instModM

structure Hom (X Y : FontaineTriple A σ p) where
  fL : X.L →ₗ[A] Y.L
  fM : X.M →ₗ[A] Y.M
  hfF : ∀ m : X.M, fM (X.F m) = Y.F (fM m)
  hfr : ∀ l : X.L, fM (X.r l) = Y.r (fL l)

instance : Category (FontaineTriple A σ p) where
  Hom := Hom
  id X :=
    { fL := LinearMap.id
      fM := LinearMap.id
      hfF := fun _ => rfl
      hfr := fun _ => rfl }
  comp f g :=
    { fL := g.fL.comp f.fL
      fM := g.fM.comp f.fM
      hfF := fun m => by simp [f.hfF, g.hfF]
      hfr := fun l => by simp [f.hfr, g.hfr] }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

instance (X Y : FontaineTriple A σ p) : Zero (X ⟶ Y) :=
  ⟨{ fL := 0, fM := 0, hfF := fun _ => by simp, hfr := fun _ => by simp }⟩

instance (X Y : FontaineTriple A σ p) : Add (X ⟶ Y) :=
  ⟨fun f g =>
    { fL := f.fL + g.fL
      fM := f.fM + g.fM
      hfF := fun m => by simp [f.hfF, g.hfF]
      hfr := fun l => by simp [f.hfr, g.hfr] }⟩

instance (X Y : FontaineTriple A σ p) : Neg (X ⟶ Y) :=
  ⟨fun f =>
    { fL := -f.fL
      fM := -f.fM
      hfF := fun m => by simp [f.hfF]
      hfr := fun l => by simp [f.hfr] }⟩

instance (X Y : FontaineTriple A σ p) : Sub (X ⟶ Y) :=
  ⟨fun f g =>
    { fL := f.fL - g.fL
      fM := f.fM - g.fM
      hfF := fun m => by simp [f.hfF, g.hfF]
      hfr := fun l => by simp [f.hfr, g.hfr] }⟩

instance (X Y : FontaineTriple A σ p) : AddCommGroup (X ⟶ Y) where
  add_assoc a b c := by
    change Hom X Y at a b c
    cases a; cases b; cases c
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by
    change Hom X Y at a
    cases a
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨zero_add _, zero_add _⟩
  add_zero a := by
    change Hom X Y at a
    cases a
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨add_zero _, add_zero _⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    change Hom X Y at a
    cases a
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg a b := by
    change Hom X Y at a b
    cases a; cases b
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  add_comm a b := by
    change Hom X Y at a b
    cases a; cases b
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨add_comm _ _, add_comm _ _⟩

instance : Preadditive (FontaineTriple A σ p) where
  add_comp _ _ _ f g h := by
    change Hom _ _ at f g h
    rcases f with ⟨fL, fM, _, _⟩
    rcases g with ⟨gL, gM, _, _⟩
    rcases h with ⟨hL, hM, _, _⟩
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨LinearMap.ext fun x => hL.map_add (fL x) (gL x),
           LinearMap.ext fun x => hM.map_add (fM x) (gM x)⟩
  comp_add _ _ _ f g h := by
    change Hom _ _ at f g h
    rcases f with ⟨fL, fM, _, _⟩
    rcases g with ⟨gL, gM, _, _⟩
    rcases h with ⟨hL, hM, _, _⟩
    change Hom.mk _ _ _ _ = Hom.mk _ _ _ _
    simp only [Hom.mk.injEq]
    exact ⟨LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩

/- The zero triple (0, 0, 0). -/
def zeroObj (A : Type u) [CommRing A] (σ : A →+* A) (p : A) : FontaineTriple A σ p where
  L := PUnit
  instAddL := inferInstance
  instModL := inferInstance
  instFreeL := inferInstance
  instFinL := inferInstance
  M := PUnit
  instAddM := inferInstance
  instModM := inferInstance
  F := 0
  hF_inj := fun _ _ _ => rfl
  hF_cover := fun _ => ⟨PUnit.unit, rfl⟩
  r := 0
  hr_surj := fun _ => ⟨PUnit.unit, PUnit.unit, rfl⟩
  hr_inj := fun _ _ => ⟨PUnit.unit, rfl⟩

/- The direct sum (biproduct) of two Fontaine triples. -/
def biproductObj (X Y : FontaineTriple A σ p) : FontaineTriple A σ p where
  L := X.L × Y.L
  instAddL := inferInstance
  instModL := inferInstance
  instFreeL := inferInstance
  instFinL := inferInstance
  M := X.M × Y.M
  instAddM := inferInstance
  instModM := inferInstance
  F :=
    { toFun := fun xy => (X.F xy.1, Y.F xy.2)
      map_add' := fun xy₁ xy₂ => Prod.ext (map_add X.F _ _) (map_add Y.F _ _)
      map_smul' := fun a xy => Prod.ext (map_smulₛₗ X.F a xy.1) (map_smulₛₗ Y.F a xy.2) }
  hF_inj := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
    exact Prod.ext (X.hF_inj (congrArg Prod.fst h)) (Y.hF_inj (congrArg Prod.snd h))
  hF_cover := by
    rintro ⟨x, y⟩
    obtain ⟨x', hx'⟩ := X.hF_cover x
    obtain ⟨y', hy'⟩ := Y.hF_cover y
    exact ⟨⟨x', y'⟩, Prod.ext hx' hy'⟩
  r := X.r.prodMap Y.r
  hr_surj := by
    rintro ⟨x, y⟩
    obtain ⟨lx, mx, hx⟩ := X.hr_surj x
    obtain ⟨ly, my, hy⟩ := Y.hr_surj y
    exact ⟨⟨lx, ly⟩, ⟨mx, my⟩, Prod.ext hx hy⟩
  hr_inj := by
    rintro ⟨lx, ly⟩ ⟨⟨mx, my⟩, h⟩
    obtain ⟨lx', hlx'⟩ := X.hr_inj lx ⟨mx, congrArg Prod.fst h⟩
    obtain ⟨ly', hly'⟩ := Y.hr_inj ly ⟨my, congrArg Prod.snd h⟩
    exact ⟨⟨lx', ly'⟩, Prod.ext hlx' hly'⟩

end FontaineTriple

/- The rank-1 multiplicative Fontaine triple (A, A, id) with F = p * id,
valid over any integral domain A with sigma = id and p ≠ 0. -/
def multObjId (A : Type u) [CommRing A] [IsDomain A] (p : A) (hp : p ≠ 0) :
    FontaineTriple A (RingHom.id A) p where
  L := A
  instAddL := inferInstance
  instModL := inferInstance
  instFreeL := inferInstance
  instFinL := inferInstance
  M := A
  instAddM := inferInstance
  instModM := inferInstance
  F := p • LinearMap.id
  hF_inj := fun _ _ h => (mul_right_inj' hp).mp (by simpa [smul_eq_mul] using h)
  hF_cover := fun m => ⟨m, by simp [smul_eq_mul]⟩
  r := LinearMap.id
  hr_surj := fun m => ⟨m, 0, by simp⟩
  hr_inj := fun l ⟨m', hm'⟩ => ⟨m', by simpa [smul_eq_mul] using hm'⟩

def mulP (A : Type u) [CommRing A] [IsDomain A] (p : A) (hp : p ≠ 0) :
    multObjId A p hp ⟶ multObjId A p hp where
  fL := p • LinearMap.id
  fM := p • LinearMap.id
  hfF := fun _ => rfl
  hfr := fun _ => rfl

theorem main :
    (∀ (A : Type u) [CommRing A] (σ : A →+* A) (p : A),
      Limits.IsZero (FontaineTriple.zeroObj A σ p)) ∧
    (∀ (A : Type u) [CommRing A] (σ : A →+* A) (p : A)
      (X Y : FontaineTriple A σ p),
      ∃ (ι₁ : X ⟶ FontaineTriple.biproductObj X Y)
        (ι₂ : Y ⟶ FontaineTriple.biproductObj X Y)
        (π₁ : FontaineTriple.biproductObj X Y ⟶ X)
        (π₂ : FontaineTriple.biproductObj X Y ⟶ Y),
        ι₁ ≫ π₁ = 𝟙 X ∧ ι₂ ≫ π₂ = 𝟙 Y ∧
        ι₁ ≫ π₂ = 0 ∧ ι₂ ≫ π₁ = 0 ∧
        π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 (FontaineTriple.biproductObj X Y)) ∧
    (∀ (A : Type u) [CommRing A] [IsDomain A] (p : A) (hp : p ≠ 0),
      Mono (mulP A p hp) ∧ Epi (mulP A p hp) ∧ (¬ IsUnit p → ¬ IsIso (mulP A p hp))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      ¬ Balanced (FontaineTriple ℤ_[p] (RingHom.id ℤ_[p]) (p : ℤ_[p]))) := by
  sorry

end OMA.S_mo_109619
