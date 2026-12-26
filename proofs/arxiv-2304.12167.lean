import OMAStatements.S_arxiv_2304_12167
import Mathlib

namespace OMA_Helpers
open CategoryTheory Bicategory OMA.S_arxiv_2304_12167

universe t w v u

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B} (f : x ⟶ y) (r : y ⟶ x)
  (n : 𝟙 x ⟶ f ≫ r) (c : r ≫ f ⟶ 𝟙 y)

theorem key1 {g : z ⟶ x} {h : z ⟶ y} (N : g ≫ f ⟶ h) :
    ((ρ_ g).inv ≫ g ◁ n ≫ (α_ g f r).inv ≫ N ▷ r) ▷ f ≫
      (α_ h r f).hom ≫ h ◁ c ≫ (ρ_ h).hom =
    g ◁ ((λ_ f).inv ≫ n ▷ f ≫ (α_ f r f).hom ≫ f ◁ c ≫ (ρ_ f).hom) ≫ N := by
  calc _ = 𝟙 _ ⊗≫ g ◁ n ▷ f ⊗≫ (N ▷ (r ≫ f) ≫ h ◁ c) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

theorem key2 {g : z ⟶ x} {h : z ⟶ y} (M : g ⟶ h ≫ r) :
    (ρ_ g).inv ≫ g ◁ n ≫ (α_ g f r).inv ≫
      (M ▷ f ≫ (α_ h r f).hom ≫ h ◁ c ≫ (ρ_ h).hom) ▷ r =
    M ≫ h ◁ ((ρ_ r).inv ≫ r ◁ n ≫ (α_ r f r).inv ≫ c ▷ r ≫ (λ_ r).hom) := by
  calc _ = 𝟙 _ ⊗≫ (g ◁ n ≫ M ▷ (f ≫ r)) ⊗≫ h ◁ c ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

theorem key3 {g : x ⟶ z} {h : y ⟶ z} (N : r ≫ g ⟶ h) :
    r ◁ ((λ_ g).inv ≫ n ▷ g ≫ (α_ f r g).hom ≫ f ◁ N) ≫
      (α_ r f h).inv ≫ c ▷ h ≫ (λ_ h).hom =
    ((ρ_ r).inv ≫ r ◁ n ≫ (α_ r f r).inv ≫ c ▷ r ≫ (λ_ r).hom) ▷ g ≫ N := by
  calc _ = 𝟙 _ ⊗≫ r ◁ n ▷ g ⊗≫ ((r ≫ f) ◁ N ≫ c ▷ h) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

theorem key4 {g : x ⟶ z} {h : y ⟶ z} (M : g ⟶ f ≫ h) :
    (λ_ g).inv ≫ n ▷ g ≫ (α_ f r g).hom ≫
      f ◁ (r ◁ M ≫ (α_ r f h).inv ≫ c ▷ h ≫ (λ_ h).hom) =
    M ≫ ((λ_ f).inv ≫ n ▷ f ≫ (α_ f r f).hom ≫ f ◁ c ≫ (ρ_ f).hom) ▷ h := by
  calc _ = 𝟙 _ ⊗≫ (n ▷ g ≫ (f ≫ r) ◁ M) ⊗≫ f ◁ c ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The bicategory whose 2-morphisms are 3-morphisms of `C` with their boundary. -/
def CB (C : Type u) := C

variable {C : Type u} [CatBicategory.{t, w, v, u} C]

instance homCat {a b : C} (f g : a ⟶ b) : Category.{t} (f ⟶ g) := CatBicategory.hom2Cat f g

/-- 3-morphisms with their boundary. -/
structure Cell {a b : C} (f g : a ⟶ b) where
  s : f ⟶ g
  t : f ⟶ g
  m : s ⟶ t

theorem Cell.ofEq {a b : C} {f g : a ⟶ b} {A B A' B' : f ⟶ g} {x : A ⟶ B} {y : A' ⟶ B'}
    {q : A = A'} {p : B = B'} (h : x ≫ eqToHom p = eqToHom q ≫ y) :
    Cell.mk A B x = Cell.mk A' B' y := by
  subst q p
  simp at h
  rw [h]

def ci {a b : C} {f g : a ⟶ b} (η : f ⟶ g) : Cell f g := ⟨η, η, 𝟙 η⟩
def vc {a b : C} {f g h : a ⟶ b} (x : Cell f g) (y : Cell g h) : Cell f h :=
  ⟨x.s ≫ y.s, x.t ≫ y.t, CatBicategory.hcomp x.m y.m⟩
def wL {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (x : Cell g h) : Cell (f ≫ g) (f ≫ h) :=
  ⟨f ◁ x.s, f ◁ x.t, CatBicategory.whiskerL3 f x.m⟩
def wR {a b c : C} {f g : a ⟶ b} (x : Cell f g) (h : b ⟶ c) : Cell (f ≫ h) (g ≫ h) :=
  ⟨x.s ▷ h, x.t ▷ h, CatBicategory.whiskerR3 h x.m⟩

theorem ci_vc {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    vc (ci η) (ci θ) = ci (η ≫ θ) := by
  simp only [vc, ci]; congr 1; exact CatBicategory.hcomp_id η θ
theorem wL_ci {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    wL f (ci η) = ci (f ◁ η) := by
  simp only [wL, ci]; congr 1; exact CatBicategory.whiskerL3_id f η
theorem wR_ci {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    wR (ci η) h = ci (η ▷ h) := by
  simp only [wR, ci]; congr 1; exact CatBicategory.whiskerR3_id h η
theorem vc_assoc {a b : C} {f g h k : a ⟶ b} (x : Cell f g) (y : Cell g h) (z : Cell h k) :
    vc (vc x y) z = vc x (vc y z) :=
  Cell.ofEq (CatBicategory.hcomp_assoc_nat x.m y.m z.m)
theorem id_vc {a b : C} {f g : a ⟶ b} (x : Cell f g) : vc (ci (𝟙 f)) x = x :=
  Cell.ofEq (CatBicategory.hcomp_id_comp_nat x.m)
theorem vc_id {a b : C} {f g : a ⟶ b} (x : Cell f g) : vc x (ci (𝟙 g)) = x :=
  Cell.ofEq (CatBicategory.hcomp_comp_id_nat x.m)

theorem conjR {a b : C} {f g f' g' : a ⟶ b} {x : Cell f g} {y : Cell f' g'} {p : g ≅ g'}
    {q : f ≅ f'} (h : vc x (ci p.hom) = vc (ci q.hom) y) :
    x = vc (ci q.hom) (vc y (ci p.inv)) := by
  rw [← vc_assoc, ← h, vc_assoc, ci_vc, p.hom_inv_id, vc_id]
theorem conjL {a b : C} {f g f' g' : a ⟶ b} {x : Cell f g} {y : Cell f' g'} {p : g ≅ g'}
    {q : f ≅ f'} (h : vc x (ci p.hom) = vc (ci q.hom) y) :
    y = vc (ci q.inv) (vc x (ci p.hom)) := by
  rw [h, ← vc_assoc, ci_vc, q.inv_hom_id, id_vc]

abbrev cellCat (a b : C) : Category (a ⟶ b) where
  Hom f g := Cell f g
  id f := ci (𝟙 f)
  comp x y := vc x y
  id_comp x := id_vc x
  comp_id x := vc_id x
  assoc x y z := vc_assoc x y z

def ciIso {a b : C} {f g : a ⟶ b} (p : f ≅ g) : @Iso _ (cellCat a b) f g :=
  @Iso.mk _ (cellCat a b) f g (ci p.hom) (ci p.inv)
    ((ci_vc _ _).trans (congrArg ci p.hom_inv_id)) ((ci_vc _ _).trans (congrArg ci p.inv_hom_id))

theorem pent {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    vc (wR (ci (α_ f g h).hom) i) (vc (ci (α_ f (g ≫ h) i).hom) (wL f (ci (α_ g h i).hom))) =
      vc (ci (α_ (f ≫ g) h i).hom) (ci (α_ f g (h ≫ i)).hom) := by
  simp only [ci_vc, wL_ci, wR_ci, Bicategory.pentagon]
theorem tri {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    vc (ci (α_ f (𝟙 b) g).hom) (wL f (ci (λ_ g).hom)) = wR (ci (ρ_ f).hom) g := by
  simp only [ci_vc, wL_ci, wR_ci, Bicategory.triangle]

instance cbi : Bicategory (CB C) where
  Hom a b := @Quiver.Hom C _ a b
  id a := @CategoryStruct.id C _ a
  comp f g := @CategoryStruct.comp C _ _ _ _ f g
  homCategory a b := @cellCat C _ a b
  whiskerLeft f _ _ x := wL (C := C) f x
  whiskerRight x h := wR (C := C) x h
  associator f g h := ciIso (Bicategory.associator (B := C) f g h)
  leftUnitor f := ciIso (Bicategory.leftUnitor (B := C) f)
  rightUnitor f := ciIso (Bicategory.rightUnitor (B := C) f)
  whiskerLeft_id f g := (wL_ci (C := C) f _).trans
    (congrArg ci (Bicategory.whiskerLeft_id (B := C) f g))
  whiskerLeft_comp _ _ _ _ x y :=
    Cell.ofEq (CatBicategory.whiskerL3_hcomp_nat _ x.m y.m)
  id_whiskerLeft x := conjR (Cell.ofEq (CatBicategory.lunit_nat x.m))
  comp_whiskerLeft _ _ _ _ x :=
    conjR (Cell.ofEq (CatBicategory.α_nat_right _ _ x.m))
  id_whiskerRight f g := (wR_ci (C := C) _ g).trans
    (congrArg ci (Bicategory.id_whiskerRight (B := C) f g))
  comp_whiskerRight x y _ :=
    Cell.ofEq (CatBicategory.whiskerR3_hcomp_nat _ x.m y.m)
  whiskerRight_id x := conjR (Cell.ofEq (CatBicategory.runit_nat x.m))
  whiskerRight_comp x _ _ :=
    conjL (Cell.ofEq (CatBicategory.α_nat_left _ _ x.m))
  whisker_assoc _ _ _ x _ :=
    conjR (Cell.ofEq (CatBicategory.α_nat_mid _ _ x.m))
  whisker_exchange x y := Cell.ofEq (CatBicategory.whisker_exchange_nat x.m y.m)
  pentagon f g h i := pent (C := C) f g h i
  triangle f g := tri (C := C) f g

/-- Vertical composition as a functor of two variables. -/
def V {a b : C} (f g h : a ⟶ b) : (f ⟶ g) × (g ⟶ h) ⥤ (f ⟶ h) where
  obj p := p.1 ≫ p.2
  map p := CatBicategory.hcomp p.1 p.2
  map_id p := CatBicategory.hcomp_id p.1 p.2
  map_comp p q := CatBicategory.hcomp_comp p.1 q.1 p.2 q.2

def WL {a b c : C} (f : a ⟶ b) (g h : b ⟶ c) : (g ⟶ h) ⥤ (f ≫ g ⟶ f ≫ h) where
  obj := (f ◁ ·)
  map := CatBicategory.whiskerL3 f
  map_id := CatBicategory.whiskerL3_id f
  map_comp := CatBicategory.whiskerL3_comp f

def WR {a b c : C} (f g : a ⟶ b) (h : b ⟶ c) : (f ⟶ g) ⥤ (f ≫ h ⟶ g ≫ h) where
  obj := (· ▷ h)
  map := CatBicategory.whiskerR3 h
  map_id := CatBicategory.whiskerR3_id h
  map_comp := CatBicategory.whiskerR3_comp h

theorem fext {a b : C} {f g : a ⟶ b} {F G : (f ⟶ g) ⥤ (f ⟶ g)}
    (h : ∀ (N N' : f ⟶ g) (σ : N ⟶ N'), Cell.mk _ _ (F.map σ) = Cell.mk _ _ (G.map σ)) :
    F = G :=
  Functor.hext (fun N => congrArg Cell.s (h N N (𝟙 N))) fun N N' σ => (Cell.mk.inj (h N N' σ)).2.2

def preI {a b : C} {f g : a ⟶ b} {η : f ⟶ f} (e : η ≅ 𝟙 f) :
    (V f f g).curryObj.obj η ≅ 𝟭 _ :=
  (V f f g).curryObj.mapIso e ≪≫ eqToIso (fext fun _ _ σ => id_vc ⟨_, _, σ⟩)

def postI {a b : C} {f g : a ⟶ b} {η : g ⟶ g} (e : η ≅ 𝟙 g) :
    (V f g g).curryObj.flip.obj η ≅ 𝟭 _ :=
  (V f g g).curryObj.flip.mapIso e ≪≫ eqToIso (fext fun _ _ σ => vc_id ⟨_, _, σ⟩)

def wLIso {a b c : C} (f : a ⟶ b) {g : b ⟶ c} {η : g ⟶ g} (e : η ≅ 𝟙 g) :
    f ◁ η ≅ 𝟙 (f ≫ g) :=
  (WL f g g).mapIso e ≪≫ eqToIso (Bicategory.whiskerLeft_id f g)

def wRIso {a b c : C} {f : a ⟶ b} (g : b ⟶ c) {η : f ⟶ f} (e : η ≅ 𝟙 f) :
    η ▷ g ≅ 𝟙 (f ≫ g) :=
  (WR f f g).mapIso e ≪≫ eqToIso (Bicategory.id_whiskerRight f g)

end OMA_Helpers

open CategoryTheory OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12167.main := by
  intro C _ x y z f adj
  exact ⟨fun g h => ⟨.mk _ _
    (eqToIso (fext fun N N' σ => by
      have k : vc (wR (vc _ (vc (wL _ _) _)) _) (vc (ci _) (vc (wL _ _) (ci _))) =
          vc (wL _ (vc (ci _) (vc (wR _ _) (vc (ci _) (vc (wL _ _) (ci _)))))) _ :=
        @key1 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
      simp only [wL_ci, wR_ci, ci_vc] at k
      exact k) ≪≫ preI (wLIso g adj.snakeL)).symm
    (eqToIso (fext fun N N' σ => by
      have k : vc _ (vc (wL _ _) (vc _ (wR (vc _ (vc (ci _) (vc (wL _ _) (ci _)))) _))) =
          vc _ (wL _ (vc (ci _) (vc (wL _ _) (vc (ci _) (vc (wR _ _) (ci _)))))) :=
        @key2 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
      simp only [wL_ci, wR_ci, ci_vc] at k
      exact k) ≪≫ postI (wLIso h adj.snakeR)), rfl, rfl⟩,
    fun g h => ⟨.mk _ _
    (eqToIso (fext fun N N' σ => by
      have k : vc (wL _ (vc _ (vc (wR _ _) _))) (vc (ci _) (vc (wR _ _) (ci _))) =
          vc (wR (vc (ci _) (vc (wL _ _) (vc (ci _) (vc (wR _ _) (ci _))))) _) _ :=
        @key3 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
      simp only [wL_ci, wR_ci, ci_vc] at k
      exact k) ≪≫ preI (wRIso g adj.snakeR)).symm
    (eqToIso (fext fun N N' σ => by
      have k : vc _ (vc (wR _ _) (vc _ (wL _ (vc _ (vc (ci _) (vc (wR _ _) (ci _))))))) =
          vc _ (wR (vc (ci _) (vc (wR _ _) (vc (ci _) (vc (wL _ _) (ci _))))) _) :=
        @key4 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
      simp only [wL_ci, wR_ci, ci_vc] at k
      exact k) ≪≫ postI (wRIso h adj.snakeL)), rfl, rfl⟩⟩
