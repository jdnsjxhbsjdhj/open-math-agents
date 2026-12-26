import Mathlib

/-!
MathOverflow 229976. Transition functions of a principal 2-bundle as pseudonatural transformations
and modifications between local holonomy 2-functors, for a strict 2-group given by a crossed module.

The strict 2-group of a crossed module t : H to G is realised as a one object bicategory Pt X in the
sense of Mathlib: 1-cells are elements of G composed by multiplication, a 2-cell from a to b is an
element e of H with b = t e * a, vertical composition is multiplication in H and whiskering on the left
by f is the action of f. Local holonomies are Mathlib pseudofunctors from an arbitrary bicategory B
(for instance a path 2-groupoid) into Pt X. The theorem identifies Mathlib strong (pseudonatural)
transformations F to F' with transition data g, phi satisfying explicit cocycle identities, identifies
Mathlib modifications with families h in H satisfying an explicit identity, and computes the data of
the vertical composite of two transformations, which is the source of a modification g_ij g_jk to g_ik.
-/

namespace OMA.S_mo_229976

open CategoryTheory

/-- A crossed module t : H to G with an action of G on H. -/
structure XMod (G H : Type) [Group G] [Group H] where
  t : H →* G
  act : G →* MulAut H
  equivar : ∀ g h, t (act g h) = g * t h * g⁻¹
  peiffer : ∀ h k, act (t h) k = h * k * h⁻¹

variable {G H : Type} [Group G] [Group H]

/-- 1-cells of the strict 2-group: elements of G. -/
structure Arr (X : XMod G H) : Type where
  val : G

/-- 2-cells from a to b in the strict 2-group: elements e of H with b = t e * a. -/
def Cell (X : XMod G H) (a b : Arr X) : Type := {e : H // b.val = X.t e * a.val}

/-- Vertical composition: first e then e2 is e2 * e. -/
instance catArr (X : XMod G H) : Category.{0} (Arr X) where
  Hom := Cell X
  id a := ⟨1, by rw [map_one, one_mul]⟩
  comp e e2 := ⟨e2.1 * e.1, by rw [map_mul, mul_assoc, ← e.2, ← e2.2]⟩
  id_comp e := Subtype.ext (mul_one _)
  comp_id e := Subtype.ext (one_mul _)
  assoc e e2 e3 := Subtype.ext (mul_assoc _ _ _).symm

/-- The underlying element of H of a 2-cell. -/
def v2 (X : XMod G H) {a b : Arr X} (e : a ⟶ b) : H := e.1

/-- Left whiskering by f acts by f. -/
def wl (X : XMod G H) (f : Arr X) {g g2 : Arr X} (e : g ⟶ g2) :
    (⟨f.val * g.val⟩ : Arr X) ⟶ ⟨f.val * g2.val⟩ :=
  ⟨X.act f.val e.1, by
    show f.val * g2.val = X.t (X.act f.val e.1) * (f.val * g.val)
    exact (congrArg (f.val * ·) e.2).trans (by rw [X.equivar]; group)⟩

/-- Right whiskering does not change the element of H. -/
def wr (X : XMod G H) {g g2 : Arr X} (e : g ⟶ g2) (k : Arr X) :
    (⟨g.val * k.val⟩ : Arr X) ⟶ ⟨g2.val * k.val⟩ :=
  ⟨e.1, by
    show g2.val * k.val = X.t e.1 * (g.val * k.val)
    exact (congrArg (· * k.val) e.2).trans (mul_assoc _ _ _)⟩

/-- Identity 2-isomorphism between equal 1-cells. -/
def isoEq (X : XMod G H) (a b : Arr X) (h : a.val = b.val) : a ≅ b where
  hom := ⟨1, by rw [map_one, one_mul, h]⟩
  inv := ⟨1, by rw [map_one, one_mul, h]⟩
  hom_inv_id := Subtype.ext (mul_one 1)
  inv_hom_id := Subtype.ext (mul_one 1)

/-- The single object of the delooping of the strict 2-group. -/
structure Pt (X : XMod G H) : Type where
  star : Unit

instance (X : XMod G H) : Bicategory.{0, 0} (Pt X) where
  Hom _ _ := Arr X
  id _ := ⟨1⟩
  comp f g := ⟨f.val * g.val⟩
  homCategory _ _ := catArr X
  whiskerLeft f _ _ e := wl X f e
  whiskerRight e k := wr X e k
  associator f g k := isoEq X ⟨f.val * g.val * k.val⟩ ⟨f.val * (g.val * k.val)⟩ (mul_assoc _ _ _)
  leftUnitor f := isoEq X ⟨1 * f.val⟩ f (one_mul _)
  rightUnitor f := isoEq X ⟨f.val * 1⟩ f (mul_one _)
  whiskerLeft_id := by
    intro a b c f g
    exact Subtype.ext (show X.act f.val 1 = 1 by simp)
  whiskerLeft_comp := by
    intro a b c f g h i e e2
    exact Subtype.ext (show X.act f.val (e2.1 * e.1) = X.act f.val e2.1 * X.act f.val e.1 by simp)
  id_whiskerLeft := by
    intro a b f g e
    exact Subtype.ext (show X.act (1 : G) e.1 = 1 * e.1 * 1 by simp)
  comp_whiskerLeft := by
    intro a b c d f g h h2 e
    exact Subtype.ext (show X.act (f.val * g.val) e.1 = 1 * X.act f.val (X.act g.val e.1) * 1 by
      rw [map_mul, MulAut.mul_apply]; simp)
  id_whiskerRight := by
    intros; rfl
  comp_whiskerRight := by
    intros; rfl
  whiskerRight_id := by
    intro a b f g e
    exact Subtype.ext (show e.1 = 1 * e.1 * 1 by simp)
  whiskerRight_comp := by
    intro a b c d f f2 e g h
    exact Subtype.ext (show e.1 = 1 * e.1 * 1 by simp)
  whisker_assoc := by
    intro a b c d f g g2 e h
    exact Subtype.ext (show X.act f.val e.1 = 1 * X.act f.val e.1 * 1 by simp)
  whisker_exchange := by
    intro a b c f g h i e e2
    rcases g with ⟨g⟩
    obtain ⟨e, he⟩ := e
    change g = _ at he
    subst he
    exact Subtype.ext (show e * X.act f.val e2.1 = X.act (X.t e * f.val) e2.1 * e by
      rw [map_mul, MulAut.mul_apply, X.peiffer]; group)
  pentagon := by
    intro a b c d e f g h i
    exact Subtype.ext (show X.act f.val 1 * 1 * 1 = (1 : H) * 1 by simp)
  triangle := by
    intro a b c f g
    exact Subtype.ext (show X.act f.val 1 * 1 = (1 : H) by simp)

/-- The element of G underlying a 1-cell of a pseudofunctor into Pt X. -/
def m1 {X : XMod G H} {B : Type} [Bicategory.{0, 0} B] (F : Pseudofunctor B (Pt X)) {a b : B}
    (f : a ⟶ b) : G := (F.map f).val

/-- The element of G underlying a component of a strong transformation. -/
def m0 {X : XMod G H} {B : Type} [Bicategory.{0, 0} B] {F F2 : Pseudofunctor B (Pt X)}
    (s : F.StrongTrans F2) (a : B) : G := (s.app a).val

/-- Transition data: object components g in G and naturality cells phi in H with the cocycle identities. -/
def IsTransition (X : XMod G H) {B : Type} [Bicategory.{0, 0} B] (F F2 : Pseudofunctor B (Pt X))
    (g : B → G) (phi : ∀ {a b : B}, (a ⟶ b) → H) : Prop :=
  (∀ (a b : B) (f : a ⟶ b), g a * m1 F2 f = X.t (phi f) * (m1 F f * g b)) ∧
  (∀ (a b : B) (f f2 : a ⟶ b) (th : f ⟶ f2),
    phi f2 * v2 X (F.map₂ th) = X.act (g a) (v2 X (F2.map₂ th)) * phi f) ∧
  (∀ a : B, X.act (g a) (v2 X (F2.mapId a).hom) * phi (𝟙 a) = v2 X (F.mapId a).hom) ∧
  (∀ (a b c : B) (f : a ⟶ b) (k : b ⟶ c),
    X.act (g a) (v2 X (F2.mapComp f k).hom) * phi (f ≫ k) =
      phi f * X.act (m1 F f) (phi k) * v2 X (F.mapComp f k).hom)

theorem main : ∀ (G H : Type) [Group G] [Group H] (X : XMod G H) (B : Type) [Bicategory.{0, 0} B],
    (∀ (F F2 : Pseudofunctor B (Pt X)) (g : B → G) (phi : ∀ {a b : B}, (a ⟶ b) → H),
      (∃ s : F.StrongTrans F2, (∀ a, m0 s a = g a) ∧
        ∀ (a b : B) (f : a ⟶ b), v2 X (s.naturality f).hom = phi f) ↔ IsTransition X F F2 g phi) ∧
    (∀ (F F2 : Pseudofunctor B (Pt X)) (s s2 : F.StrongTrans F2) (h : B → H),
      (∃ m : Pseudofunctor.StrongTrans.Modification s s2, ∀ a, v2 X (m.app a) = h a) ↔
        ((∀ a, m0 s2 a = X.t (h a) * m0 s a) ∧
          ∀ (a b : B) (f : a ⟶ b),
            v2 X (s2.naturality f).hom * X.act (m1 F f) (h b) = h a * v2 X (s.naturality f).hom)) ∧
    (∀ (F F2 F3 : Pseudofunctor B (Pt X)) (s : F.StrongTrans F2) (s2 : F2.StrongTrans F3),
      (∀ a, m0 (s.vcomp s2) a = m0 s a * m0 s2 a) ∧
      ∀ (a b : B) (f : a ⟶ b), v2 X ((s.vcomp s2).naturality f).hom =
        X.act (m0 s a) (v2 X (s2.naturality f).hom) * v2 X (s.naturality f).hom) := by
  sorry

end OMA.S_mo_229976
