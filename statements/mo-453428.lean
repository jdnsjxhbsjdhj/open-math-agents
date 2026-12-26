import Mathlib

/-!
# Freely adjoining an arrow in Lex

Source: https://mathoverflow.net/questions/453428 (varkor, CC BY-SA).
Formalization by @asieke with GPT-6.3 Astra.

We give an explicit construction by products and closure under chosen
limits. The test factors are finitely complete categories supplied with a
lex functor from C and a map between the specified images. Start with
the diagonal family of C and the family of all specified maps. Inside the
product take the smallest subcategory closed under the chosen terminal
object, pullbacks and the corresponding mediating arrows. Only a small
part of the product is used. In particular the construction does not
need an internal language or a general existence theorem for 2-colimits.

Use the arrows-only convention for small categories in an arbitrary
universe. Objects are identity arrows, s and t return the source and
target identities, c f g means first f then g. Operations outside their
domains are irrelevant. Finite completeness means having a terminal
object and pullbacks. The choices present that structure, but lex
functors are only required to take these cones to limiting cones.
A natural transformation is specified on identities and extended to
arrows by precomposing with s. The theorem gives existence of exact
extensions and unique lifting of all compatible natural transformations.
In particular the restriction functor is surjective on objects and
fully faithful, which gives the claimed essential uniqueness.
-/

namespace OMA.S_mo_453428

universe u v

structure Ops (A : Type u) where
  s : A → A
  t : A → A
  c : A → A → A
  one : A
  bang : A → A
  p : A → A → A
  q : A → A → A
  lift : A → A → A → A → A

variable {A : Type u} {B : Type v}

namespace Ops

def Hom (C : Ops A) (f x y : A) : Prop := C.s f = x ∧ C.t f = y

def Square (C : Ops A) (f g a b : A) : Prop :=
  C.s a = C.s b ∧ C.t a = C.s f ∧ C.t b = C.s g ∧ C.c a f = C.c b g

def Factors (C : Ops A) (p q a b w : A) : Prop :=
  C.Hom w (C.s a) (C.s p) ∧ C.c w p = a ∧ C.c w q = b

def Terminal (C : Ops A) (x : A) : Prop :=
  C.s x = x ∧ ∀ y, ∃! f, C.Hom f (C.s y) x

def Pullback (C : Ops A) (f g p q : A) : Prop :=
  C.Square f g p q ∧ ∀ a b, C.Square f g a b → ∃! w, C.Factors p q a b w

end Ops

structure LexCat (A : Type u) extends Ops A where
  ss (f) : s (s f) = s f
  st (f) : s (t f) = t f
  ts (f) : t (s f) = s f
  tt (f) : t (t f) = t f
  sc {f g} : t f = s g → s (c f g) = s f
  tc {f g} : t f = s g → t (c f g) = t g
  left (f) : c (s f) f = f
  right (f) : c f (t f) = f
  assoc {f g h} : t f = s g → t g = s h → c (c f g) h = c f (c g h)
  term : toOps.Terminal one
  endMap (f) : toOps.Hom (bang f) (s f) one
  pull {f g} : t f = t g → toOps.Pullback f g (p f g) (q f g)
  med {f g a b} : t f = t g → toOps.Square f g a b →
    toOps.Factors (p f g) (q f g) a b (lift f g a b)

structure Exact (C : LexCat A) (D : LexCat B) (F : A → B) : Prop where
  s (f) : D.s (F f) = F (C.s f)
  t (f) : D.t (F f) = F (C.t f)
  c {f g} : C.t f = C.s g → D.c (F f) (F g) = F (C.c f g)
  term : D.Terminal (F C.one)
  pull {f g} : C.t f = C.t g → D.Pullback (F f) (F g) (F (C.p f g)) (F (C.q f g))

def NatMap (C : LexCat A) (D : LexCat B) (F G a : A → B) : Prop :=
  (∀ f, a (C.s f) = a f) ∧
  (∀ f, D.Hom (a f) (F (C.s f)) (G (C.s f))) ∧
  ∀ f, D.c (F f) (a (C.t f)) = D.c (a f) (G f)

def Adjoins {E : Type u} (C : LexCat A) (x y : A) (L : LexCat E) (i : A → E) (r : E) : Prop :=
  Exact C L i ∧ L.Hom r (i x) (i y) ∧
  (∀ {B : Type u} (D : LexCat B) (F : A → B) (h : B), Exact C D F → D.Hom h (F x) (F y) →
    ∃ H : E → B, Exact L D H ∧ H ∘ i = F ∧ H r = h) ∧
  ∀ {B : Type u} (D : LexCat B) (H K : E → B), Exact L D H → Exact L D K →
    ∀ a, NatMap C D (H ∘ i) (K ∘ i) a → D.c (H r) (a y) = D.c (a x) (K r) →
      ∃! b, NatMap L D H K b ∧ b ∘ i = a

theorem main : ∀ {A : Type u} (C : LexCat A) (x y : A), C.s x = x → C.s y = y →
    ∃ (E : Type u) (L : LexCat E) (i : A → E) (r : E), Adjoins C x y L i r := by
  sorry

end OMA.S_mo_453428
