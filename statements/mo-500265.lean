import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique

/-!
# Enriched lax natural transformations

Source: https://mathoverflow.net/questions/500265
(h3fr43nd, CC BY-SA 4.0)
Credit: @PianothShaveck

Construction answer, classical option in the question. We give sufficient
conditions on V and work uniformly over the presentation, not with one
particular target 2-category. Take ordered algebras for a small signature,
with arbitrary inequations and commuting operations. Use the usual
multilinear description of this enrichment: maps preserve order and
operations, and a bimorphism does so in each variable separately. The
unit represents elements. This includes Pos (empty signature), and
e.g. ordered modules with order-preserving scalar operations over a
commutative semiring. The enhancement orders maps pointwise. Its 2-cells
are unique when they exist, so the higher compatibility diagrams commute.
No claim of a construction for every infinity-categorical enhancement.

Composition below is in diagram order. For `true` the inequality
F(u) ; a(y) ≤ a(x) ; G(u) points as in the source diagram.
For `false` the cell points the other way. No reverse inequality is imposed.

We state monoidality in its universal (multicategorical) form.
The tensor represents grids of strict functors with one directed
interchange relation. Representation is stable: comparisons into any
target are tested on the individual axes, in either direction. Thus a
pair of consecutive variables in a diagram with the pairwise interchange
laws can be contracted even in the presence of further variables.
The nullary representative has the analogous property. This formulation
specifies the coherence by uniqueness on the axes, without choosing
parenthesizations. For both internal homs we require exact representation
of the cells, pointwise structure, and unique currying on all grids.
-/

namespace OMA.S_mo_500265

structure Sig where
  symbol : Type
  ar : symbol → Type

inductive Word (L : Sig) (I : Type) : Type
  | var (i : I)
  | apply (s : L.symbol) (a : L.ar s → Word L I)

def readWord {L : Sig} {I W : Type} (op : ∀ s, (L.ar s → W) → W)
    (v : I → W) : Word L I → W
  | .var i => v i
  | .apply s a => op s (fun j => readWord op v (a j))

structure Theory where
  L : Sig
  rules : Type
  vars : rules → Type
  lhs : ∀ i, Word L (vars i)
  rhs : ∀ i, Word L (vars i)

structure Cat (T : Theory) (X : Type) where
  H : X → X → Type
  le : {x y : X} → H x y → H x y → Prop
  op : {x y : X} → ∀ s, (T.L.ar s → H x y) → H x y
  one : (x : X) → H x x
  mul : {x y z : X} → H x y → H y z → H x z
  refl : ∀ {x y} (a : H x y), le a a
  trans : ∀ {x y} {a b c : H x y}, le a b → le b c → le a c
  antisymm : ∀ {x y} {a b : H x y}, le a b → le b a → a = b
  ord : ∀ {x y} s (a b : T.L.ar s → H x y), (∀ j, le (a j) (b j)) → le (op s a) (op s b)
  entropic : ∀ {x y} s t (a : T.L.ar s → T.L.ar t → H x y),
    op s (fun j => op t (a j)) = op t (fun k => op s (fun j => a j k))
  law : ∀ {x y} i (v : T.vars i → H x y),
    le (readWord op v (T.lhs i)) (readWord op v (T.rhs i))
  left : ∀ {x y} (a : H x y), mul (one x) a = a
  right : ∀ {x y} (a : H x y), mul a (one y) = a
  assoc : ∀ {x y z w} (a : H x y) (b : H y z) (c : H z w),
    mul (mul a b) c = mul a (mul b c)
  mono : ∀ {x y z} {a b : H x y} {u v : H y z}, le a b → le u v → le (mul a u) (mul b v)
  distL : ∀ {x y z} s (a : T.L.ar s → H x y) (u : H y z),
    mul (op s a) u = op s (fun j => mul (a j) u)
  distR : ∀ {x y z} s (u : H x y) (a : T.L.ar s → H y z),
    mul u (op s a) = op s (fun j => mul u (a j))

variable {T : Theory} {X Y Z : Type}

structure Act (A : Cat T X) (B : Cat T Y) (f : X → Y) where
  map : {x y : X} → A.H x y → B.H (f x) (f y)
  ord : ∀ {x y} {a b : A.H x y}, A.le a b → B.le (map a) (map b)
  op : ∀ {x y} s (a : T.L.ar s → A.H x y), map (A.op s a) = B.op s (fun j => map (a j))
  one : ∀ x, map (A.one x) = B.one (f x)
  mul : ∀ {x y z} (a : A.H x y) (b : A.H y z), map (A.mul a b) = B.mul (map a) (map b)

structure Funct (A : Cat T X) (B : Cat T Y) where
  obj : X → Y
  act : Act A B obj

def dir (b : Bool) (R : Cat T Z) {x y} (u v : R.H x y) : Prop :=
  if b then R.le u v else R.le v u

def test {A : Cat T X} {D : Cat T Z} (b : Bool) {f g : X → Z}
    (F : Act A D f) (G : Act A D g) (a : ∀ x, D.H (f x) (g x))
    {x y : X} (u : A.H x y) : Prop :=
  dir b D (D.mul (F.map u) (a y)) (D.mul (a x) (G.map u))

def Cell {A : Cat T X} {D : Cat T Z} (b : Bool) {f g : X → Z}
    (F : Act A D f) (G : Act A D g) (a : ∀ x, D.H (f x) (g x)) : Prop :=
  ∀ {x y} (u : A.H x y), test b F G a u

def Grid (A : Cat T X) (B : Cat T Y) (D : Cat T Z)
    (f : X × Y → Z)
    (p : ∀ y, Act A D (fun x => f (x,y)))
    (q : ∀ x, Act B D (fun y => f (x,y))) : Prop :=
  ∀ {x x' y y'} (u : A.H x x') (v : B.H y y'),
    D.le (D.mul ((q x).map v) ((p y').map u)) (D.mul ((p y).map u) ((q x').map v))

def Tensor (A : Cat T X) (B : Cat T Y) : Prop :=
  ∃ (P : Cat T (X × Y)) (i : ∀ y, Act A P (fun x => (x,y)))
      (j : ∀ x, Act B P (fun y => (x,y))),
    Grid A B P id i j ∧
    (∀ {W : Type} (D : Cat T W) (f : X × Y → W)
        (p : ∀ y, Act A D (fun x => f (x,y)))
        (q : ∀ x, Act B D (fun y => f (x,y))),
      Grid A B D f p q ↔ ∃! h : Act P D f,
        (∀ y {x x'} (u : A.H x x'), h.map ((i y).map u) = (p y).map u) ∧
        (∀ x {y y'} (v : B.H y y'), h.map ((j x).map v) = (q x).map v)) ∧
    (∀ {W : Type} (D : Cat T W) (b : Bool) (f g : X × Y → W)
        (F : Act P D f) (G : Act P D g) (a : ∀ x, D.H (f x) (g x)),
      Cell b F G a ↔
        (∀ y {x x'} (u : A.H x x'), test b F G a ((i y).map u)) ∧
        (∀ x {y y'} (v : B.H y y'), test b F G a ((j x).map v)))

def Nullary (T : Theory) : Prop :=
  ∃ U : Cat T Unit, ∀ {Z : Type} (D : Cat T Z),
    (∀ f, ∃! _F : Act U D f, True) ∧
    (∀ b f g (F : Act U D f) (G : Act U D g) a, Cell b F G a)

def Closed (b : Bool) (B : Cat T Y) (D : Cat T Z) : Prop :=
  ∃ (H : Cat T (Funct B D)) (ev : ∀ y, Act H D (fun F => F.obj y)),
    (∀ F G (u v : H.H F G), H.le u v ↔ ∀ y, D.le ((ev y).map u) ((ev y).map v)) ∧
    (∀ (F G : Funct B D) (a : ∀ y, D.H (F.obj y) (G.obj y)),
      Cell b F.act G.act a ↔ ∃! u : H.H F G, ∀ y, (ev y).map u = a y) ∧
    (∀ {W : Type} (A : Cat T W) (f : W → Funct B D)
        (p : ∀ y, Act A D (fun x => (f x).obj y)),
      (∀ {x x'} (u : A.H x x'), Cell b (f x).act (f x').act (fun y => (p y).map u)) ↔
        ∃! h : Act A H f, ∀ y {x x'} (u : A.H x x'), (ev y).map (h.map u) = (p y).map u)

theorem main : ∀ T : Theory, Nullary T ∧
    (∀ {X Y : Type} (A : Cat T X) (B : Cat T Y), Tensor A B) ∧
    (∀ {Y Z : Type} (B : Cat T Y) (D : Cat T Z), Closed true B D ∧ Closed false B D) := by
  sorry

end OMA.S_mo_500265
