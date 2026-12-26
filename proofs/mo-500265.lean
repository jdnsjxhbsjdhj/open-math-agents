import OMAStatements.S_mo_500265
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Quot

-- Problem: Enriched Lax natural transformations
-- Upstream: formal-conjectures statements/mo-500265.lean:0 (declaration OMA.S_mo_500265.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/500265
-- Crux: order typed expressions in the axes by testing in *all* grids.
-- The resulting small quotient is the tensor. Comparison on an expression
-- follows from comparison on the axes even for operations of infinite arity.
-- Pointwise operations on cells give both internal homs.

open OMA.S_mo_500265

noncomputable section
namespace Directed

variable {T : Theory} {X Y Z : Type}
variable {A : Cat T X} {B : Cat T Y} {D : Cat T Z}
variable {b : Bool}

theorem actExt {f : X → Y} {F G : Act A B f}
    (h : ∀ {x y} (u : A.H x y), F.map u = G.map u) : F = G := by
  cases F with
  | mk m a i e c =>
    cases G with
    | mk n d j w z =>
      have he : @m = @n := by funext x y u; exact h u
      subst n
      rfl

theorem words {L : Sig} {V W I : Type} {p : ∀ s, (L.ar s → V) → V}
    {q : ∀ s, (L.ar s → W) → W} (f : V → W)
    (hf : ∀ s a, f (p s a) = q s (fun j => f (a j))) (v : I → V) (w : Word L I) :
    f (readWord p v w) = readWord q (fun i => f (v i)) w := by
  induction w with
  | var i => rfl
  | apply s a ih =>
    rw [readWord,readWord,hf]
    exact congrArg (q s) (funext ih)

theorem dr {x y : Z} (a : D.H x y) : dir b D a a := by
  cases b <;> exact D.refl a

theorem dt {x y : Z} {p q r : D.H x y} (h : dir b D p q) (k : dir b D q r) :
    dir b D p r := by
  cases b
  · exact D.trans k h
  · exact D.trans h k

theorem dm {x y z : Z} {p q : D.H x y} {u v : D.H y z}
    (h : dir b D p q) (k : dir b D u v) : dir b D (D.mul p u) (D.mul q v) := by
  cases b <;> exact D.mono h k

theorem dop {x y : Z} (s : T.L.symbol) (p q : T.L.ar s → D.H x y)
    (h : ∀ j, dir b D (p j) (q j)) : dir b D (D.op s p) (D.op s q) := by
  cases b <;> exact D.ord s _ _ h

section ClosedHom

def Hom (b : Bool) (F G : Funct B D) :=
  {a : ∀ y, D.H (F.obj y) (G.obj y) // Cell b F.act G.act a}

def varOp {F G : Funct B D} (s : T.L.symbol) (a : T.L.ar s → Hom b F G) :
    Hom b F G := by
  refine ⟨fun y => D.op s (fun j => (a j).1 y), ?_⟩
  intro x y u
  unfold test
  rw [D.distR, D.distL]
  exact dop _ _ _ (fun j => (a j).2 u)

def vid (F : Funct B D) : Hom b F F := by
  refine ⟨fun y => D.one _, ?_⟩
  intro x y u
  unfold test
  rw [D.right, D.left]
  exact dr _

def vert {F G H : Funct B D} (a : Hom b F G) (v : Hom b G H) : Hom b F H := by
  refine ⟨fun y => D.mul (a.1 y) (v.1 y), ?_⟩
  intro x y u
  unfold test
  rw [← D.assoc]
  refine dt (dm (a.2 u) (dr (v.1 y))) ?_
  rw [D.assoc, D.assoc]
  exact dm (dr (a.1 x)) (v.2 u)

def internal (b : Bool) (B : Cat T Y) (D : Cat T Z) : Cat T (Funct B D) where
  H := Hom b
  le a v := ∀ y, D.le (a.1 y) (v.1 y)
  op := varOp
  one := vid
  mul := vert
  refl _ _ := D.refl _
  trans h k y := D.trans (h y) (k y)
  antisymm h k := Subtype.ext (funext (fun y => D.antisymm (h y) (k y)))
  ord s _ _ h y := D.ord s _ _ (fun j => h j y)
  entropic s t a := Subtype.ext (funext (fun y => D.entropic s t (fun j k => (a j k).1 y)))
  law := by
    intro F G i v y
    have hw := words (p := varOp (b := b) (F := F) (G := G)) (q := D.op)
      (fun a => a.1 y) (fun _ _ => rfl) v
    exact (show D.le ((readWord varOp v (T.lhs i)).1 y)
        ((readWord varOp v (T.rhs i)).1 y) by
      rw [hw (T.lhs i), hw (T.rhs i)]
      exact D.law i (fun j => (v j).1 y))
  left a := Subtype.ext (funext (fun y => D.left (a.1 y)))
  right a := Subtype.ext (funext (fun y => D.right (a.1 y)))
  assoc a v w := Subtype.ext (funext (fun y => D.assoc (a.1 y) (v.1 y) (w.1 y)))
  mono h k y := D.mono (h y) (k y)
  distL s a v := Subtype.ext (funext (fun y => D.distL s (fun j => (a j).1 y) (v.1 y)))
  distR s v a := Subtype.ext (funext (fun y => D.distR s (v.1 y) (fun j => (a j).1 y)))

def ev (b : Bool) (B : Cat T Y) (D : Cat T Z) (y : Y) :
    Act (internal b B D) D (fun F => F.obj y) where
  map a := a.1 y
  ord h := h y
  op _ _ := rfl
  one _ := rfl
  mul _ _ := rfl

theorem closed (b : Bool) (B : Cat T Y) (D : Cat T Z) : Closed b B D := by
  refine ⟨internal b B D, ev b B D, fun _ _ _ _ => Iff.rfl, ?_, ?_⟩
  · intro F G a
    constructor
    · intro h
      exact ⟨⟨a,h⟩, fun _ => rfl, fun v hv => Subtype.ext (funext hv)⟩
    · rintro ⟨u,hu,_⟩
      have he : u.1 = a := funext hu
      rw [← he]
      intro x y v
      exact u.2 v
  · intro W A f p
    constructor
    · intro h
      let F : Act A (internal b B D) f :=
        { map := fun u => ⟨fun y => (p y).map u,h u⟩
          ord := fun k y => (p y).ord k
          op := fun s a => Subtype.ext (funext (fun y => (p y).op s a))
          one := fun x => Subtype.ext (funext (fun y => (p y).one x))
          mul := fun a v => Subtype.ext (funext (fun y => (p y).mul a v)) }
      refine ⟨F, by intro y x z u; rfl, ?_⟩
      intro G he
      apply actExt
      intro x x' u
      exact Subtype.ext (funext (fun y => he y u))
    · rintro ⟨F,h,_⟩ x x' u
      have he : (F.map u).1 = (fun y => (p y).map u) := funext fun y => h y u
      rw [← he]
      intro i j v
      exact (F.map u).2 v

end ClosedHom

-- A family of probes for a signature of generating arrows. Its index
-- may be large. The arrow types of the resulting category stay small.
structure Probes (T : Theory) {X : Type} (R : X → X → Type) where
  I : Type 1
  Y : I → Type
  D : ∀ i, Cat T (Y i)
  obj : ∀ i, X → Y i
  gen : ∀ i {x y}, R x y → (D i).H (obj i x) (obj i y)

inductive Tree (T : Theory) {X : Type} (R : X → X → Type) : X → X → Type
  | edge {x y} (r : R x y) : Tree T R x y
  | id (x) : Tree T R x x
  | comp {x y z} (a : Tree T R x y) (c : Tree T R y z) : Tree T R x z
  | symb {x y} (s : T.L.symbol) (a : T.L.ar s → Tree T R x y) : Tree T R x y

namespace Probes

variable {R : X → X → Type} (P : Probes T R) {x y z : X}

def eval (i : P.I) {x y : X} : Tree T R x y → (P.D i).H (P.obj i x) (P.obj i y)
  | .edge r => P.gen i r
  | .id _ => (P.D i).one _
  | .comp a c => (P.D i).mul (eval i a) (eval i c)
  | .symb s a => (P.D i).op s (fun j => eval i (a j))

def eqv (x y : X) : Setoid (Tree T R x y) where
  r u v := ∀ i, P.eval i u = P.eval i v
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h k i => (h i).trans (k i)⟩

def Q (x y : X) := Quotient (P.eqv x y)

def classOf (a : Tree T R x y) : P.Q x y := Quotient.mk _ a

def read (i : P.I) (a : P.Q x y) : (P.D i).H (P.obj i x) (P.obj i y) :=
  Quotient.lift (s := P.eqv x y) (P.eval i) (fun _ _ h => h i) a

theorem readMk (i : P.I) (a : Tree T R x y) : P.read i (P.classOf a) = P.eval i a := rfl

theorem joint {a c : P.Q x y} (h : ∀ i, P.read i a = P.read i c) : a = c := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction c using Quotient.inductionOn with
    | h c => exact Quotient.sound h

def shadow (a : P.Q x y) : Tree T R x y := Quotient.out a

theorem recover (a : P.Q x y) : P.classOf (P.shadow a) = a := Quotient.out_eq a

theorem shadowRead (i : P.I) (a : P.Q x y) : P.eval i (P.shadow a) = P.read i a :=
  congrArg (P.read i) (P.recover a)

def comp (a : P.Q x y) (c : P.Q y z) : P.Q x z :=
  P.classOf (.comp (P.shadow a) (P.shadow c))

def symb (s : T.L.symbol) (a : T.L.ar s → P.Q x y) : P.Q x y :=
  P.classOf (.symb s (fun j => P.shadow (a j)))

theorem readComp (i : P.I) (a : P.Q x y) (c : P.Q y z) :
    P.read i (P.comp a c) = (P.D i).mul (P.read i a) (P.read i c) := by
  simp only [comp, readMk, eval, shadowRead]

theorem readOp (i : P.I) (s : T.L.symbol) (a : T.L.ar s → P.Q x y) :
    P.read i (P.symb s a) = (P.D i).op s (fun j => P.read i (a j)) := by
  simp only [symb, readMk, eval, shadowRead]

def build : Cat T X where
  H := P.Q
  le a c := ∀ i, (P.D i).le (P.read i a) (P.read i c)
  op := P.symb
  one x := P.classOf (.id x)
  mul := P.comp
  refl _ i := (P.D i).refl _
  trans h k i := (P.D i).trans (h i) (k i)
  antisymm h k := P.joint fun i => (P.D i).antisymm (h i) (k i)
  ord s a c h i := by
    rw [readOp, readOp]
    exact (P.D i).ord s _ _ (fun j => h j i)
  entropic s t a := by
    apply P.joint
    intro i
    simp only [readOp]
    exact (P.D i).entropic s t (fun j k => P.read i (a j k))
  law := by
    intro x y j v i
    have hw := words (p := P.symb) (q := (P.D i).op) (P.read i) (P.readOp i) v
    rw [hw,hw]
    exact (P.D i).law j (fun k => P.read i (v k))
  left a := by
    apply P.joint
    intro i
    rw [readComp]
    exact (P.D i).left _
  right a := by
    apply P.joint
    intro i
    rw [readComp]
    exact (P.D i).right _
  assoc a c d := by
    apply P.joint
    intro i
    simp only [readComp]
    exact (P.D i).assoc _ _ _
  mono h k i := by
    rw [readComp, readComp]
    exact (P.D i).mono (h i) (k i)
  distL s a c := by
    apply P.joint
    intro i
    simp only [readComp, readOp]
    exact (P.D i).distL s _ _
  distR s a c := by
    apply P.joint
    intro i
    simp only [readComp, readOp]
    exact (P.D i).distR s _ _

def out (i : P.I) : Act P.build (P.D i) (P.obj i) where
  map := P.read i
  ord h := h i
  op := P.readOp i
  one _ := rfl
  mul := P.readComp i

def edge (r : R x y) : P.build.H x y := P.classOf (.edge r)

theorem fromEdges (K : ∀ {x y}, P.build.H x y → Prop)
    (e : ∀ {x y} (r : R x y), K (P.edge r))
    (l : ∀ x, K (P.build.one x))
    (m : ∀ {x y z} (u : P.build.H x y) (v : P.build.H y z),
      K u → K v → K (P.build.mul u v))
    (o : ∀ {x y} s (a : T.L.ar s → P.build.H x y),
      (∀ j, K (a j)) → K (P.build.op s a))
    {x y} (a : P.build.H x y) : K a := by
  have aux {x y} (t : Tree T R x y) : K (P.classOf t) := by
    induction t with
    | edge r => exact e r
    | id x => exact l x
    | comp u v hu hv =>
      have he : P.classOf (.comp u v) = P.build.mul (P.classOf u) (P.classOf v) :=
        P.joint fun i => (P.readComp i (P.classOf u) (P.classOf v)).symm
      rw [he]
      exact m _ _ hu hv
    | symb s a ha =>
      have he : P.classOf (.symb s a) = P.build.op s (fun j => P.classOf (a j)) :=
        P.joint fun i => (P.readOp i s (fun j => P.classOf (a j))).symm
      rw [he]
      exact o s _ ha
  have h := aux (P.shadow a)
  exact Eq.mp (congrArg (fun t : P.build.H x y => K t) (P.recover a)) h

theorem determine {f : X → Z} (F G : Act P.build D f)
    (h : ∀ {x y} (r : R x y), F.map (P.edge r) = G.map (P.edge r)) : F = G := by
  apply actExt
  refine P.fromEdges (fun u => F.map u = G.map u) h ?_ ?_ ?_
  · intro x
    exact (F.one x).trans (G.one x).symm
  · intro x y z u v hu hv
    rw [F.mul,G.mul,hu,hv]
  · intro x y s a ha
    rw [F.op,G.op]
    exact congrArg (D.op s) (funext ha)

theorem detect {b : Bool} {f g : X → Z} (F : Act P.build D f) (G : Act P.build D g)
    (a : ∀ x, D.H (f x) (g x))
    (h : ∀ {x y} (r : R x y), test b F G a (P.edge r)) : Cell b F G a := by
  refine P.fromEdges (fun u => test b F G a u) h ?_ ?_ ?_
  · intro x
    unfold test
    rw [F.one,G.one,D.left,D.right]
    exact dr _
  · intro x y z u v hu hv
    unfold test
    rw [F.mul,G.mul,D.assoc]
    refine dt (dm (dr _) hv) ?_
    rw [← D.assoc, ← D.assoc]
    exact dm hu (dr _)
  · intro x y s p hp
    unfold test
    rw [F.op,G.op,D.distL,D.distR]
    exact dop _ _ _ hp

end Probes

structure ObjectProbe (T : Theory) where
  Y : Type
  D : Cat T Y
  f : Unit → Y

def trivial (T : Theory) : Probes T (fun _ _ : Unit => Empty) where
  I := ObjectProbe T
  Y := ObjectProbe.Y
  D := ObjectProbe.D
  obj := ObjectProbe.f
  gen := fun _ {_ _} r => r.elim

theorem unit (T : Theory) : Nullary T := by
  let P := trivial T
  refine ⟨P.build, ?_⟩
  intro Z D
  constructor
  · intro f
    exact ⟨P.out ⟨Z,D,f⟩, True.intro,
      fun g _ => P.determine g _ (fun r => r.elim)⟩
  · intro d f g F G a
    exact P.detect F G a (fun r => r.elim)

inductive Axis (A : Cat T X) (B : Cat T Y) : X × Y → X × Y → Type
  | h (y : Y) {x z : X} (u : A.H x z) : Axis A B (x,y) (z,y)
  | v (x : X) {y z : Y} (u : B.H y z) : Axis A B (x,y) (x,z)

structure Box (A : Cat T X) (B : Cat T Y) where
  W : Type
  D : Cat T W
  f : X × Y → W
  p : ∀ y, Act A D (fun x => f (x,y))
  q : ∀ x, Act B D (fun y => f (x,y))
  good : Grid A B D f p q

def grids (A : Cat T X) (B : Cat T Y) : Probes T (Axis A B) where
  I := Box A B
  Y := Box.W
  D := Box.D
  obj := Box.f
  gen := fun r {_ _} a => match a with
    | .h y u => (r.p y).map u
    | .v x u => (r.q x).map u

def across (A : Cat T X) (B : Cat T Y) (y : Y) :
    Act A (grids A B).build (fun x => (x,y)) where
  map u := (grids A B).edge (.h y u)
  ord h (i : Box A B) := (i.p y).ord h
  op s a := (grids A B).joint fun (i : Box A B) =>
    ((i.p y).op s a).trans ((grids A B).readOp i s
      (fun j => (grids A B).edge (.h y (a j)))).symm
  one x := (grids A B).joint fun (i : Box A B) => (i.p y).one x
  mul u v := (grids A B).joint fun (i : Box A B) =>
    ((i.p y).mul u v).trans ((grids A B).readComp i
      ((grids A B).edge (.h y u)) ((grids A B).edge (.h y v))).symm

def down (A : Cat T X) (B : Cat T Y) (x : X) :
    Act B (grids A B).build (fun y => (x,y)) where
  map u := (grids A B).edge (.v x u)
  ord h (i : Box A B) := (i.q x).ord h
  op s a := (grids A B).joint fun (i : Box A B) =>
    ((i.q x).op s a).trans ((grids A B).readOp i s
      (fun j => (grids A B).edge (.v x (a j)))).symm
  one y := (grids A B).joint fun (i : Box A B) => (i.q x).one y
  mul u v := (grids A B).joint fun (i : Box A B) =>
    ((i.q x).mul u v).trans ((grids A B).readComp i
      ((grids A B).edge (.v x u)) ((grids A B).edge (.v x v))).symm

theorem compare (A : Cat T X) (B : Cat T Y) :
    Grid A B (grids A B).build id (across A B) (down A B) := by
  intro x x' y y' u v i
  have h := (grids A B).readComp i ((down A B x).map v) ((across A B y').map u)
  have k := (grids A B).readComp i ((across A B y).map u) ((down A B x').map v)
  change ((grids A B).D i).le
    ((grids A B).read i ((grids A B).comp ((down A B x).map v) ((across A B y').map u)))
    ((grids A B).read i ((grids A B).comp ((across A B y).map u) ((down A B x').map v)))
  rw [h,k]
  exact (show Box A B from i).good u v

theorem represent (A : Cat T X) (B : Cat T Y) : Tensor A B := by
  let P := grids A B
  refine ⟨P.build, across A B, down A B, compare A B, ?_, ?_⟩
  · intro W D f p q
    constructor
    · intro h
      let i : Box A B := ⟨W,D,f,p,q,h⟩
      refine ⟨P.out i, ?_, ?_⟩
      · constructor <;> intro _ _ _ _ <;> rfl
      · rintro G ⟨hp,hq⟩
        apply P.determine
        intro x y r
        cases r with
        | h y u => exact hp y u
        | v x u => exact hq x u
    · rintro ⟨F,⟨hp,hq⟩,_⟩ x x' y y' u v
      have hh := F.ord (compare A B u v)
      rw [F.mul,F.mul,hp,hq,hp,hq] at hh
      exact hh
  · intro W D w f g F G a
    constructor
    · intro h
      constructor <;> intro _ _ _ _ <;> apply h
    · rintro ⟨hp,hq⟩
      apply P.detect F G a
      intro x y r
      cases r with
      | h y u => exact hp y u
      | v x u => exact hq x u

end Directed
end

theorem OMA.solution : type_of% @OMA.S_mo_500265.main := by
  intro T
  exact ⟨Directed.unit T, fun A B => Directed.represent A B,
    fun B D => ⟨Directed.closed true B D, Directed.closed false B D⟩⟩
