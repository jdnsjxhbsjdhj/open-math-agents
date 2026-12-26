import Mathlib

/-!
# The granny knot and the square knot have isomorphic fundamental bikeis

Source: https://mathoverflow.net/questions/348055

The post asks when two knots have isomorphic fundamental bikeis, and in particular
(Q1) whether two knots can have isomorphic fundamental bikeis without having isomorphic
fundamental biquandles, and (Q2) whether two knots can have isomorphic fundamental keis without
having isomorphic fundamental bikeis.

`main` settles the algebraic side of Q1 with the pair named in the post: the standard diagrams of
the granny knot and of the square knot have the same fundamental bikei. By the two results quoted
in the post (the fundamental quandles of these two knots are not isomorphic, and by Ishikawa the
fundamental biquandles of two knots are isomorphic exactly when their fundamental quandles are),
the answer to Q1 is yes. Q2 is not addressed.

Conventions.
* `Bikei X` is a bikei (involutory biquandle) structure on `X` in the sense of Aksoy and Nelson
  and of the book of Elhamdadi and Nelson: two binary operations `und` (pass under) and `ovr` (pass over) with the
  eight identities listed in the structure.
* An unoriented diagram with semiarcs labelled by `S` is a list of crossings. A crossing is a
  4-tuple `(a, b, c, d)` listing its four semiarcs counterclockwise, starting from a semiarc of
  the strand that passes under: `a` and `c` belong to the under strand, `b` and `d` to the over
  strand. A colouring `col` by a bikei has to satisfy `col c = und (col a) (col b)` and
  `col d = ovr (col b) (col a)` at every crossing.
* `reflect` is the same crossing seen in a mirror (the cyclic order is reversed). Part 1 of
  `main` says that the colouring condition of a crossing and of its reflection are equivalent, so
  the convention above does not depend on the handedness chosen for it; part 2 is the same for
  whole diagrams with any set of crossings reflected.
* `IsFundamental B D i` says that the bikei `B` with the labelling `i` of the semiarcs is the
  fundamental bikei of `D`: `i` is a colouring and every colouring of `D` by a bikei factors
  uniquely through `i` by a bikei homomorphism (the bikei presented by the semiarcs and the
  crossing relations).
* `granny` is the connected sum of two copies of the trefoil diagram with planar diagram code
  X[1,5,2,4] X[3,1,4,6] X[5,3,6,2] (labels shifted to start at 0, the second copy on the labels
  6 to 11, the two copies joined along the edges 5 and 11). `square` is the same with the second
  copy reflected in the plane, which is a diagram of the connected sum of a trefoil with its
  mirror image. That these two lists are diagrams of the granny knot and of the square knot is a
  topological fact about the codes and is not part of the Lean statement.

Parts 3 and 4 of `main`: there is a bikei that is fundamental for both diagrams at once, and any
fundamental bikei of `granny` is isomorphic to any fundamental bikei of `square` by an isomorphism
matching the semiarc labels. Part 5 records that this common bikei is not degenerate: the classes
of the semiarcs 0, 1 and 3 are pairwise different in it.
-/

namespace OMA.S_mo_348055

/-- A bikei (involutory biquandle) structure on `X`. -/
structure Bikei (X : Type) where
  und : X → X → X
  ovr : X → X → X
  under_self : ∀ x, und x x = ovr x x
  under_over : ∀ x y, und x (ovr y x) = und x y
  over_under : ∀ x y, ovr x (und y x) = ovr x y
  under_under : ∀ x y, und (und x y) y = x
  over_over : ∀ x y, ovr (ovr x y) y = x
  exch_uu : ∀ x y z, und (und x y) (und z y) = und (und x z) (ovr y z)
  exch_uo : ∀ x y z, ovr (und x y) (und z y) = und (ovr x z) (ovr y z)
  exch_oo : ∀ x y z, ovr (ovr x y) (ovr z y) = ovr (ovr x z) (und y z)

/-- The crossing `(a, b, c, d)` seen in a mirror: the cyclic order of its semiarcs is reversed. -/
def reflect {S : Type} (x : S × S × S × S) : S × S × S × S :=
  (x.1, x.2.2.2, x.2.2.1, x.2.1)

/-- `col` is a colouring of the diagram `D` by the bikei `B`. -/
def IsColouring {S X : Type} (B : Bikei X) (D : List (S × S × S × S)) (col : S → X) : Prop :=
  ∀ x ∈ D, col x.2.2.1 = B.und (col x.1) (col x.2.1) ∧
    col x.2.2.2 = B.ovr (col x.2.1) (col x.1)

/-- `f` is a homomorphism of bikeis. -/
def IsHom {X Y : Type} (BX : Bikei X) (BY : Bikei Y) (f : X → Y) : Prop :=
  (∀ x y, f (BX.und x y) = BY.und (f x) (f y)) ∧
    (∀ x y, f (BX.ovr x y) = BY.ovr (f x) (f y))

/-- `B` with the labelling `i` is the fundamental bikei of the diagram `D`. -/
def IsFundamental {S X : Type} (B : Bikei X) (D : List (S × S × S × S)) (i : S → X) : Prop :=
  IsColouring B D i ∧
    ∀ (Y : Type) (BY : Bikei Y) (col : S → Y), IsColouring BY D col →
      ∃! f : X → Y, IsHom B BY f ∧ ∀ s, f (i s) = col s

/-- A diagram of the granny knot (trefoil sum trefoil), 6 crossings and 12 semiarcs. -/
def granny : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [(0, 4, 1, 3), (2, 0, 3, 11), (4, 2, 5, 1), (6, 10, 7, 9), (8, 6, 9, 5), (10, 8, 11, 7)]

/-- A diagram of the square knot (trefoil sum mirror trefoil): the last three crossings of
`granny` are reflected. -/
def square : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [(0, 4, 1, 3), (2, 0, 3, 11), (4, 2, 5, 1), (6, 9, 7, 10), (8, 5, 9, 6), (10, 7, 11, 8)]

theorem main :
    (∀ (X : Type) (B : Bikei X) (a b c d : X),
      (c = B.und a b ∧ d = B.ovr b a) ↔ (c = B.und a d ∧ b = B.ovr d a)) ∧
    (∀ (S X : Type) (B : Bikei X) (D : List (S × S × S × S)) (flip : S × S × S × S → Bool)
        (col : S → X),
      IsColouring B (D.map (fun x => if flip x = true then reflect x else x)) col ↔
        IsColouring B D col) ∧
    (∃ (X : Type) (B : Bikei X) (i : Fin 12 → X),
      IsFundamental B granny i ∧ IsFundamental B square i) ∧
    (∀ (X Y : Type) (BX : Bikei X) (BY : Bikei Y) (i : Fin 12 → X) (k : Fin 12 → Y),
      IsFundamental BX granny i → IsFundamental BY square k →
        ∃ e : X ≃ Y, IsHom BX BY e ∧ ∀ s, e (i s) = k s) ∧
    (∀ (X : Type) (B : Bikei X) (i : Fin 12 → X), IsFundamental B granny i →
      i 0 ≠ i 1 ∧ i 1 ≠ i 3 ∧ i 0 ≠ i 3) := by
  sorry

end OMA.S_mo_348055
