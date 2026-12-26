import Mathlib

/-!
# Initial segments of coherent sequences of measures with small orders are coherent in inner models

Source: https://mathoverflow.net/questions/392085
Credit: @Kay0k1

Let V = L[U] for a coherent sequence U of normal measures, and let U|d be the initial segment of U of the measures on
ordinals below d.  The post asks whether U|d is coherent in L[U|d].  The difficulty is that the ultrapowers of the smaller
model are formed with fewer functions.

main proves: the answer is yes if the orders are small, namely if every b < o(g), for g < d, has an injection into g which
belongs to the smaller model W.  In other words, o(g) is at most the successor cardinal of g computed in W.  This holds
for every inner model W containing the order function restricted to d, in particular for L[U|d], and V may be any universe in
which U|d is a coherent sequence of normal measures.  The case o(g) at most g + 1 is included.

Proof.  An injection e of b into g gives the canonical function a to the order type of the members of b which e maps below a.  By
normality it represents b in the ultrapower by every normal measure on g, both for all functions of V and for the functions of W.
So W has representatives for all ordinals below the order, the value of o in the two ultrapowers is the same, and the measures
represented by the canonical functions are the right ones.

Conventions.  Coherence is stated by means of the theorem of Los: val U Fn f is the ordinal represented by f in the ultrapower
by U formed with functions from Fn, defined as the rank of f.  The normal measures on g are U g b for b < o g.  Measures of W
are the intersections with W of the measures of V.  InnerModel lists the two closure properties of W which are used: they hold in
all transitive models of ZF which contain the ordinals and the order function restricted to d.
Scope: nothing is claimed if o(g) is larger than the successor of g in W for some g < d.  The iteration argument
suggested in the post is not carried out.
-/

namespace OMA.S_mo_392085

/-- The ordinals. -/
abbrev Or : Type 1 := Ordinal.{0}

/-- U is a normal measure on g, for an uncountable ordinal g.  Sets of ordinals are identified if they have the same
trace on g. -/
structure IsNormal (g : Or) (U : Set (Set Or)) : Prop where
  uncountable : Ordinal.omega0 < g
  trace : ∀ X, X ∈ U ↔ X ∩ Set.Iio g ∈ U
  up : ∀ X ∈ U, ∀ Y, X ⊆ Y → Y ∈ U
  inter : ∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U
  ultra : ∀ X, X ∈ U ∨ Xᶜ ∈ U
  empty : ∅ ∉ U
  tail : ∀ x < g, Set.Ioi x ∈ U
  normal : ∀ X ∈ U, ∀ h : Or → Or, (∀ a ∈ X, h a < a) → ∃ x, {a | a ∈ X ∧ h a = x} ∈ U

/-- The order of the ultrapower on representing functions from Fn. -/
def Lt (U : Set (Set Or)) (Fn : Set (Or → Or)) (f f' : Or → Or) : Prop :=
  f ∈ Fn ∧ f' ∈ Fn ∧ {a | f a < f' a} ∈ U

open Classical in
/-- The ordinal represented by f in the ultrapower by U formed with functions from Fn: the rank of f.  It is a member of the
next universe. -/
noncomputable def val (U : Set (Set Or)) (Fn : Set (Or → Or)) (f : Or → Or) : Ordinal.{1} :=
  if h : WellFounded (Lt U Fn) then (h.apply f).rank else 0

/-- The sequence U of measures with order function o, restricted to indices below d, is coherent in the model whose functions
from g to the ordinals are Fn g and whose subsets of g are Sets g.  If j is the ultrapower by U g b, this says
that the order of j(U) at g is b, and that the b'-th measure of j(U) on g is U g b' for b' < b.  By the theorem of Los these
are the function o and the measures represented by functions a to U a (f a). -/
def Coherent (d : Or) (o : Or → Or) (U : Or → Or → Set (Set Or)) (Fn : Or → Set (Or → Or)) (Sets : Or → Set (Set Or)) :
    Prop :=
  ∀ g < d, ∀ b < o g, val (U g b) (Fn g) o = Ordinal.lift.{1} b ∧
    ∀ b' < b, ∃ f ∈ Fn g, val (U g b) (Fn g) f = Ordinal.lift.{1} b' ∧
      ∀ X ∈ Sets g, (X ∈ U g b' ↔ {a | X ∩ Set.Iio a ∈ U a (f a)} ∈ U g b)

/-- The restriction of f to g, as a set of pairs, belongs to the class W. -/
def FnIn (W : Set ZFSet.{0}) (g : Or) (f : Or → Or) : Prop :=
  ∃ w ∈ W, ∀ z, z ∈ w ↔ ∃ a < g, z = ZFSet.pair a.toZFSet (f a).toZFSet

/-- The set of all members of X below g belongs to the class W. -/
def SetIn (W : Set ZFSet.{0}) (g : Or) (X : Set Or) : Prop :=
  ∃ w ∈ W, ∀ z, z ∈ w ↔ ∃ a < g, a ∈ X ∧ z = a.toZFSet

/-- The order type of a bounded set of ordinals: the least r such that S has an increasing map into r. -/
noncomputable def otp (S : Set Or) : Or := sInf {r | ∃ h : Or → Or, StrictMonoOn h S ∧ ∀ x ∈ S, h x < r}

/-- For an injection e of b into g, the function sending a < g to the order type of the elements of b mapped below a. -/
noncomputable def canon (e : Or → Or) (b a : Or) : Or := otp {x | x < b ∧ e x < a}

/-- The properties of the inner model W which are used.  They hold in each transitive model of ZF containing the ordinals and
the function o restricted to d: the function canon is defined by recursion. -/
structure InnerModel (W : Set ZFSet.{0}) (d : Or) (o : Or → Or) : Prop where
  order : ∀ g < d, FnIn W g o
  recursion : ∀ g < d, ∀ b e, FnIn W b e → Set.InjOn e (Set.Iio b) → (∀ x < b, e x < g) →
    ∀ c ≤ b, FnIn W g (canon e c)

theorem main :     ∀ (d : Or) (o : Or → Or) (U : Or → Or → Set (Set Or)), (∀ g < d, ∀ b < o g, IsNormal g (U g b)) →
      Coherent d o U (fun _ => Set.univ) (fun _ => Set.univ) →
      ∀ W : Set ZFSet.{0}, InnerModel W d o →
        (∀ g < d, ∀ b < o g, ∃ e, FnIn W b e ∧ Set.InjOn e (Set.Iio b) ∧ ∀ x < b, e x < g) →
        Coherent d o U (fun g => {f | FnIn W g f}) fun g => {X | SetIn W g X} := by
  sorry

end OMA.S_mo_392085
