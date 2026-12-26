import Mathlib

/-!
# Functoriality of Pull-Push Along Correspondences via Beck–Chevalley Base Change

Source: https://mathoverflow.net/questions/139231

In MathOverflow question 139231, the author considers correspondences
`X_in ←[i_in] X →[i_out] X_out`, composed by pullback, together with pull-push
operations `(i_out)_! ∘ (i_in)^*` on a cohomology theory `E`, and asks when this
construction extends to a functor from correspondences to abelian groups.

This statement formalizes the exact algebraic theorem governing functoriality of
pull-push on the category of correspondences `Span(Type u)` (and its finite-type
linearization / incidence-matrix model):
1. The category `SpanObj` of types `X : Type u` with morphisms `X ⟶ Y` given by
   isomorphism classes of spans `X ←[l] S →[r] Y` (composed via fiber products
   `S ×_Y T = { p : S × T // r₁ p.1 = l₂ p.2 }`) is a genuine category with an
   involution (dagger) `spanDag` sending `(S, l, r)` to `(S, r, l)` that fixes
   objects, satisfies `(S†)† = S`, and reverses composition `(S ≫ T)† = T† ≫ S†`.
2. **Beck–Chevalley functoriality**: given a family of abelian groups `M X` with
   contravariant pullbacks `pull f : M Y →+ M X` and covariant pushforwards
   `push f : M X →+ M Y` satisfying functoriality, `push e ∘ pull e = id` for
   every bijection `e`, and the Beck–Chevalley base-change law on every fiber
   product square (`push p₂ ∘ pull p₁ = pull l₂ ∘ push r₁`), the pull-push
   assignment `pullPush (S, l, r) = push r ∘ pull l` descends to isomorphism
   classes of spans and satisfies `pullPush (𝟙 X) = id` and
   `pullPush (S ≫ T) = pullPush T ∘ pullPush S`.
3. **Finite-type instance (counting pull-push)**: on finite types `X : Fintype`,
   `M X = X → ℤ` with `pull f α x = α (f x)` and `push f β y = ∑_{f x = y} β x`
   satisfies all Beck–Chevalley axioms and induces the matrix-composition law
   for finite correspondences.

What is not stated: the geometric construction of `E`-orientations for
generalized cohomology theories on manifolds or cobordism categories.

Credit: @yhay81
-/

namespace OMA.S_mo_139231

open CategoryTheory

universe u

/-- A span (correspondence) `X ←[left] S →[right] Y` in `Type u`. -/
structure RawSpan (X Y : Type u) where
  S : Type u
  left : S → X
  right : S → Y

/-- Isomorphism of spans over `X` and `Y`. -/
def SpanIso {X Y : Type u} (A B : RawSpan X Y) : Prop :=
  ∃ e : A.S ≃ B.S, (∀ s, B.left (e s) = A.left s) ∧ (∀ s, B.right (e s) = A.right s)

/-- Setoid of spans modulo isomorphism. -/
def spanSetoid (X Y : Type u) : Setoid (RawSpan X Y) where
  r := SpanIso
  iseqv :=
    { refl := fun A => ⟨Equiv.refl A.S, fun _ => rfl, fun _ => rfl⟩
      symm := fun {A B} ⟨e, hl, hr⟩ =>
        ⟨e.symm, fun s => by simpa using (hl (e.symm s)).symm,
          fun s => by simpa using (hr (e.symm s)).symm⟩
      trans := fun {A B C} ⟨e₁, hl₁, hr₁⟩ ⟨e₂, hl₂, hr₂⟩ =>
        ⟨e₁.trans e₂, fun s => (hl₂ (e₁ s)).trans (hl₁ s),
          fun s => (hr₂ (e₁ s)).trans (hr₁ s)⟩ }

/-- Fiber-product composition of spans `X ← S → Y` and `Y ← T → Z`. -/
def RawSpan.comp {X Y Z : Type u} (A : RawSpan X Y) (B : RawSpan Y Z) : RawSpan X Z where
  S := { p : A.S × B.S // A.right p.1 = B.left p.2 }
  left p := A.left p.1.1
  right p := B.right p.1.2

/-- Identity span `X ←[id] X →[id] X`. -/
def RawSpan.idSpan (X : Type u) : RawSpan X X := ⟨X, id, id⟩

/-- Transpose (dagger) of a span `X ← S → Y` to `Y ← S → X`. -/
def RawSpan.dag {X Y : Type u} (A : RawSpan X Y) : RawSpan Y X := ⟨A.S, A.right, A.left⟩

/-- Objects of the category of correspondences `Span(Type u)`. -/
def SpanObj : Type (u + 1) := Type u

/-- Wrap a type as an object of `SpanObj`. -/
def SpanObj.mk (X : Type u) : SpanObj := X

/-- Unwrap an object of `SpanObj`. -/
def SpanObj.val (X : SpanObj.{u}) : Type u := X

instance spanCategory : Category.{u + 1} SpanObj.{u} where
  Hom X Y := Quotient (spanSetoid (SpanObj.val X) (SpanObj.val Y))
  id X := Quotient.mk _ (RawSpan.idSpan (SpanObj.val X))
  comp := Quotient.lift₂ (fun A B => Quotient.mk _ (A.comp B)) (by
    rintro A₁ B₁ A₂ B₂ ⟨eA, hAl, hAr⟩ ⟨eB, hBl, hBr⟩
    apply Quotient.sound
    refine ⟨
      { toFun := fun p => ⟨(eA p.1.1, eB p.1.2), by rw [hAr, hBl, p.2]⟩
        invFun := fun p => ⟨(eA.symm p.1.1, eB.symm p.1.2), by
          have h1 : A₁.right (eA.symm p.1.1) = A₂.right p.1.1 := by simpa using (hAr (eA.symm p.1.1)).symm
          have h2 : B₁.left (eB.symm p.1.2) = B₂.left p.1.2 := by simpa using (hBl (eB.symm p.1.2)).symm
          rw [h1, h2, p.2]⟩
        left_inv := fun p => Subtype.ext (Prod.ext (eA.symm_apply_apply _) (eB.symm_apply_apply _))
        right_inv := fun p => Subtype.ext (Prod.ext (eA.apply_symm_apply _) (eB.apply_symm_apply _)) },
      fun p => hAl p.1.1,
      fun p => hBr p.1.2⟩)
  id_comp := by
    intro X Y f; induction f using Quotient.inductionOn with | h A =>
    apply Quotient.sound
    refine ⟨
      { toFun := fun p => p.1.2
        invFun := fun s => ⟨(A.left s, s), rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl)
        right_inv := fun _ => rfl },
      fun p => p.2.symm,
      fun _ => rfl⟩
  comp_id := by
    intro X Y f; induction f using Quotient.inductionOn with | h A =>
    apply Quotient.sound
    refine ⟨
      { toFun := fun p => p.1.1
        invFun := fun s => ⟨(s, A.right s), rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
        right_inv := fun _ => rfl },
      fun _ => rfl,
      fun p => p.2⟩
  assoc := by
    intro W X Y Z f g h
    induction f using Quotient.inductionOn with | h A =>
    induction g using Quotient.inductionOn with | h B =>
    induction h using Quotient.inductionOn with | h C =>
    apply Quotient.sound
    refine ⟨
      { toFun := fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
        invFun := fun p => ⟨(⟨(p.1.1, p.1.2.1.1), p.2⟩, p.1.2.1.2), p.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl },
      fun _ => rfl,
      fun _ => rfl⟩

/-- Dagger (transpose) on morphisms of `SpanObj`. -/
def spanDag {X Y : SpanObj.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  Quotient.lift (fun A => Quotient.mk _ A.dag) (by
    rintro A B ⟨e, hl, hr⟩
    exact Quotient.sound ⟨e, hr, hl⟩) f

/-- A pull-push (Beck–Chevalley) bivariant theory valued in abelian groups. -/
structure PullPushTheory where
  M : Type u → Type u
  [inst : ∀ X, AddCommGroup (M X)]
  pull : ∀ {X Y : Type u}, (X → Y) → (M Y →+ M X)
  push : ∀ {X Y : Type u}, (X → Y) → (M X →+ M Y)
  pull_id : ∀ X, pull (id : X → X) = AddMonoidHom.id (M X)
  pull_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z), pull (g ∘ f) = (pull f).comp (pull g)
  push_id : ∀ X, push (id : X → X) = AddMonoidHom.id (M X)
  push_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z), push (g ∘ f) = (push g).comp (push f)
  push_pull_equiv : ∀ {X Y : Type u} (e : X ≃ Y), (push e).comp (pull e) = AddMonoidHom.id (M Y)
  beck_chevalley : ∀ {S T Y : Type u} (r : S → Y) (l : T → Y),
    (push (fun p : { q : S × T // r q.1 = l q.2 } => p.1.2)).comp
      (pull (fun p : { q : S × T // r q.1 = l q.2 } => p.1.1)) =
    (pull l).comp (push r)

instance pullPushInst (E : PullPushTheory.{u}) (X : Type u) : AddCommGroup (E.M X) := E.inst X

/-- Pull-push operator `r_! ∘ l^*` on a raw span. -/
def rawPullPush (E : PullPushTheory.{u}) {X Y : Type u} (A : RawSpan X Y) :
    E.M X →+ E.M Y :=
  (E.push A.right).comp (E.pull A.left)

/-- Finite pullback `(f^* α)(x) = α(f x)` on `X → ℤ`. -/
def finPull {X Y : Type 0} (f : X → Y) : (Y → ℤ) →+ (X → ℤ) where
  toFun α x := α (f x)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Finite pushforward `(f_! β)(y) = ∑_{f x = y} β(x)` on `X → ℤ`. -/
noncomputable def finPush {X Y : Type 0} [Fintype X] [DecidableEq Y]
    (f : X → Y) : (X → ℤ) →+ (Y → ℤ) where
  toFun β y := ∑ x ∈ Finset.univ.filter (fun x => f x = y), β x
  map_zero' := by funext _; simp
  map_add' _ _ := by funext _; simp [Finset.sum_add_distrib]

theorem main : (∀ {X Y : SpanObj.{u}} (f : X ⟶ Y), spanDag (spanDag f) = f) ∧ (∀ {X Y Z : SpanObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), spanDag (f ≫ g) = spanDag g ≫ spanDag f) ∧ (∀ (E : PullPushTheory.{u}), (∀ {X Y : Type u} (A B : RawSpan X Y), SpanIso A B → rawPullPush E A = rawPullPush E B) ∧ (∀ X : Type u, rawPullPush E (RawSpan.idSpan X) = AddMonoidHom.id (E.M X)) ∧ (∀ {X Y Z : Type u} (A : RawSpan X Y) (B : RawSpan Y Z), rawPullPush E (A.comp B) = (rawPullPush E B).comp (rawPullPush E A))) ∧ (∀ {S T Y : Type 0} [Fintype S] [Fintype T] [DecidableEq Y] [DecidableEq T] (r : S → Y) (l : T → Y) (α : S → ℤ) (t : T), (letI : Fintype { q : S × T // r q.1 = l q.2 } := inferInstance; finPush (fun p : { q : S × T // r q.1 = l q.2 } => p.1.2) (finPull (fun p : { q : S × T // r q.1 = l q.2 } => p.1.1) α) t) = finPull l (finPush r α) t) := by sorry

end OMA.S_mo_139231
