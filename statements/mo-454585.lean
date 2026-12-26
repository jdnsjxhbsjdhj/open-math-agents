import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Is a finite flat groupoid of affine schemes equivalent to an action groupoid?

Source: https://mathoverflow.net/questions/454585 (CC BY-SA).

Let `𝒳` be an algebraic stack with a finite locally free presentation `π : X → 𝒳` where `X` is an
affine scheme. Is it always possible to find a presentation `𝒳 = [Y / H]` where `Y` is an affine
scheme over some base scheme `S` and `H` is a finite locally free group scheme over `S` acting on
`Y` — equivalently, is every finite locally free groupoid of affine schemes Morita equivalent to an
action groupoid `[Y ×_S H ⇉ Y]` for some base scheme `S`, some affine `S`-scheme `Y`, and some
finite locally free group scheme `H` over `S`?
-/

namespace OMA.S_mo_454585

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- A ring homomorphism `φ : A →+* B` makes `B` a finite free `A`-module. -/
def IsFiniteFreeRingHom {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∃ (n : ℕ) (b : Fin n → B),
    Function.Bijective (fun c : Fin n → A => Finset.univ.sum fun i => φ (c i) * b i)

/-- A morphism of schemes `f : X ⟶ Z` is finite locally free if it is affine and `Z` admits an
affine open cover over which the pushforward of `𝒪_X` has finite free sections. -/
def IsFiniteLocallyFree {X Z : Scheme.{u}} (f : X ⟶ Z) : Prop :=
  IsAffineHom f ∧
    ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ IsAffineOpen U ∧ IsFiniteFreeRingHom (f.app U).hom

/-- A groupoid internal to the category of schemes. -/
structure SchemeGroupoid : Type (u + 1) where
  obj : Scheme.{u}
  mor : Scheme.{u}
  src : mor ⟶ obj
  tgt : mor ⟶ obj
  idMor : obj ⟶ mor
  inv : mor ⟶ mor
  comp : pullback src tgt ⟶ mor
  idMor_src : idMor ≫ src = 𝟙 obj
  idMor_tgt : idMor ≫ tgt = 𝟙 obj
  inv_src : inv ≫ src = tgt
  inv_tgt : inv ≫ tgt = src
  comp_src : comp ≫ src = pullback.snd src tgt ≫ src
  comp_tgt : comp ≫ tgt = pullback.fst src tgt ≫ tgt
  comp_assoc : ∀ {T : Scheme.{u}} (fg gh f_gh fg_h : T ⟶ pullback src tgt),
    fg ≫ pullback.snd src tgt = gh ≫ pullback.fst src tgt →
    f_gh ≫ pullback.fst src tgt = fg ≫ pullback.fst src tgt →
    f_gh ≫ pullback.snd src tgt = gh ≫ comp →
    fg_h ≫ pullback.fst src tgt = fg ≫ comp →
    fg_h ≫ pullback.snd src tgt = gh ≫ pullback.snd src tgt →
    fg_h ≫ comp = f_gh ≫ comp
  id_comp : ∀ {T : Scheme.{u}} (p : T ⟶ pullback src tgt),
    p ≫ pullback.fst src tgt = p ≫ pullback.snd src tgt ≫ tgt ≫ idMor →
    p ≫ comp = p ≫ pullback.snd src tgt
  comp_id : ∀ {T : Scheme.{u}} (p : T ⟶ pullback src tgt),
    p ≫ pullback.snd src tgt = p ≫ pullback.fst src tgt ≫ src ≫ idMor →
    p ≫ comp = p ≫ pullback.fst src tgt
  inv_comp : ∀ {T : Scheme.{u}} (p : T ⟶ pullback src tgt),
    p ≫ pullback.fst src tgt = p ≫ pullback.snd src tgt ≫ inv →
    p ≫ comp = p ≫ pullback.snd src tgt ≫ src ≫ idMor
  comp_inv : ∀ {T : Scheme.{u}} (p : T ⟶ pullback src tgt),
    p ≫ pullback.snd src tgt = p ≫ pullback.fst src tgt ≫ inv →
    p ≫ comp = p ≫ pullback.fst src tgt ≫ tgt ≫ idMor

/-- A group scheme over a base scheme `S`. -/
structure GroupScheme (S : Scheme.{u}) where
  carrier : Scheme.{u}
  π : carrier ⟶ S
  mul : pullback π π ⟶ carrier
  one : S ⟶ carrier
  inv : carrier ⟶ carrier
  mul_π : mul ≫ π = pullback.fst π π ≫ π
  one_π : one ≫ π = 𝟙 S
  inv_π : inv ≫ π = π
  mul_assoc : ∀ {T : Scheme.{u}} (ab bc a_bc ab_c : T ⟶ pullback π π),
    ab ≫ pullback.snd π π = bc ≫ pullback.fst π π →
    a_bc ≫ pullback.fst π π = ab ≫ pullback.fst π π →
    a_bc ≫ pullback.snd π π = bc ≫ mul →
    ab_c ≫ pullback.fst π π = ab ≫ mul →
    ab_c ≫ pullback.snd π π = bc ≫ pullback.snd π π →
    ab_c ≫ mul = a_bc ≫ mul
  one_mul : ∀ {T : Scheme.{u}} (p : T ⟶ pullback π π),
    p ≫ pullback.fst π π = p ≫ pullback.snd π π ≫ π ≫ one →
    p ≫ mul = p ≫ pullback.snd π π
  mul_one : ∀ {T : Scheme.{u}} (p : T ⟶ pullback π π),
    p ≫ pullback.snd π π = p ≫ pullback.fst π π ≫ π ≫ one →
    p ≫ mul = p ≫ pullback.fst π π
  inv_mul : ∀ {T : Scheme.{u}} (p : T ⟶ pullback π π),
    p ≫ pullback.fst π π = p ≫ pullback.snd π π ≫ inv →
    p ≫ mul = p ≫ pullback.snd π π ≫ π ≫ one
  mul_inv : ∀ {T : Scheme.{u}} (p : T ⟶ pullback π π),
    p ≫ pullback.snd π π = p ≫ pullback.fst π π ≫ inv →
    p ≫ mul = p ≫ pullback.fst π π ≫ π ≫ one

/-- A right action of an `S`-group scheme `H` on an `S`-scheme `(Y, πY)`. -/
structure GroupSchemeAction {S : Scheme.{u}} (H : GroupScheme S)
    {Y : Scheme.{u}} (πY : Y ⟶ S) where
  act : pullback πY H.π ⟶ Y
  act_π : act ≫ πY = pullback.fst πY H.π ≫ πY
  act_one : ∀ {T : Scheme.{u}} (p : T ⟶ pullback πY H.π),
    p ≫ pullback.snd πY H.π = p ≫ pullback.fst πY H.π ≫ πY ≫ H.one →
    p ≫ act = p ≫ pullback.fst πY H.π
  act_mul : ∀ {T : Scheme.{u}} (yh y_hh yh_h : T ⟶ pullback πY H.π)
      (hh : T ⟶ pullback H.π H.π),
    yh ≫ pullback.snd πY H.π = hh ≫ pullback.fst H.π H.π →
    yh_h ≫ pullback.fst πY H.π = yh ≫ act →
    yh_h ≫ pullback.snd πY H.π = hh ≫ pullback.snd H.π H.π →
    y_hh ≫ pullback.fst πY H.π = yh ≫ pullback.fst πY H.π →
    y_hh ≫ pullback.snd πY H.π = hh ≫ H.mul →
    yh_h ≫ act = y_hh ≫ act

/-- Predicate that a scheme groupoid `G` is the action groupoid `[Y ×_S H ⇉ Y]` of a right action
`a` of an `S`-group scheme `H` on an `S`-scheme `(Y, πY)`. -/
def IsActionGroupoid {S : Scheme.{u}} (H : GroupScheme S) {Y : Scheme.{u}} (πY : Y ⟶ S)
    (a : GroupSchemeAction H πY) (G : SchemeGroupoid.{u}) : Prop :=
  ∃ (hObj : G.obj = Y) (hMor : G.mor = pullback πY H.π),
    eqToHom hMor.symm ≫ G.src = a.act ≫ eqToHom hObj.symm ∧
    eqToHom hMor.symm ≫ G.tgt = pullback.fst πY H.π ≫ eqToHom hObj.symm ∧
    eqToHom hObj.symm ≫ G.idMor ≫ eqToHom hMor ≫ pullback.snd πY H.π = πY ≫ H.one ∧
    eqToHom hMor.symm ≫ G.inv ≫ eqToHom hMor ≫ pullback.snd πY H.π =
      pullback.snd πY H.π ≫ H.inv ∧
    ∀ {T : Scheme.{u}} (p : T ⟶ pullback G.src G.tgt) (hh : T ⟶ pullback H.π H.π),
      hh ≫ pullback.fst H.π H.π =
        p ≫ pullback.fst G.src G.tgt ≫ eqToHom hMor ≫ pullback.snd πY H.π →
      hh ≫ pullback.snd H.π H.π =
        p ≫ pullback.snd G.src G.tgt ≫ eqToHom hMor ≫ pullback.snd πY H.π →
      p ≫ G.comp ≫ eqToHom hMor ≫ pullback.snd πY H.π = hh ≫ H.mul

/-- An fppf principal `(G₁, G₂)`-bibundle witnessing equivalence of the fppf quotient stacks
`[G₁.obj / G₁.mor] ≃ [G₂.obj / G₂.mor]`. -/
structure GroupoidBibundle (G₁ G₂ : SchemeGroupoid.{u}) where
  carrier : Scheme.{u}
  p₁ : carrier ⟶ G₁.obj
  p₂ : carrier ⟶ G₂.obj
  flat_p₁ : Flat p₁
  lfp_p₁ : LocallyOfFinitePresentation p₁
  surj_p₁ : Function.Surjective p₁.base
  flat_p₂ : Flat p₂
  lfp_p₂ : LocallyOfFinitePresentation p₂
  surj_p₂ : Function.Surjective p₂.base
  actLeft : pullback G₁.src p₁ ⟶ carrier
  actRight : pullback p₂ G₂.tgt ⟶ carrier
  actLeft_p₁ : actLeft ≫ p₁ = pullback.fst G₁.src p₁ ≫ G₁.tgt
  actLeft_p₂ : actLeft ≫ p₂ = pullback.snd G₁.src p₁ ≫ p₂
  actRight_p₁ : actRight ≫ p₁ = pullback.fst p₂ G₂.tgt ≫ p₁
  actRight_p₂ : actRight ≫ p₂ = pullback.snd p₂ G₂.tgt ≫ G₂.src
  id_actLeft : ∀ {T : Scheme.{u}} (q : T ⟶ pullback G₁.src p₁),
    q ≫ pullback.fst G₁.src p₁ = q ≫ pullback.snd G₁.src p₁ ≫ p₁ ≫ G₁.idMor →
    q ≫ actLeft = q ≫ pullback.snd G₁.src p₁
  mul_actLeft : ∀ {T : Scheme.{u}} (rr : T ⟶ pullback G₁.src G₁.tgt)
      (rp r_rp rr_p : T ⟶ pullback G₁.src p₁),
    rr ≫ pullback.snd G₁.src G₁.tgt = rp ≫ pullback.fst G₁.src p₁ →
    r_rp ≫ pullback.fst G₁.src p₁ = rr ≫ pullback.fst G₁.src G₁.tgt →
    r_rp ≫ pullback.snd G₁.src p₁ = rp ≫ actLeft →
    rr_p ≫ pullback.fst G₁.src p₁ = rr ≫ G₁.comp →
    rr_p ≫ pullback.snd G₁.src p₁ = rp ≫ pullback.snd G₁.src p₁ →
    rr_p ≫ actLeft = r_rp ≫ actLeft
  actRight_id : ∀ {T : Scheme.{u}} (q : T ⟶ pullback p₂ G₂.tgt),
    q ≫ pullback.snd p₂ G₂.tgt = q ≫ pullback.fst p₂ G₂.tgt ≫ p₂ ≫ G₂.idMor →
    q ≫ actRight = q ≫ pullback.fst p₂ G₂.tgt
  actRight_mul : ∀ {T : Scheme.{u}} (pr p_rr pr_r : T ⟶ pullback p₂ G₂.tgt)
      (rr : T ⟶ pullback G₂.src G₂.tgt),
    pr ≫ pullback.snd p₂ G₂.tgt = rr ≫ pullback.fst G₂.src G₂.tgt →
    pr_r ≫ pullback.fst p₂ G₂.tgt = pr ≫ actRight →
    pr_r ≫ pullback.snd p₂ G₂.tgt = rr ≫ pullback.snd G₂.src G₂.tgt →
    p_rr ≫ pullback.fst p₂ G₂.tgt = pr ≫ pullback.fst p₂ G₂.tgt →
    p_rr ≫ pullback.snd p₂ G₂.tgt = rr ≫ G₂.comp →
    pr_r ≫ actRight = p_rr ≫ actRight
  actLeft_actRight : ∀ {T : Scheme.{u}} (rp r_pr : T ⟶ pullback G₁.src p₁)
      (pr rp_r : T ⟶ pullback p₂ G₂.tgt),
    rp ≫ pullback.snd G₁.src p₁ = pr ≫ pullback.fst p₂ G₂.tgt →
    rp_r ≫ pullback.fst p₂ G₂.tgt = rp ≫ actLeft →
    rp_r ≫ pullback.snd p₂ G₂.tgt = pr ≫ pullback.snd p₂ G₂.tgt →
    r_pr ≫ pullback.fst G₁.src p₁ = rp ≫ pullback.fst G₁.src p₁ →
    r_pr ≫ pullback.snd G₁.src p₁ = pr ≫ actRight →
    rp_r ≫ actRight = r_pr ≫ actLeft
  isIso_left : IsIso (pullback.lift actLeft (pullback.snd G₁.src p₁) actLeft_p₂)
  isIso_right : IsIso (pullback.lift (pullback.fst p₂ G₂.tgt) actRight actRight_p₁.symm)

/-- Morita equivalence of scheme groupoids `G₁` and `G₂` in the fppf topology. -/
def IsEquivalentGroupoid (G₁ G₂ : SchemeGroupoid.{u}) : Prop :=
  Nonempty (GroupoidBibundle G₁ G₂)

/-- Every finite locally free groupoid of affine schemes is equivalent to an action groupoid
`[Y ×_S H ⇉ Y]` of a finite locally free group scheme `H` over some base scheme `S` acting on an
affine `S`-scheme `Y`. -/
theorem main :
    ∀ (G : SchemeGroupoid.{u}),
      IsAffine G.obj →
      IsAffine G.mor →
      IsFiniteLocallyFree G.src →
      IsFiniteLocallyFree G.tgt →
      ∃ (S Y : Scheme.{u}) (πY : Y ⟶ S) (H : GroupScheme S)
        (a : GroupSchemeAction H πY) (G' : SchemeGroupoid.{u}),
        IsAffine Y ∧
        IsFiniteLocallyFree H.π ∧
        IsActionGroupoid H πY a G' ∧
        IsEquivalentGroupoid G G' := by
  sorry

end OMA.S_mo_454585
