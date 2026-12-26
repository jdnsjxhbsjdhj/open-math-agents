import Mathlib

/-!
# Gerbes over a point and over a classifying space

Source: https://mathoverflow.net/questions/324499
Credit: @Kay0k1

The post quotes the definition of an n-gerbe in an infinity-topos from Higher Topos Theory (an
n-connective and n-truncated object) and asks for a minimal roadmap to understand it. A roadmap is
not a formal statement. What is stated here is what the definition and its classification say in the
first cases, for n = 1. In the topos of spaces a 1-gerbe is a connected groupoid, and it is
determined by the automorphism group of an object. In the topos of spaces over BG, a 1-gerbe banded
by a constant abelian group A is a central extension E of G by A, seen as the map from BE to BG
whose fibre is BA. Such gerbes are classified by 2-cocycles modulo coboundaries, and the gerbe has
a section exactly if its class is trivial.
-/

namespace OMA.S_mo_324499

open CategoryTheory

/-- A 1-gerbe over a point: a nonempty groupoid in which any two objects are isomorphic. -/
def IsGerbe (C : Type) [Groupoid.{0} C] : Prop := Nonempty C ∧ ∀ x y : C, Nonempty (x ⟶ y)

/-- A 1-gerbe over BG banded by the constant abelian group `A`, given by a central extension. -/
structure BandedGerbe (G A : Type) [Group G] [CommGroup A] where
  /-- the total group -/
  E : Type
  [group : Group E]
  /-- the band -/
  incl : A →* E
  /-- the projection to the base -/
  proj : E →* G
  incl_injective : Function.Injective incl
  proj_surjective : Function.Surjective proj
  exact : ∀ e : E, proj e = 1 ↔ ∃ a, incl a = e
  central : ∀ (a : A) (e : E), incl a * e = e * incl a

variable {G A : Type} [Group G] [CommGroup A]

instance (X : BandedGerbe G A) : Group X.E := X.group

/-- Equivalence of gerbes over BG which is the identity on the band. -/
def BandedGerbe.Equivalent (X Y : BandedGerbe G A) : Prop :=
  ∃ φ : X.E ≃* Y.E, (∀ a, φ (X.incl a) = Y.incl a) ∧ ∀ e, Y.proj (φ e) = X.proj e

/-- The gerbe has a global section. -/
def BandedGerbe.Neutral (X : BandedGerbe G A) : Prop :=
  ∃ σ : G →* X.E, ∀ g, X.proj (σ g) = g

/-- 2-cocycles of `G` with values in `A` (trivial action). -/
def IsCocycle (c : G → G → A) : Prop :=
  ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k)

/-- Two cocycles differ by a coboundary. -/
def Cohomologous (c c' : G → G → A) : Prop :=
  ∃ b : G → A, ∀ g h, c' g h = c g h * (b g * b h * (b (g * h))⁻¹)

/-- `c` is the cocycle of the gerbe for some choice of local sections `s`. -/
def BandedGerbe.HasClass (X : BandedGerbe G A) (c : G → G → A) : Prop :=
  ∃ s : G → X.E, (∀ g, X.proj (s g) = g) ∧ ∀ g h, s g * s h = X.incl (c g h) * s (g * h)

theorem main :
    -- gerbes over a point
    (∀ (C : Type) [Groupoid.{0} C], IsGerbe C → ∀ x : C, Nonempty (SingleObj (Aut x) ≌ C)) ∧
    (∀ (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D], IsGerbe C → IsGerbe D → ∀ (x : C) (y : D),
      (Nonempty (C ≌ D) ↔ Nonempty (Aut x ≃* Aut y))) ∧
    -- gerbes over BG banded by A
    (∀ (G A : Type) [Group G] [CommGroup A],
      (∀ X : BandedGerbe G A, ∃ c, IsCocycle c ∧ X.HasClass c) ∧
      (∀ c : G → G → A, IsCocycle c → ∃ X : BandedGerbe G A, X.HasClass c) ∧
      (∀ (X Y : BandedGerbe G A) (c c' : G → G → A), X.HasClass c → Y.HasClass c' →
        (X.Equivalent Y ↔ Cohomologous c c')) ∧
      (∀ (X : BandedGerbe G A) (c : G → G → A), X.HasClass c →
        (X.Neutral ↔ Cohomologous c (fun _ _ => 1)))) := by
  sorry

end OMA.S_mo_324499
