import Mathlib

/-!
# Strict and weak homotopy theory of quotient orbifolds

Source: https://mathoverflow.net/questions/292204

Following the post, an orbifold is a pair (X, G) of a space with an action of a discrete group,
and a map is a pair of a map of spaces and a compatible homomorphism. Two kinds of maps are to be
inverted: quotients by a normal subgroup acting freely, and maps that are an isomorphism on
groups and a homotopy equivalence on spaces, either in the plain sense (weak theory) or in the
equivariant sense (strict theory). The post asks whether the strict notion is a reasonable
thing to study. main states

1. strict equivalences are weak ones, for single maps and for zigzags;
2. the homotopy type of the coarse space X/G and the class of all groups P occurring as
   subgroups of point stabilizers are invariants of the strict theory: they agree for any two
   orbifolds joined by a zigzag of strict equivalences;
3. (X, G) is strictly equivalent to a space with trivial group iff G acts freely, and then the
   space is X/G. So the strict theory contains spaces exactly as the free actions;
4. the strict theory is strictly finer than the weak one: there are two orbifolds with
   contractible underlying spaces, finite groups and closed orbits, and a map between them
   which is a weak equivalence, but no zigzag of strict equivalences joins them.

Conventions: the general statements do not require X to be simply connected or a CW complex, or
stabilizers to be finite; so zigzags may pass through arbitrary pairs, which makes item 4
stronger. (If X and X/H are both simply connected and H acts as a covering group then H is
trivial, so the first kind of move needs spaces that are not simply connected.)

Scope: existence of a model structure, and a version for stacks not presented as a global
quotient, are not addressed.
-/

namespace OMA.S_mo_292204

/-- A space with an action of a discrete group. -/
structure Orb where
  X : Type
  G : Type
  top : TopologicalSpace X
  grp : Group G
  act : MulAction G X
  cont : ContinuousConstSMul G X

instance (A : Orb) : TopologicalSpace A.X := A.top
instance (A : Orb) : Group A.G := A.grp
instance (A : Orb) : MulAction A.G A.X := A.act
instance (A : Orb) : ContinuousConstSMul A.G A.X := A.cont

/-- The coarse space. -/
abbrev Orb.Coarse (A : Orb) : Type := MulAction.orbitRel.Quotient A.G A.X

/-- A map of orbifolds. -/
structure Map (A B : Orb) where
  f : C(A.X, B.X)
  φ : A.G →* B.G
  equivariant : ∀ (g : A.G) (x : A.X), f (g • x) = φ g • f x

/-- The identity. -/
def Map.id (A : Orb) : Map A A := ⟨ContinuousMap.id _, MonoidHom.id _, fun _ _ => rfl⟩

/-- Composition, first h and then k. -/
def Map.comp {A B D : Orb} (h : Map A B) (k : Map B D) : Map A D :=
  ⟨k.f.comp h.f, k.φ.comp h.φ, fun g x => by simp [h.equivariant, k.equivariant]⟩

/-- The map exhibits B as the quotient of A by a normal subgroup acting freely. -/
def Map.IsFreeQuotient {A B : Orb} (h : Map A B) : Prop :=
  Function.Surjective h.φ ∧ Topology.IsQuotientMap h.f ∧
    (∀ x y, h.f x = h.f y ↔ ∃ k ∈ h.φ.ker, k • x = y) ∧
    ∀ k ∈ h.φ.ker, ∀ x : A.X, k • x = x → k = 1

/-- An isomorphism on groups and a plain homotopy equivalence on spaces. -/
def Map.IsWeakHE {A B : Orb} (h : Map A B) : Prop :=
  Function.Bijective h.φ ∧ ∃ g : C(B.X, A.X),
    (g.comp h.f).Homotopic (ContinuousMap.id _) ∧ (h.f.comp g).Homotopic (ContinuousMap.id _)

/-- Equivariant homotopy of maps. -/
def EqHomotopic {A B : Orb} (h k : Map A B) : Prop :=
  h.φ = k.φ ∧ ∃ H : ContinuousMap.Homotopy h.f k.f,
    ∀ (t : unitInterval) (g : A.G) (x : A.X), H (t, g • x) = h.φ g • H (t, x)

/-- Invertible up to equivariant homotopy. -/
def Map.IsStrictHE {A B : Orb} (h : Map A B) : Prop :=
  ∃ k : Map B A, EqHomotopic (h.comp k) (Map.id A) ∧ EqHomotopic (k.comp h) (Map.id B)

/-- Joined by a zigzag of weak equivalences. -/
def WeakEq : Orb → Orb → Prop :=
  Relation.EqvGen fun A B => ∃ h : Map A B, h.IsFreeQuotient ∨ h.IsWeakHE

/-- Joined by a zigzag of strict equivalences. -/
def StrictEq : Orb → Orb → Prop :=
  Relation.EqvGen fun A B => ∃ h : Map A B, h.IsFreeQuotient ∨ h.IsStrictHE

/-- The group P embeds in the stabilizer of some point. -/
def Isotropy (A : Orb) (P : Type) [Group P] : Prop :=
  ∃ i : P →* A.G, Function.Injective i ∧ ∃ x : A.X, ∀ p, i p • x = x

theorem main :
    (∀ A B : Orb, (∀ h : Map A B, h.IsStrictHE → h.IsWeakHE) ∧ (StrictEq A B → WeakEq A B)) ∧
    (∀ A B : Orb, StrictEq A B →
      Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) ∧
      ∀ (P : Type) [Group P], Isotropy A P ↔ Isotropy B P) ∧
    (∀ A : Orb,
      ((∀ (g : A.G) (x : A.X), g • x = x → g = 1) ↔
        ∃ B : Orb, Subsingleton B.G ∧ StrictEq A B) ∧
      ((∀ (g : A.G) (x : A.X), g • x = x → g = 1) →
        ∃ (B : Orb) (h : Map A B), Subsingleton B.G ∧ h.IsFreeQuotient ∧
          Nonempty (B.X ≃ₜ A.Coarse))) ∧
    (∃ (A B : Orb) (h : Map A B), h.IsWeakHE ∧
      (ContractibleSpace A.X ∧ Finite A.G ∧ ∀ x : A.X, IsClosed (MulAction.orbit A.G x)) ∧
      (ContractibleSpace B.X ∧ Finite B.G ∧ ∀ x : B.X, IsClosed (MulAction.orbit B.G x)) ∧
      WeakEq A B ∧ ¬ StrictEq A B) := by
  sorry

end OMA.S_mo_292204
