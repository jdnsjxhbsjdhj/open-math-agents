import Mathlib

/-!
# Traces of the ground models on a set

Source: https://mathoverflow.net/questions/283823
Credit: @Kay0k1

The post asks for a model `V` in which every join-semilattice `A` of subsets of a set `X`, with
`X ∈ A` and with a smallest member, is up to a bijection of `X` with a set `Y` the family of all
traces `Y ∩ W`, `W` a ground model of `V`; and, if there is none, which conditions on `A` to add.

Three facts of ZFC about the family of grounds are used, and they are the definition `GroundLike`:
`V` is a ground; two grounds contain a common ground (Usuba); for a ground `W` and a set of ordinals
`y` there is a least ground containing `W` and `y`, namely `W[y]` (intermediate model theorem).
`U` stands for the universe `V`, `G` for the family of grounds, `T` for the class of sets of ordinals.
The theorem is proved for all `(U, G, T)` with these properties.

(1) If `A` is the family of traces on `Y`, then for `a, b ∈ A` and a finite `S ⊆ a ∩ b` whose image
    in `Y` consists of sets of ordinals there is `c ∈ A` with `S ⊆ c ⊆ a ∩ b`.
(2) So the family `{∅, {0,1}, {0,2}, {0,1,2}}`, which satisfies all conditions of the post, is not the
    family of traces on any `Y` in which the point corresponding to `0` is a set of ordinals.
(3) For finite `X` the right condition in this setting is closure under intersections: it is
    necessary, and each such `A` with `X ∈ A` is a family of traces for some `(U, G, T)`.

Caveats: sets `Y` with elements that are not sets of ordinals are not excluded, since `W(y)` may then
fail to satisfy choice; and in (3) sufficiency is shown for `GroundLike` families, not for the grounds
of a constructed model of ZFC.
-/

namespace OMA.S_mo_283823

universe u v

/-- The properties of the family `G` of all grounds of the universe `U`; `T` is the class of sets
of ordinals. -/
structure GroundLike {U : Type u} (G : Set (Set U)) (T : Set U) : Prop where
  univ_mem : Set.univ ∈ G
  directed : ∀ W₁ ∈ G, ∀ W₂ ∈ G, ∃ W ∈ G, W ⊆ W₁ ∧ W ⊆ W₂
  adjoin : ∀ W ∈ G, ∀ y ∈ T, ∃ N ∈ G, W ⊆ N ∧ y ∈ N ∧ ∀ W' ∈ G, W ⊆ W' → y ∈ W' → N ⊆ W'

/-- `f` is a bijection from `X` onto a set `Y` which carries `A` to the family of traces on `Y` of
the members of `G`. -/
def Represents {U : Type u} {X : Type v} (G : Set (Set U)) (Y : Set U) (f : X ≃ Y)
    (A : Set (Set X)) : Prop :=
  ∀ a : Set X, a ∈ A ↔ ∃ W ∈ G, Y ∩ W = (fun x => (f x : U)) '' a

/-- The hypotheses of the post on the family `A`. -/
structure Admissible {X : Type v} (A : Set (Set X)) : Prop where
  univ_mem : Set.univ ∈ A
  join : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, a ⊆ c ∧ b ⊆ c ∧ ∀ d ∈ A, a ⊆ d → b ⊆ d → c ⊆ d
  least : ∃ m ∈ A, ∀ a ∈ A, m ⊆ a

/-- The family of part (2). -/
def Bad : Set (Set (Fin 3)) := {∅, {0, 1}, {0, 2}, Set.univ}

theorem main :
    -- (1) a necessary condition
    (∀ (U : Type u) (G : Set (Set U)) (T : Set U), GroundLike G T →
      ∀ (X : Type v) (A : Set (Set X)) (Y : Set U) (f : X ≃ Y), Represents G Y f A →
      ∀ a ∈ A, ∀ b ∈ A, ∀ S : Set X, S.Finite → S ⊆ a ∩ b → (∀ x ∈ S, (f x : U) ∈ T) →
        ∃ c ∈ A, S ⊆ c ∧ c ⊆ a ∩ b) ∧
    -- (2) a family as in the post which is not a family of traces
    (Admissible Bad ∧
      ∀ (U : Type u) (G : Set (Set U)) (T : Set U), GroundLike G T →
      ∀ (Y : Set U) (f : Fin 3 ≃ Y), Represents G Y f Bad → (f 0 : U) ∉ T) ∧
    -- (3) the criterion for finite sets
    (∀ (X : Type v) [Finite X] (A : Set (Set X)), Set.univ ∈ A →
      ((∀ a ∈ A, ∀ b ∈ A, a ∩ b ∈ A) ↔
        ∃ (U : Type v) (G : Set (Set U)) (T : Set U), GroundLike G T ∧
          ∃ (Y : Set U) (f : X ≃ Y), Y ⊆ T ∧ Represents G Y f A)) := by
  sorry

end OMA.S_mo_283823
