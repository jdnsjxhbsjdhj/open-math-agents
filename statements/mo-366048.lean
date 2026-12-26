import Mathlib

/-!
# How the definition of an A-infinity algebra comes from loop spaces

Source: https://mathoverflow.net/questions/366048

The post asks to make precise the following remark: a loop space is a deformation retract of a strict topological monoid
(the loops parametrized by `[0, t]` for all `t ≥ 0`), a strict algebra structure is not preserved by homotopy
equivalences, and the definition of an A-infinity algebra takes its cue from the structure that is present on loop spaces.

* `Moore x₀` is the space of loops at `x₀` parametrized by an interval `[0, t]`.
* `Tree Λ Y` is the set of planar binary trees with leaves labelled by `Y`, and a label in `Λ` at each vertex.
  For `Λ = [0, 1]` the label is the length of the edge that leaves the vertex towards the root.
* For fixed leaves, the trees with n leaves form a cube of dimension n - 2 for each shape (the length at the root plays no
  role). By the relation `Step.rot`, cubes are glued along the faces where a length is 0, and this gives the associahedron
  of dimension n - 2: an interval for n = 3, a pentagon made of five squares for n = 4. By `Step.cut`, on the outer faces,
  where a length is 1, the operation is composed from operations with fewer entries. An operation `μ` on
  trees that is continuous and respects `Step` is an A-infinity structure (without units), in the cubical form of
  Boardman and Vogt.

`main` states: Moore loops form a topological monoid, the loop space is a strong deformation retract of it, each
deformation retract of a topological monoid has an A-infinity structure, this gives one on the loop space whose binary
operation is the usual concatenation, and the usual concatenation is strictly associative only if all loops are constant.
-/

namespace OMA.S_mo_366048

open unitInterval

/-- Loops of variable length: a length `t ≥ 0` and a map from the line that is constant outside of `[0, t]`. -/
abbrev Moore {X : Type} [TopologicalSpace X] (x₀ : X) : Type :=
  {m : ℝ × C(ℝ, X) // 0 ≤ m.1 ∧ (∀ t ≤ 0, m.2 t = x₀) ∧ ∀ t, m.1 ≤ t → m.2 t = x₀}

/-- Planar binary trees with labelled vertices and leaves. -/
inductive Tree (Λ Y : Type) : Type
  | leaf (y : Y) : Tree Λ Y
  | node (s : Λ) (l r : Tree Λ Y) : Tree Λ Y

namespace Tree

/-- Apply maps to the labels. -/
def map {Λ Λ' Y Y' : Type} (f : Λ → Λ') (g : Y → Y') : Tree Λ Y → Tree Λ' Y'
  | leaf y => leaf (g y)
  | node s l r => node (f s) (map f g l) (map f g r)

end Tree

open Tree

/-- The identifications between trees, for an operation `μ` on trees. -/
inductive Step {Y : Type} (μ : Tree I Y → Y) : Tree I Y → Tree I Y → Prop
  /-- an edge of length 0 can be collapsed, and expanded in the other way -/
  | rot (s : I) (a b c : Tree I Y) : Step μ (node s (node 0 a b) c) (node s a (node 0 b c))
  /-- at an edge of length 1 the tree can be cut, and the upper part is replaced by its value -/
  | cut (a b : Tree I Y) : Step μ (node 1 a b) (leaf (μ (node 1 a b)))
  | left (s : I) (a a' b : Tree I Y) : Step μ a a' → Step μ (node s a b) (node s a' b)
  | right (s : I) (a b b' : Tree I Y) : Step μ b b' → Step μ (node s a b) (node s a b')

/-- `μ` is an A-infinity structure on `Y` with binary operation `m`. -/
structure IsAInfinity {Y : Type} [TopologicalSpace Y] (μ : Tree I Y → Y) (m : Y → Y → Y) : Prop where
  /-- the value depends continuously on all lengths and all leaves -/
  continuous : ∀ (Z : Type) [TopologicalSpace Z] (T : Tree C(Z, I) C(Z, Y)),
    Continuous fun z => μ (T.map (fun f => f z) (fun f => f z))
  leaf : ∀ y, μ (leaf y) = y
  binary : ∀ s y z, μ (node s (Tree.leaf y) (Tree.leaf z)) = m y z
  root : ∀ s s' a b, μ (node s a b) = μ (node s' a b)
  step : ∀ T T', Step μ T T' → μ T = μ T'

theorem main :
    -- 1. Moore loops form a topological monoid, where lengths are added and loops are run one after the other
    (∀ (X : Type) [TopologicalSpace X] (x₀ : X), ∃ mon : Monoid (Moore x₀), ContinuousMul (Moore x₀) ∧
      (∀ a b : Moore x₀, (a * b).1.1 = a.1.1 + b.1.1 ∧
        ∀ t, (a * b).1.2 t = if t ≤ a.1.1 then a.1.2 t else b.1.2 (t - a.1.1)) ∧
      (1 : Moore x₀).1.1 = 0 ∧
      -- 2. the loop space is a strong deformation retract of it, as the loops of length 1,
      -- and the concatenation of loops is the product of Moore loops, retracted
      ∃ (i : C(Path x₀ x₀, Moore x₀)) (r : C(Moore x₀, Path x₀ x₀)) (h : C(I × Moore x₀, Moore x₀)),
        (∀ γ, (i γ).1.1 = 1 ∧ ∀ t, (i γ).1.2 t = γ.extend t) ∧ (∀ γ, r (i γ) = γ) ∧
        (∀ m, h (0, m) = m) ∧ (∀ m, h (1, m) = i (r m)) ∧ (∀ s γ, h (s, i γ) = i γ) ∧
        ∀ γ δ, r (i γ * i δ) = γ.trans δ) ∧
    -- 3. a deformation retract of a topological monoid has an A-infinity structure
    (∀ (M Y : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M] [TopologicalSpace Y]
      (i : C(Y, M)) (r : C(M, Y)) (h : C(I × M, M)),
      (∀ y, r (i y) = y) → (∀ m, h (0, m) = m) → (∀ m, h (1, m) = i (r m)) →
      ∃ μ : Tree I Y → Y, IsAInfinity μ fun y z => r (i y * i z)) ∧
    -- 4. hence the loop space has one, whose binary operation is the concatenation of loops
    (∀ (X : Type) [TopologicalSpace X] (x₀ : X), ∃ μ : Tree I (Path x₀ x₀) → Path x₀ x₀,
      IsAInfinity μ fun γ δ => γ.trans δ) ∧
    -- 5. the concatenation is not strictly associative, except in the trivial case
    (∀ (X : Type) [TopologicalSpace X] [T1Space X] (x₀ : X),
      (∀ α β γ : Path x₀ x₀, (α.trans β).trans γ = α.trans (β.trans γ)) ↔ ∀ γ : Path x₀ x₀, γ = Path.refl x₀) := by
  sorry

end OMA.S_mo_366048
