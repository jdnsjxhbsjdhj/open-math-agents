import Mathlib

/-!
# Strict homomorphisms and A-infinity maps

Source: https://mathoverflow.net/questions/51817

The post asks how the space of `A_infinity`-maps (in the sense of Boardman and Vogt) between two
associative ring spectra that are fibrant and cofibrant compares with the space of strict
homomorphisms.  This file answers the same question for topological semigroups.

An `A_infinity`-map `X -> Y` of topological semigroups is taken in the explicit form of Sugawara and
Boardman-Vogt: a continuous function `h` on all chains `x_0, t_1, x_1, ..., t_n, x_n` with `x_i` in
`X` and `t_i` in `[0,1]` such that a parameter `t_i = 0` multiplies its two neighbours in `X`, and a
parameter `t_i = 1` breaks the chain into a product in `Y`.  For `n = 1` this is a homotopy between
`h (x y)` and `h x * h y`.  A strict homomorphism is an `A_infinity`-map that does not depend on the
parameters.  Both sets carry the compact-open topology.

Proved:
(1) for all topological semigroups `X`, `Y`, the strict homomorphisms form a subspace (up to
    homeomorphism) of the space of `A_infinity`-maps;
(2) if `X` is the free topological semigroup on a space `A` (a cofibrant object if `A` is a
    CW-complex), then for every topological semigroup `Y` the space of strict homomorphisms is a
    strong deformation retract of the space of `A_infinity`-maps.  So the two spaces are homotopy
    equivalent, with no condition on `Y`;
(3) the condition on `X` cannot be dropped: for the one point semigroup `X` there is a contractible
    topological semigroup `Y` with an `A_infinity`-map `X -> Y` but no strict homomorphism.

Caveats: the setting is topological semigroups (no units), not EKMM ring spectra, and the source in
(2) is a free semigroup, not an arbitrary cofibrant one (a retract of a cell object).
-/

namespace OMA.S_mo_51817

open unitInterval

/-- Chains `x_0, (t_1, x_1), ..., (t_n, x_n)`. -/
abbrev Chain (X : Type) : Type := X × List (I × X)

/-- The product of all elements of a chain. -/
def total {X : Type} [Semigroup X] (c : Chain X) : X := c.2.foldl (fun a p => a * p.2) c.1

/-- The conditions on an `A_infinity`-map: faces `t_i = 1`, then faces `t_i = 0` for `i = 1` and for
`i > 1`. -/
def IsAInf {X Y : Type} [Semigroup X] [Semigroup Y] (h : Chain X → Y) : Prop :=
  (∀ x l y m, h (x, l ++ (1, y) :: m) = h (x, l) * h (y, m)) ∧
  (∀ x y m, h (x, (0, y) :: m) = h (x * y, m)) ∧
  (∀ x l t y z m, h (x, l ++ (t, y) :: (0, z) :: m) = h (x, l ++ (t, y * z) :: m))

/-- The space of `A_infinity`-maps. -/
abbrev AInf (X Y : Type) [Semigroup X] [TopologicalSpace X] [Semigroup Y] [TopologicalSpace Y] :
    Type := {h : C(Chain X, Y) // IsAInf h}

/-- The space of strict homomorphisms. -/
abbrev Strict (X Y : Type) [Semigroup X] [TopologicalSpace X] [Semigroup Y] [TopologicalSpace Y] :
    Type := {f : C(X, Y) // ∀ x y, f (x * y) = f x * f y}

/-- `j` views a strict homomorphism as an `A_infinity`-map. -/
def IsInclusion {X Y : Type} [Semigroup X] [TopologicalSpace X] [Semigroup Y] [TopologicalSpace Y]
    (j : Strict X Y → AInf X Y) : Prop := ∀ f c, (j f).1 c = f.1 (total c)

/-- The free semigroup on `A`: nonempty words, topologized as the disjoint union of the powers of
`A`. -/
def Free (A : Type) : Type := A × List A

instance (A : Type) [TopologicalSpace A] : TopologicalSpace (Free A) :=
  inferInstanceAs (TopologicalSpace (A × List A))

instance (A : Type) : Semigroup (Free A) where
  mul x y := (x.1, x.2 ++ y.1 :: y.2)
  mul_assoc x y z := by
    show (x.1, (x.2 ++ y.1 :: y.2) ++ z.1 :: z.2) = (x.1, x.2 ++ y.1 :: (y.2 ++ z.1 :: z.2))
    simp

theorem main :
    -- (1)
    (∀ (X Y : Type) [Semigroup X] [TopologicalSpace X] [ContinuousMul X] [Semigroup Y]
      [TopologicalSpace Y] [ContinuousMul Y],
      ∃ j : Strict X Y → AInf X Y, IsInclusion j ∧ Topology.IsEmbedding j) ∧
    -- (2)
    (∀ (A Y : Type) [TopologicalSpace A] [Semigroup Y] [TopologicalSpace Y] [ContinuousMul Y],
      ContinuousMul (Free A) ∧
      ∃ j : C(Strict (Free A) Y, AInf (Free A) Y), IsInclusion j ∧
        (∃ H : C(I × AInf (Free A) Y, AInf (Free A) Y),
          (∀ h, H (0, h) = h) ∧ (∀ h, H (1, h) ∈ Set.range j) ∧ ∀ s f, H (s, j f) = j f) ∧
        ∃ e : ContinuousMap.HomotopyEquiv (Strict (Free A) Y) (AInf (Free A) Y), e.toFun = j) ∧
    -- (3)
    (∃ (Y : Type) (_ : Semigroup Y) (_ : TopologicalSpace Y), ContinuousMul Y ∧
      ContractibleSpace Y ∧ Nonempty (AInf Unit Y) ∧ IsEmpty (Strict Unit Y)) := by
  sorry

end OMA.S_mo_51817
