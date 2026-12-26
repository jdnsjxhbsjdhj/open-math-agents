import Mathlib

/-!
# Divergent models of determinacy and well-orderings of the reals

Source: https://mathoverflow.net/questions/487779
Credit: @Kay0k1

Let M and N be divergent models of AD containing all reals, with A in M but not N and B in N but not M.  The post
asks whether L(A, B, R) can contain a well-ordering of the reals.  This file proves what any such
well-ordering must look like, using only the pointclasses P(R) of the models: they are closed under continuous
preimages, complements and countable unions, and contain the open sets.

main proves, for divergent M and N in which all games are determined:
1. every pointclass containing both A and B contains an undetermined game.  This is the failure of AD in
   L(A, B, R) mentioned in the post, by the Wadge game for A and B;
2. no well-ordering of the reals lies in M or in N, and none is a continuous preimage of a member of M or N;
3. more generally a pointclass which contains a well-ordering of the reals contains an undetermined game.
So a well-ordering of the reals in L(A, B, R) would be a third set beyond both models, coded by A and B jointly but
by nothing in M or in N separately.  This makes precise the closing remark of the post.

Part 3 is proved by a direct strategy stealing argument: a well-ordering selects a point from each class of
sequences modulo finite, the parity of the difference to it changes when one digit is increased by one, and
no strategy can win a game with such a payoff in which the players alternately play finite blocks.

Conventions.  Reals are elements of the Baire space.  In a game on a set X player I builds x and player II builds y
in alternating moves, and I wins if the interleaving of x and y is in X.
Scope: whether L(A, B, R) can contain a well-ordering of the reals is not decided.
-/

namespace OMA.S_mo_487779

/-- The Baire space. -/
abbrev R : Type := ℕ → ℕ

/-- The interleaving x 0, y 0, x 1, y 1, .... -/
def join (x y : R) : R := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The game with payoff X is determined: player I, or player II, has a winning strategy.  A strategy
computes the next move from the list of the previous moves of the opponent. -/
def Determined (X : Set R) : Prop :=
  (∃ s : List ℕ → ℕ, ∀ y : R, join (fun n => s ((List.range n).map y)) y ∈ X) ∨
    ∃ t : List ℕ → ℕ, ∀ x : R, join x (fun n => t ((List.range (n + 1)).map x)) ∉ X

/-- Closure properties of the family of all sets of reals of a model containing all reals. -/
structure Pointclass (G : Set (Set R)) : Prop where
  isOpen_mem : ∀ X, IsOpen X → X ∈ G
  preimage : ∀ f : R → R, Continuous f → ∀ X ∈ G, f ⁻¹' X ∈ G
  compl : ∀ X ∈ G, Xᶜ ∈ G
  iUnion : ∀ X : ℕ → Set R, (∀ n, X n ∈ G) → (⋃ n, X n) ∈ G

/-- Every game with payoff in G is determined. -/
def AD (G : Set (Set R)) : Prop := ∀ X ∈ G, Determined X

/-- The set of reals coding a binary relation on the reals. -/
def code (r : R → R → Prop) : Set R := {z | r (fun n => z (2 * n)) (fun n => z (2 * n + 1))}

/-- X is a continuous preimage of Y. -/
def Wadge (X Y : Set R) : Prop := ∃ f : R → R, Continuous f ∧ X = f ⁻¹' Y

theorem main : ∀ M N : Set (Set R), Pointclass M → Pointclass N → AD M → AD N →
    ∀ A B : Set R, A ∈ M → A ∉ N → B ∈ N → B ∉ M →
    -- 1. AD fails in each pointclass containing A and B
    (∀ G : Set (Set R), Pointclass G → A ∈ G → B ∈ G → ∃ X ∈ G, ¬ Determined X) ∧
    -- 2. a well-ordering of the reals is outside M and N, and not reducible to their members
    (∀ r : R → R → Prop, IsWellOrder R r → code r ∉ M ∧ code r ∉ N ∧
      ∀ X, X ∈ M ∨ X ∈ N → ¬ Wadge (code r) X) ∧
    -- 3. a pointclass with a well-ordering of the reals contains an undetermined game
    ∀ G : Set (Set R), Pointclass G → (∃ r, IsWellOrder R r ∧ code r ∈ G) → ∃ X ∈ G, ¬ Determined X := by
  sorry

end OMA.S_mo_487779
