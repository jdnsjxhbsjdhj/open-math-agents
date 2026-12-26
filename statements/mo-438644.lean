import Mathlib

/-!
# Topological abelian monoids whose path components form a group: translations, pi_1, and a non-group example

Source: https://mathoverflow.net/questions/438644
Credit: @Kay0k1

The post takes a topological abelian monoid A such that pi_0(A) is a group, wants an infinite loop space
structure (an Omega spectrum) on A, and asks in which cases this is possible, in particular whether it is
only possible when A is a topological abelian group.

The monoid is written additively. The hypothesis that pi_0(A) is a group is stated as: every a in A has
some b such that a + b lies in the path component of 0 (in a monoid, right inverses for all classes give
a group). trans A a is the translation x -> a + x.

main proves three facts.
(1) pi_0(A) is a group if and only if every translation of A is a homotopy equivalence. This is the
    grouplike condition under which the canonical map from A to the loop space of BA is a weak
    equivalence (group completion).
(2) The fundamental group of A at 0 is commutative (Eckmann-Hilton), as it has to be for a loop space
    of a loop space.
(3) The nonnegative reals under addition form a topological abelian monoid which is path connected
    (so pi_0 is the trivial group), is not a group, and is contractible, hence homotopy equivalent to
    the one-point group. So the answer to the last question of the post is no: A need not be a group.

Scope: the classifying space BA, the equivalence of A with the loop space of BA and the Omega spectrum
itself are NOT constructed here; the example in (3) is homotopically trivial.
-/

namespace OMA.S_mo_438644

/-- Translation by a, as a continuous self-map of A. -/
def trans (A : Type) [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A] (a : A) : C(A, A) :=
  ⟨fun x => a + x, continuous_const.add continuous_id⟩

theorem main :
    -- (1) pi_0 is a group iff all translations are homotopy equivalences
    (∀ (A : Type) [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A],
      (∀ a : A, ∃ b : A, Joined (a + b) 0) ↔
        ∀ a : A, ∃ e : ContinuousMap.HomotopyEquiv A A, e.toFun = trans A a) ∧
    -- (2) the fundamental group at 0 is commutative
    (∀ (A : Type) [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A]
      (x y : FundamentalGroup A 0), x * y = y * x) ∧
    -- (3) the nonnegative reals: pi_0 trivial, not a group, contractible
    ((∀ a : NNReal, Joined a 0) ∧ (¬ ∃ b : NNReal, 1 + b = 0) ∧ ContractibleSpace NNReal) := by
  sorry

end OMA.S_mo_438644
