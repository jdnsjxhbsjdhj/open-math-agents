import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.ExistsUnique

/-!
Source: https://mathoverflow.net/questions/425683
Credit: @Kay0k1

An alternative basis, block by block, for the diagonal left coaction.
Write H for the quantum function algebra and V for any finite subcomodule
of the remaining N-1 tensor factors. In a basis of V write the coaction
as v_i ↦ sum_j c_ij tensor v_j. T denotes H tensor H, l and r its two
inclusions, D the coproduct, e the counit and P the right counit slice.
The matrix d is the antipode applied to c; we use its two inverse identities,
opposite coproduct formula and counit normalization explicitly.

In H tensor V the rows of d form a basis of coinvariants: the diagonal
invariance equations are equivalent to a unique scalar expansion in these
rows. Thus this works on every finite block without a bar involution or
canonical-basis claims. The construction of the quantum group and the
choice of blocks are not part of the theorem.
-/

namespace OMA.S_mo_425683

theorem main :
    ∀ (K H T I : Type) [Field K] [Ring H] [Ring T] [Algebra K H] [Algebra K T]
      [Fintype I] [DecidableEq I] (D l r : H →ₐ[K] T) (P : T →ₐ[K] H)
      (e : H →ₐ[K] K) (c d : I → I → H),
      (∀ a, P (D a) = a) → (∀ a, P (l a) = a) →
      (∀ a, P (r a) = algebraMap K H (e a)) →
      (∀ i j, ∑ k, c i k * d k j = if i = j then 1 else 0) →
      (∀ i j, ∑ k, d i k * c k j = if i = j then 1 else 0) →
      (∀ i j, D (d i j) = ∑ k, r (d i k) * l (d k j)) →
      (∀ i j, e (d i j) = if i = j then 1 else 0) →
      ∀ x : I → H, (∀ j, ∑ i, D (x i) * l (c i j) = r (x j)) ↔
        ∃! a : I → K, ∀ j, x j = ∑ i, algebraMap K H (a i) * d i j := by
  sorry

end OMA.S_mo_425683
