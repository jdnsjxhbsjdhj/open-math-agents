import Mathlib

/-!
MathOverflow 118437: Weak proper and smooth base change theorems for Nisnevich sheaves.

Even a finite etale (hence proper) morphism of fields provides a counterexample
to proper base change in the Nisnevich topology. For the finite Galois extension
f : Spec C -> Spec R, every Nisnevich cover of Spec K (for any field K) splits,
so for a constant sheaf with stalk A, f_* A(Spec R) = A, whereas the fiber
product Spec(C tensor_R C) decomposes as Spec C disjoint-union Spec C, giving
(pr_2)_* (pr_1^* A)(Spec C) = A x A. The base-change map A -> A x A is the
diagonal, which fails to be surjective for every nontrivial type A.

This file formalizes the exact algebraic counterexample:
  1. An explicit C-algebra isomorphism C tensor_R C = C x C given by
     z tensor w -> (z * w, conj(z) * w).
  2. Two nonzero orthogonal idempotents e_1, e_2 in C tensor_R C summing to 1,
     splitting Spec(C tensor_R C) into two connected components.
  3. For every nontrivial type A, the diagonal base-change map
     Delta : A -> A x A is injective but NOT surjective (hence not bijective).

Scope note: formalizes the exact Spec C -> Spec R fiber-product splitting and
diagonal base-change obstruction for constant Nisnevich sheaves on fields,
rather than developing the full Nisnevich site and derived functors.
-/

namespace OMA.S_mo_118437

open scoped TensorProduct

/-- The canonical diagonal base-change map A -> A x A. -/
def diagMap (A : Type*) (a : A) : A × A := (a, a)

/-- Explicit splitting C tensor_R C = C x C and failure of the diagonal
base-change map to be bijective for every nontrivial coefficient type A. -/
theorem main :
    Nonempty ((TensorProduct ℝ ℂ ℂ) ≃ₐ[ℂ] (ℂ × ℂ)) ∧
    (∃ e1 e2 : TensorProduct ℝ ℂ ℂ,
      e1 ≠ 0 ∧ e2 ≠ 0 ∧
      e1 * e1 = e1 ∧ e2 * e2 = e2 ∧
      e1 * e2 = 0 ∧ e1 + e2 = 1) ∧
    (∀ (A : Type*) [Nontrivial A],
      Function.Injective (diagMap A) ∧
      ¬ Function.Surjective (diagMap A) ∧
      ¬ Function.Bijective (diagMap A)) := by
  sorry

end OMA.S_mo_118437
