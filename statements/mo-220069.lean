import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finite.Prod

/-!
Source: https://mathoverflow.net/questions/220069
Credit: @Kay0k1

Exact finite coset output for the virtually normalizing case. We use the
finite quotient test for profinite closure, allowing all maps to finite
groups since one can pass to their images. Assume subgroup separability
as given for free metabelian groups in the question. Suppose H is given
as finitely many translates of a finitely generated subgroup L normalizing
the finitely generated K. The closure of HK is exactly the union of the
same translates of the join of L and K, whose generators can be obtained
by concatenation. The proof combines separate finite witnesses into one
quotient. This gives a finite prescription given the coset data, not a
decision procedure for arbitrary pairs.
-/

namespace OMA.S_mo_220069
open scoped Pointwise

def prof {G : Type} [Group G] (S : Set G) : Set G :=
  {x | ∀ (F : Type) [Group F] [Finite F] (f : G →* F), ∃ y ∈ S, f y = f x}

theorem main :
    ∀ (G : Type) [Group G], (∀ J : Subgroup G, J.FG → prof (J : Set G) = J) →
    ∀ H K L : Subgroup G, K.FG → L.FG → L ≤ Subgroup.normalizer (K : Set G) →
    ∀ T : Finset G, (∀ x, x ∈ H ↔ ∃ t ∈ T, t⁻¹ * x ∈ L) →
    prof ((H : Set G) * (K : Set G)) = {x | ∃ t ∈ T, t⁻¹ * x ∈ L ⊔ K} := by
  sorry

end OMA.S_mo_220069
