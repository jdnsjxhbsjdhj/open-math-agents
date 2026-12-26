import Mathlib

/-!
Source: https://mathoverflow.net/questions/261306
Credit: @Kay0k1

Picture a) of the post: a quantum subgroup is a (left) coideal subalgebra B of a Hopf algebra U,
meaning a subalgebra with Delta(B) inside B tensor U. In the classical cocommutative case
U = k[G] (group Hopf algebra of a group G over a field k) we classify these completely:
left coideal subalgebras of k[G] correspond bijectively to submonoids S of G, via
B = elements supported on S. For a finite group every submonoid is a subgroup, so coideal
subalgebras are exactly the group algebras k[H] of subgroups; for G = Z the nonnegative
integers give a coideal subalgebra that comes from no subgroup.
-/

namespace OMA.S_mo_261306

open TensorProduct

/-- B is a left coideal: Delta(B) lies in the image of B tensor k[G] in k[G] tensor k[G]. -/
def IsLeftCoideal (k G : Type) [Field k] [Group G] (B : Subalgebra k (MonoidAlgebra k G)) :
    Prop :=
  ∀ b ∈ B, Coalgebra.comul (R := k) b ∈
    LinearMap.range (TensorProduct.map (Subalgebra.toSubmodule B).subtype
      (LinearMap.id : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G))

theorem main :
    (∀ (k G : Type) [Field k] [Group G] (B : Subalgebra k (MonoidAlgebra k G)),
      IsLeftCoideal k G B ↔
        ∃ S : Submonoid G, ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G)) ∧
    (∀ (k G : Type) [Field k] [Group G] (S : Submonoid G),
      ∃ B : Subalgebra k (MonoidAlgebra k G), IsLeftCoideal k G B ∧
        ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G)) ∧
    (∀ (k G : Type) [Field k] [Group G] (S T : Submonoid G),
      (∀ x : MonoidAlgebra k G,
        (↑x.coeff.support : Set G) ⊆ (S : Set G) ↔ (↑x.coeff.support : Set G) ⊆ (T : Set G)) →
      S = T) ∧
    (∀ (G : Type) [Group G] [Finite G] (S : Submonoid G), ∀ g ∈ S, g⁻¹ ∈ S) ∧
    (∀ (k : Type) [Field k], ∃ B : Subalgebra k (MonoidAlgebra k (Multiplicative ℤ)),
      IsLeftCoideal k (Multiplicative ℤ) B ∧
      ¬ ∃ H : Subgroup (Multiplicative ℤ),
        ∀ x, x ∈ B ↔ (↑x.coeff.support : Set (Multiplicative ℤ)) ⊆ (H : Set (Multiplicative ℤ))) := by
  sorry

end OMA.S_mo_261306
