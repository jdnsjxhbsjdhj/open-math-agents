import Mathlib

/-!
# The exponent dim(X)/2 of the period-index conjecture for topological Brauer classes on real tori of dimension 2 g

Source: https://arxiv.org/abs/2411.17604
Credit: @Kay0k1

The article conjectures that ind(alpha) divides per(alpha)^(dim X / 2) for unramified Brauer classes on a projective hyperkaehler manifold X,
and proves it when X has a Lagrangian fibration.  The general fibre of such a fibration is an abelian variety of dimension g = dim X / 2.

main treats the topological model of one fibre.  A complex torus of dimension g is V / L with L free of rank 2 g; a class of order
dividing N in H^2(V / L, ℤ/N), hence the Brauer class it defines, is given by an alternating integral form om on L modulo N.  A finite covering
of degree d is a subgroup of L of index d, and the class dies on it as soon as om vanishes there modulo N; then the index of the class
divides d.

1. For each such class there is a covering of degree dividing N^g on which the class dies.
2. The exponent g is optimal: for the standard symplectic form the degree of each such covering is divisible by N^g.
-/

namespace OMA.S_arxiv_2411_17604

/-- The lattice of rank 2 g. -/
abbrev Lat (g : ℕ) := Fin g ⊕ Fin g → ℤ

/-- The class of the form om modulo N dies on the covering given by the subgroup H. -/
def Splits {g : ℕ} (om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ) (N : ℕ) (H : AddSubgroup (Lat g)) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, (N : ℤ) ∣ om x y

theorem main : ∀ (g N : ℕ), 0 < N →
    (∀ om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ, (∀ x, om x x = 0) → ∃ H : AddSubgroup (Lat g), H.index ∣ N ^ g ∧ Splits om N H) ∧
    ∃ om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ, (∀ x y, om x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))) ∧
      (∀ x, om x x = 0) ∧ ∀ H : AddSubgroup (Lat g), Splits om N H → N ^ g ∣ H.index := by
  sorry

end OMA.S_arxiv_2411_17604
