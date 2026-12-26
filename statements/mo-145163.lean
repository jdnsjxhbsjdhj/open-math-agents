import Mathlib

/-!
# Two-dimensional representations: wild inertia acts through an abelian group unless p = 2

Source: https://mathoverflow.net/questions/145163

The post recalls that irreducible n-dimensional representations of the Weil group of a p-adic
field are parametrized by admissible characters of degree n extensions when p does not
divide n, asks whether such a description survives without that hypothesis, and singles out
n = 2 over extensions of Q_2 as the known complicated case.

A continuous finite-dimensional representation of the Weil group maps wild inertia onto a
finite p-group P. The theorem main isolates, for n = 2, the group-theoretic fact behind the
tame parametrization and its failure in the wild case:
1. if p is odd, a finite p-subgroup P of any group G acts through commuting matrices in every
   two-dimensional complex representation of G (so the restriction to P is a sum of
   characters, the input of the description by characters of quadratic extensions);
2. for p = 2 this fails: the matrices qA and qB satisfy the relations of the quaternion group
   of order 8 (qA^4 = 1, qB^2 = qA^2, qB qA = qA^3 qB), do not commute, and have no common
   eigenvector, so they give an irreducible two-dimensional representation of a 2-group with
   nonabelian image.
-/

namespace OMA.S_mo_145163

/-- The image of the generator i of the quaternion group of order 8. -/
noncomputable def qA : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The image of the generator j of the quaternion group of order 8. -/
noncomputable def qB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem main :
    (∀ (G : Type) [Group G] (P : Subgroup G) [Finite P] (p : ℕ) [Fact p.Prime],
      p ≠ 2 → IsPGroup p P →
      ∀ rho : G →* Matrix (Fin 2) (Fin 2) ℂ,
        ∀ x ∈ P, ∀ y ∈ P, rho x * rho y = rho y * rho x) ∧
    (qA ^ 4 = 1 ∧ qB ^ 2 = qA ^ 2 ∧ qB * qA = qA ^ 3 * qB ∧ qA * qB ≠ qB * qA ∧
      ∀ v : Fin 2 → ℂ, v ≠ 0 →
        ¬ ∃ α β : ℂ, qA.mulVec v = α • v ∧ qB.mulVec v = β • v) := by
  sorry

end OMA.S_mo_145163
