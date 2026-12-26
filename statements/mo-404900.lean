import Mathlib

/- GIT quotients of projective over affine varieties stay projective over affine. Algebraic core: if R is a noetherian graded commutative ring and S is a graded subring with an S linear Reynolds retraction (the invariants of a linearly reductive group), then S is noetherian and is generated over its degree zero part by finitely many homogeneous elements, so Proj S is projective over Spec of degree zero invariants. This holds for every linearization. Construction of the scheme Proj and of the Reynolds operator for reductive groups is not formalized. -/
namespace OMA.S_mo_404900

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
    (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] (S : Subring R)
    (homog : ∀ x ∈ S, ∀ n, (DirectSum.decompose 𝒜 x n : R) ∈ S)
    (ρ : R → R) (mem : ∀ x, ρ x ∈ S) (fix : ∀ x ∈ S, ρ x = x)
    (add : ∀ x y, ρ (x + y) = ρ x + ρ y) (lin : ∀ a ∈ S, ∀ x, ρ (a * x) = a * ρ x),
    IsNoetherianRing S ∧
    ∃ F : Finset R, (∀ f ∈ F, f ∈ S ∧ ∃ d, 0 < d ∧ f ∈ 𝒜 d) ∧
      Subring.closure ({x : R | x ∈ S ∧ x ∈ 𝒜 0} ∪ (F : Set R)) = S := by
  sorry

end OMA.S_mo_404900
