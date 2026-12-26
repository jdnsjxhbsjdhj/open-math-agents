import Mathlib

/- The wonderful compactification of SL n modulo S(GL 2 times GL n-2) as a familiar variety: the blow up of Gr(2,n) times Gr(n-2,n) along the flag variety of pairs with V inside W. Over any field, a point of this blow up is a triple of a plane V, a subspace W of codimension 2, and a nonzero map phi from V to E mod W taken up to scalar, such that the canonical map from V to E mod W is a multiple of phi. The theorem classifies the orbits of GL(E): two points lie in one orbit exactly when the dimension of V meet W and the rank of phi agree. For dim E at least 4 exactly four types occur, namely (0,2), (1,1), (2,2), (2,1) for (dim of V meet W, rank of phi), which is the pattern of a wonderful compactification of rank 2: an open orbit, the space of transverse pairs, two boundary divisor orbits and one closed orbit. The last clause is the normal chart of the blow up: the determinant of t times a normalised 2 by 2 matrix is t squared times a smooth factor a minus b c, which is independent of the exceptional coordinate t, so the strict transform meets the exceptional divisor transversally. The scheme structure of the blow up, the identification with the wonderful compactification by its uniqueness theorem and the cohomology are not formalised. -/
namespace OMA.S_mo_100423

open Module

variable (K E : Type*) [Field K] [AddCommGroup E] [Module K E]

structure Point where
  V : Submodule K E
  W : Submodule K E
  phi : V →ₗ[K] E ⧸ W
  dimV : finrank K V = 2
  dimW : finrank K W + 2 = finrank K E
  phi_ne : phi ≠ 0
  incidence : ∃ t : K, W.mkQ ∘ₗ V.subtype = t • phi

variable {K E}

def SameOrbit (p q : Point K E) : Prop :=
  ∃ (g : E ≃ₗ[K] E) (hV : ∀ v ∈ p.V, g v ∈ q.V) (_ : p.V.map (g : E →ₗ[K] E) = q.V)
    (hW : p.W.map (g : E →ₗ[K] E) = q.W) (s : K), s ≠ 0 ∧
    ∀ v : p.V, q.phi ⟨g v, hV v v.2⟩ = s • Submodule.Quotient.equiv p.W q.W g hW (p.phi v)

noncomputable def meetDim (p : Point K E) : ℕ := finrank K (p.V ⊓ p.W : Submodule K E)

noncomputable def phiRank (p : Point K E) : ℕ := finrank K (LinearMap.range p.phi)

theorem main :
    (∀ (K E : Type) [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E],
      (∀ p q : Point K E, SameOrbit p q ↔ meetDim p = meetDim q ∧ phiRank p = phiRank q) ∧
      (4 ≤ finrank K E → ∀ d r : ℕ,
        (∃ p : Point K E, meetDim p = d ∧ phiRank p = r) ↔
          (d = 0 ∧ r = 2) ∨ (d = 1 ∧ r = 1) ∨ (d = 2 ∧ r = 2) ∨ (d = 2 ∧ r = 1))) ∧
    (∀ (R : Type) [CommRing R] (t a b c : R),
      (t • !![a, b; c, 1]).det = t ^ 2 * (a - b * c)) ∧
    (∀ (R : Type) [CommRing R],
      MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2 :
          MvPolynomial (Fin 4) R) = 1 ∧
      MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2 :
          MvPolynomial (Fin 4) R) = 0) := by
  sorry

end OMA.S_mo_100423
