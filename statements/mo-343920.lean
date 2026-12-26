import Mathlib

/-!
# Heegaard gluing matrices: which subgroups of the symplectic group control H_1

Source: https://mathoverflow.net/questions/343920
Credit: @Kay0k1

A genus g Heegaard gluing acts on H_1 of the surface by a symplectic matrix with blocks
A B C D. With the handlebody Lagrangian spanned by the first g coordinates, H_1 of the closed
manifold with coefficients in R is the cokernel of the lower left block C.
-/

namespace OMA.S_mo_343920

open Matrix

/-- First homology of the glued manifold: cokernel of the lower left block. -/
abbrev H1 {g : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :=
  (Fin g → R) ⧸ LinearMap.range (Matrix.mulVecLin M.toBlocks₂₁)

/-- Symplectic handlebody subgroup: symplectic and preserving the Lagrangian. -/
def Handlebody {g : ℕ} {R : Type} [CommRing R]
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) : Prop :=
  M ∈ Matrix.symplecticGroup (Fin g) R ∧ M.toBlocks₂₁ = 0

theorem main :
    ∀ (g : ℕ) (R : Type) [CommRing R],
      -- (1) H_1 depends only on the double coset by the handlebody subgroup
      (∀ P M Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R, Handlebody P → Handlebody Q →
        Nonempty (H1 (P * M * Q) ≃ₗ[R] H1 M)) ∧
      -- (2) homology spheres over R are exactly the double coset of J
      (∀ M ∈ Matrix.symplecticGroup (Fin g) R,
        (Subsingleton (H1 M) ↔ IsUnit M.toBlocks₂₁.det) ∧
        (Subsingleton (H1 M) ↔
          ∃ P Q, Handlebody P ∧ Handlebody Q ∧ M = P * Matrix.J (Fin g) R * Q)) ∧
      -- (3) level subgroups: the kernel of reduction fixes H_1 with reduced coefficients
      (∀ (S : Type) [CommRing S] (f : R →+* S)
          (K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R), K.map f = 1 →
        Subsingleton (H1 ((Matrix.J (Fin g) R * K).map f)) ∧
        Nonempty (H1 (K.map f) ≃ₗ[S] (Fin g → S))) ∧
      -- (4) every symmetric matrix is a presentation matrix of some gluing
      (∀ T : Matrix (Fin g) (Fin g) R, T.transpose = T →
        Matrix.fromBlocks 1 0 T 1 ∈ Matrix.symplecticGroup (Fin g) R) := by
  sorry

end OMA.S_mo_343920
