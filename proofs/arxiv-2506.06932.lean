import OMAStatements.S_arxiv_2506_06932
import Mathlib

open OMA.S_arxiv_2506_06932 Submodule

-- Multiplication by p followed by the quotient map is a surjection g whose kernel is
-- nextLattice p d m, so the first isomorphism theorem gives the equivalence.
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932.main := by
  intro p _ d m
  have b (n) (x : Matrix d d ℤ_[p]) :
      (p : ℤ_[p]) • x ∈ lattice p d (n + 1) ↔ x ∈ lattice p d n := by
    simp [lattice, scale, pow_succ', mul_assoc, ← Matrix.ext_iff, NeZero.ne]
  let g := (nextLattice p d (m + 1)).mkQ ∘ₗ
    ((p : ℤ_[p]) • (lattice p d m).subtype).codRestrict _ fun A => (b _ _).2 A.2
  rw [show nextLattice p d m = g.ker by ext; simp [g]; exact (b _ _).symm]
  use g.quotKerEquivOfSurjective ((mkQ_surjective _).comp fun ⟨_, y, h⟩ =>
    ⟨⟨_, y, rfl⟩, Subtype.ext (by simp [← h, scale, pow_succ', mul_smul])⟩)
  rintro A ⟨⟩ rfl
  rfl
