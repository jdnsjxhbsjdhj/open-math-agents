import Mathlib

/-!
# Quadratic contraction across the orthogonal seven-dimensional summands

Roland Abuaf and Laurent Manivel, *Gradings of Lie algebras, magical spin
geometries and matrix factorizations*, Lemma 2.3.3.
https://arxiv.org/abs/1901.07252

In bases of the orthogonal summands, the two three-vectors are alternating
forms on the respective dual spaces. Polarizing each and contracting its
two exterior-square factors with the induced form gives Θ. The ordered
pair sum counts each pair of wedge basis elements four times.
-/

namespace OMA.S_arxiv_1901_07252

abbrev Index := Fin 7 ⊕ Fin 7
abbrev ThreeVector := (Fin 7 → ℂ) [⋀^Fin 3]→ₗ[ℂ] ℂ
abbrev Polarization := Index → (Index × Index) → ℂ

noncomputable def coordinates (ω : ThreeVector) (i j k : Fin 7) : ℂ :=
  ω ![Pi.single i 1, Pi.single j 1, Pi.single k 1]

noncomputable def leftPol (ω : ThreeVector) : Polarization
  | .inl i, (.inl j, .inl k) => coordinates ω i j k
  | _, _ => 0

noncomputable def rightPol (ω : ThreeVector) : Polarization
  | .inr i, (.inr j, .inr k) => coordinates ω i j k
  | _, _ => 0

noncomputable def wedgePair (Q : Matrix Index Index ℂ) (a b : Index × Index) : ℂ :=
  Q a.1 b.1 * Q a.2 b.2 - Q a.1 b.2 * Q a.2 b.1

noncomputable def contract (Q : Matrix Index Index ℂ) (A B : Polarization) :
    Matrix Index Index ℂ :=
  fun i j => ∑ a, ∑ b, A i a * wedgePair Q a b * B j b

noncomputable def theta (Q : Matrix Index Index ℂ) (A : Polarization) : Matrix Index Index ℂ :=
  (4 : ℂ)⁻¹ • (contract Q A A * Q)

theorem main : ∀ (Q : Matrix Index Index ℂ), Q.IsSymm → IsUnit Q.det →
    (∀ i j, Q (.inl i) (.inr j) = 0) → ∀ ω ω' : ThreeVector,
    theta Q (leftPol ω - rightPol ω') = theta Q (leftPol ω) + theta Q (rightPol ω') := by
  sorry

end OMA.S_arxiv_1901_07252
