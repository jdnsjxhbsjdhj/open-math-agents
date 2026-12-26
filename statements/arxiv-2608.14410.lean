import Mathlib

/-!
# Determinant of adjacent normalized rod directions

Yu Chen, *One-sided type-D Ricci-flat multi-centre metrics*, equation (3.139).
https://arxiv.org/abs/2608.14410

The rod direction is given by the two signed-moment expressions in (3.134).
The matrix in (3.138) has two consecutive rod directions as columns.
The equality is algebraic in the positions, charges, and metric constants.
-/

namespace OMA.S_arxiv_2608_14410

def rodSum {n : ℕ} (k : ℕ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, if i.val < k then f i else -f i

noncomputable def rodDirection {n : ℕ} (α z : Fin n → ℝ) (β k₁ k₂ : ℝ) (k : ℕ) : ℝ × ℝ :=
  (k₂ / k₁ * ((-β + rodSum k (fun i => α i * z i)) ^ 2 -
      rodSum k α * rodSum k (fun i => α i * z i ^ 2)),
    k₂ * rodSum k α)

theorem main : ∀ {n : ℕ} (α z : Fin n → ℝ) (β k₁ k₂ : ℝ) (k : Fin n),
    let v := rodDirection α z β k₁ k₂ k.val
    let w := rodDirection α z β k₁ k₂ (k.val + 1)
    Matrix.det !![v.1, w.1; v.2, w.2] =
      (2 * k₂ ^ 2 * α k / k₁) *
        (β + rodSum k.val (fun i => α i * (z k - z i))) ^ 2 := by
  sorry

end OMA.S_arxiv_2608_14410
