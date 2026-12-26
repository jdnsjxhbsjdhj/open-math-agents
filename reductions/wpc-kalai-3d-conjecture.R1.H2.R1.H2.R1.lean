import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1

open OMA.S_wpc_kalai_3d_conjecture

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 6 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ S.card →
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 6 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ S.card →
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1
