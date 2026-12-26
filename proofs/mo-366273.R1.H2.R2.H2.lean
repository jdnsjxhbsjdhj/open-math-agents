import OMAReductions.R_mo_366273_R1_H2_R2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H2

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

lemma fam_two_sq (k : ℤ) :
    ∃ z u v : ℤ, 2 * (2 * k ^ 2) = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  refine ⟨0, 1, k, ?_⟩
  unfold g
  ring

lemma fam_neg_sq (k : ℤ) :
    ∃ z u v : ℤ, 2 * (-k ^ 2) = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  refine ⟨0, 0, k, ?_⟩
  unfold g
  ring

lemma fam_triangular (k m : ℤ) (h : 2 * m = k * (k - 1)) :
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  rw [← rep_iff_same_parity]
  refine ⟨k, 1 - k, 0, ?_⟩
  rw [h]
  unfold g
  ring

lemma fam_pell (u a k : ℤ) :
    ∃ z w v : ℤ,
      2 * (g u + a * (2 * a + 1) ^ 2 - (3 * u - 1) * a * (3 * a + 2) * k ^ 2) =
        g z + 2 * g w + 2 * (3 * w - 1) * v ^ 2 := by
  refine ⟨-2 * (3 * u - 1) * k ^ 2 + (2 * a + 1), u,
    2 * (3 * u - 1) * k ^ 3 - (3 * a + 1) * k, ?_⟩
  unfold g
  ring

lemma fam_linear_cancel (u b m : ℤ)
    (h : 2 * m = 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b) :
    ∃ z w v : ℤ, 2 * m = g z + 2 * g w + 2 * (3 * w - 1) * v ^ 2 := by
  refine ⟨-2 * u + 1 - b, u, u + b, ?_⟩
  rw [h]
  unfold g
  ring

end OMA.P_mo_366273_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2.H2 :=
  ⟨OMA.P_mo_366273_R1_H2_R2_H2.fam_two_sq,
   OMA.P_mo_366273_R1_H2_R2_H2.fam_neg_sq,
   OMA.P_mo_366273_R1_H2_R2_H2.fam_triangular,
   OMA.P_mo_366273_R1_H2_R2_H2.fam_pell,
   OMA.P_mo_366273_R1_H2_R2_H2.fam_linear_cancel⟩
