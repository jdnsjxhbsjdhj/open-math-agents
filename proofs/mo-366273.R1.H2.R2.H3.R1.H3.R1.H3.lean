import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

lemma fam_master_even_pell (u c q al z0 v1 T wv m : ℤ)
    (hu : 2 * (3 * u - 1) = c * q ^ 2 * al ^ 3)
    (hz : 3 * z0 - 1 = -2 * al * v1)
    (hw : q * wv = c * T ^ 3 + v1 * T)
    (hm : 2 * m = 2 * g u + g z0 + c * al * (al ^ 2 * v1 ^ 2 - z0 * (3 * z0 - 2)) * T ^ 2) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  refine ⟨-c * al * T ^ 2 + z0, u, wv, ?_⟩
  rw [hm]
  unfold g
  have h1 : 2 * (3 * u - 1) * wv ^ 2 = c * al ^ 3 * (c * T ^ 3 + v1 * T) ^ 2 := by
    calc
      2 * (3 * u - 1) * wv ^ 2 = c * al ^ 3 * (q * wv) ^ 2 := by
        linear_combination wv ^ 2 * hu
      _ = c * al ^ 3 * (c * T ^ 3 + v1 * T) ^ 2 := by rw [hw]
  rw [h1]
  linear_combination -al ^ 2 * c ^ 2 * T ^ 4 * hz

lemma fam_master_odd_pell (u c q al z0 v1 T w m : ℤ)
    (hu : 6 * u + 1 = c * q ^ 2 * al ^ 3)
    (hz : 3 * z0 - 1 = -al * v1)
    (hw : q * (2 * w + 1) = 2 * c * T ^ 3 + v1 * T)
    (hm : 8 * m = 4 * g z0 + 4 * g (u + 1) + 4 * g u - (6 * u + 1) +
      c * al * (al ^ 2 * v1 ^ 2 - 12 * z0 ^ 2 + 8 * z0) * T ^ 2) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, -c * al * T ^ 2 + z0, ?_⟩
  have h4 : 4 * (2 * m) = 4 * (g (u + 1 + w) + g (u - w) + g (-c * al * T ^ 2 + z0)) := by
    have hq : (6 * u + 1) * (2 * w + 1) ^ 2 = c * al ^ 3 * (2 * c * T ^ 3 + v1 * T) ^ 2 := by
      calc
        (6 * u + 1) * (2 * w + 1) ^ 2 = c * al ^ 3 * (q * (2 * w + 1)) ^ 2 := by
          linear_combination (2 * w + 1) ^ 2 * hu
        _ = c * al ^ 3 * (2 * c * T ^ 3 + v1 * T) ^ 2 := by rw [hw]
    have hodd : 4 * (g (u + 1 + w) + g (u - w)) =
        4 * g (u + 1) + 4 * g u - (6 * u + 1) + (6 * u + 1) * (2 * w + 1) ^ 2 := by
      unfold g
      ring
    have hcomb : 4 * (g (u + 1 + w) + g (u - w) + g (-c * al * T ^ 2 + z0)) =
        4 * g (u + 1) + 4 * g u - (6 * u + 1) +
        c * al ^ 3 * (2 * c * T ^ 3 + v1 * T) ^ 2 + 4 * g (-c * al * T ^ 2 + z0) := by
      linarith [hodd, hq]
    rw [hcomb]
    unfold g at hm ⊢
    linear_combination hm - 4 * al ^ 2 * c ^ 2 * T ^ 4 * hz
  linarith

lemma fam_master_shifted_pell (u c q al z0 z1 v0 v1 v2 T wv m : ℤ)
    (hu : 2 * (3 * u - 1) = c * q ^ 2 * al ^ 3)
    (hw : q * wv = c * T ^ 3 + v2 * T ^ 2 + v1 * T + v0)
    (h5 : 2 * al * v2 + 3 * z1 = 0)
    (h4 : 2 * al ^ 2 * c * v1 + al ^ 2 * v2 ^ 2 + 3 * al * c * z0 - al * c - 3 * z1 ^ 2 = 0)
    (h3 : 2 * al ^ 3 * c ^ 2 * v0 + 2 * al ^ 3 * c * v1 * v2 -
      6 * al * c * z0 * z1 + 2 * al * c * z1 + z1 ^ 3 = 0)
    (hm : 2 * m =
      (2 * al ^ 3 * c * v0 * v2 + al ^ 3 * c * v1 ^ 2 - 3 * al * c * z0 ^ 2 +
        2 * al * c * z0 + 3 * z0 * z1 ^ 2 - z1 ^ 2) * T ^ 2 +
      (2 * al ^ 3 * c * v0 * v1 + 3 * z0 ^ 2 * z1 - 2 * z0 * z1) * T +
      (al ^ 3 * c * v0 ^ 2 + 2 * g u + g z0)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  refine ⟨-c * al * T ^ 2 + z1 * T + z0, u, wv, ?_⟩
  rw [hm]
  unfold g
  have h1 : 2 * (3 * u - 1) * wv ^ 2 =
      c * al ^ 3 * (c * T ^ 3 + v2 * T ^ 2 + v1 * T + v0) ^ 2 := by
    calc
      2 * (3 * u - 1) * wv ^ 2 = c * al ^ 3 * (q * wv) ^ 2 := by
        linear_combination wv ^ 2 * hu
      _ = c * al ^ 3 * (c * T ^ 3 + v2 * T ^ 2 + v1 * T + v0) ^ 2 := by rw [hw]
  rw [h1]
  linear_combination -al ^ 2 * c ^ 2 * T ^ 5 * h5 - al * c * T ^ 4 * h4 - T ^ 3 * h3

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1.H3 :=
  ⟨OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H3.fam_master_even_pell,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H3.fam_master_odd_pell,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H3.fam_master_shifted_pell⟩
