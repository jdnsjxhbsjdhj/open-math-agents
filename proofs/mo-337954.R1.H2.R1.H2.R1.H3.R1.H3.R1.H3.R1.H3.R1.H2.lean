import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma tq_six_mul (r : ℕ) :
    (6 * r) * (6 * r + 1) / 2 + 2 * (6 * r) = 18 * r ^ 2 + 15 * r := by
  have hmul : (6 * r) * (6 * r + 1) = 2 * (3 * r * (6 * r + 1)) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega : 0 < 2)]
  ring

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro u v' w j r c q v d A B Bp s0 R0 R0p tq tc C256 defect hdiv hcol hmod32 hcube
  have htq_nat : (6 * r) * (6 * r + 1) / 2 + 2 * (6 * r) = 18 * r ^ 2 + 15 * r :=
    OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.tq_six_mul r
  have hB : B = 3 * Bp := by
    dsimp only [B, Bp, v]
    ring
  have hR0 : R0 = 3 * R0p := by
    have h6r : ((6 * r : ℕ) : ℤ) = 6 * (r : ℤ) := by push_cast; rfl
    dsimp only [R0, R0p, q]
    rw [h6r, hB]
    ring
  rcases hdiv with ⟨D, hD⟩
  have hdef1 : defect / 1679616 = D := by
    rw [hD]
    exact Int.mul_ediv_cancel_left D (by norm_num)
  have hdef2 : defect / 7776 = 216 * D := by
    have hD2 : defect = 7776 * (216 * D) := by
      rw [hD]
      ring
    rw [hD2]
    exact Int.mul_ediv_cancel_left (216 * D) (by norm_num)
  have h32_dvd : (32 : ℤ) ∣ tc - tq := by
    dsimp only [tc, tq, q]
    rw [htq_nat]
    have hmod_z :
        (((c * (c + 1) / 2 : ℕ) : ℤ)) % 32 = (((18 * r ^ 2 + 15 * r : ℕ) : ℤ)) % 32 := by
      exact_mod_cast hmod32
    omega
  rcases h32_dvd with ⟨h, hh⟩
  have hdiv32 : (tc - tq) / 32 = h := by
    rw [hh]
    exact Int.mul_ediv_cancel_left h (by norm_num)
  have hdiv4 : (tc - tq) / 4 = 8 * h := by
    have hh4 : tc - tq = 4 * (8 * h) := by
      rw [hh]
      ring
    rw [hh4]
    exact Int.mul_ediv_cancel_left (8 * h) (by norm_num)
  rw [hdef1] at hcol
  rw [hdiv32] at hcube
  rw [hdef2, hdiv4, hR0, hB]
  have hd_pos : (0 : ℤ) < 243 * d := by
    dsimp only [d, q]
    positivity
  have hd_ne : 243 * d ≠ 0 := ne_of_gt hd_pos
  apply mul_left_cancel₀ hd_ne
  linear_combination 216 * hcol + 216 * hcube
