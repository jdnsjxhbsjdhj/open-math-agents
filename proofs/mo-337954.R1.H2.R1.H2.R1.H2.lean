import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H2

private lemma odd_b_of_booker {d m b : ℕ} (hd_odd : d % 2 = 1)
    (heq : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3) : b % 2 = 1 := by
  by_contra hb
  have hb0 : b % 2 = 0 := by omega
  have hmod : (243 * d * b ^ 2 + d ^ 3 + 12) % 2 = (32 * m ^ 3) % 2 :=
    congrArg (· % 2) heq
  have hd3 : d ^ 3 % 2 = 1 := by
    rw [Nat.pow_mod, hd_odd]
  have hb2 : b ^ 2 % 2 = 0 := by
    rw [Nat.pow_mod, hb0]
  simp [Nat.add_mod, Nat.mul_mod, hd_odd, hd3, hb2] at hmod

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H2 := by
  intro d m b hd6 hdm heq
  have hd_odd : d % 2 = 1 := by omega
  have hb_odd : b % 2 = 1 := OMA.P_mo_337954_R1_H2_R1_H2_R1_H2.odd_b_of_booker hd_odd heq
  set s : ℕ := d / 2
  set r : ℕ := b / 2
  have hd_eq : (d : ℤ) = 2 * (s : ℤ) + 1 := by omega
  have hb_eq : (b : ℤ) = 2 * (r : ℤ) + 1 := by omega
  refine ⟨(s : ℤ) - (r : ℤ), by omega, ?_⟩
  have heqz : 243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 + 12 = 32 * (m : ℤ) ^ 3 := by
    exact_mod_cast heq
  have hid :
      4 * ((d : ℤ) * (((s : ℤ) - (r : ℤ)) ^ 2 + ((s : ℤ) - (r : ℤ)) * (b : ℤ) +
        61 * (b : ℤ) ^ 2)) =
        243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 := by
    rw [hd_eq, hb_eq]
    ring
  linarith
