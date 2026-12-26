import OMAReductions.R_oeis_a083414_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a083414_R1_H2_R1.H1 := by
  intro n k hn1 hkn hcop
  have hne : k ≠ n := by
    rintro rfl
    have hgcd : k.gcd k = 1 := hcop
    rw [Nat.gcd_self] at hgcd
    omega
  refine ⟨by omega, fun hpk => ⟨0, by omega, by simpa using hpk⟩⟩
