import OMAReductions.R_oeis_a050412_R1_H2_R2_H3_R1
import Mathlib

-- Write n = 6t + 9. In order of increasing t, supply the exponent as 4j + r.
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a050412_R1_H2_R2_H3_R1.H1 := by
  rintro n hn _ ⟨a, ha⟩ hmod hne
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 48 ∧ n = 6 * t + 9 :=
    ⟨n / 6 - 1, by omega, by omega⟩
  interval_cases t
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 0, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by norm_num⟩
