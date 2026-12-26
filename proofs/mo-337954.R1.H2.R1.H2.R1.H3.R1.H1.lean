import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro u v w r s t d m hd1 hdm hnu hc0 hc1 hc2
  have hmul :
      (u ^ 3 + 3 * v ^ 3 + 9 * w ^ 3 - 9 * u * v * w) *
        (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) =
      (u * r + 3 * v * t + 3 * w * s) ^ 3 +
        3 * (u * s + v * r + 3 * w * t) ^ 3 +
        9 * (u * t + v * s + w * r) ^ 3 -
        9 * (u * r + 3 * v * t + 3 * w * s) *
          (u * s + v * r + 3 * w * t) *
          (u * t + v * s + w * r) := by
    ring
  rw [← hnu, hc0, hc1, hc2] at hmul
  have hnorm :
      (d : ℤ) * (r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t) =
        8 * (m : ℤ) ^ 3 - 3 := by
    linarith
  refine ⟨hnorm, ?_⟩
  have hm1 : 1 ≤ m := by omega
  have h3le : 3 ≤ 8 * m ^ 3 := by
    have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
    omega
  have hcast : ((8 * m ^ 3 - 3 : ℕ) : ℤ) = 8 * (m : ℤ) ^ 3 - 3 := by
    rw [Nat.cast_sub h3le]
    push_cast
    ring
  exact Int.ofNat_dvd.mp ⟨r ^ 3 + 3 * s ^ 3 + 9 * t ^ 3 - 9 * r * s * t, by linarith⟩
