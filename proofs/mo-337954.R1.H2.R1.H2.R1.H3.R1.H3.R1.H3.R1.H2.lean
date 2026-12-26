import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma four_dvd_sub_of_mod_eq {a b : ℕ} (h : a % 4 = b % 4) :
    (4 : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  refine ⟨(a / 4 : ℤ) - (b / 4 : ℤ), ?_⟩
  omega

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro u v w k q c
  dsimp only
  intro hdiv hmod4 heq
  set z : ℤ := (q : ℤ)
  set d : ℤ := ((6 * q + 1 : ℕ) : ℤ)
  set A : ℤ := u ^ 2 - 3 * v * w
  set B : ℤ := 3 * w ^ 2 - u * v
  set s0 : ℤ :=
    4 * (54 * z ^ 2 + 9 * z + 1) * B - (1 - 6 * z + 36 * z ^ 2 - 216 * z ^ 3) * A
  set R0 : ℤ := d * (54 * z ^ 2 + 9 * z + 1) * B + 324 * z ^ 4 * A
  set tq : ℤ := ((q * (q + 1) / 2 + 2 * q : ℕ) : ℤ)
  set tc : ℤ := ((c * (c + 1) / 2 : ℕ) : ℤ)
  set defect : ℤ :=
    4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3 -
      B ^ 3 * (d ^ 2 + 243 + 1944 * tq)
  have hd_eq : d = 6 * z + 1 := by
    dsimp only [d, z]
    push_cast
    ring
  have hAds : A + d * s0 = 4 * R0 := by
    dsimp only [s0, R0]
    rw [hd_eq]
    ring
  have hdef : 7776 * (defect / 7776) = defect := Int.mul_ediv_cancel' hdiv
  have h4 : (4 : ℤ) ∣ tc - tq :=
    OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.four_dvd_sub_of_mod_eq hmod4
  have h4mul : 4 * ((tc - tq) / 4) = tc - tq := Int.mul_ediv_cancel' h4
  have htc2 : 2 * tc = (c : ℤ) * ((c : ℤ) + 1) := by
    have htri := OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.two_mul_tri c
    dsimp only [tc]
    exact_mod_cast htri
  have hb2 : 243 * ((2 * c + 1 : ℕ) : ℤ) ^ 2 = 243 + 1944 * tc := by
    have h1 : ((2 * c + 1 : ℕ) : ℤ) = 2 * (c : ℤ) + 1 := by push_cast; ring
    rw [h1]
    linear_combination -972 * htc2
  have hmul :
      defect + 31104 * R0 ^ 2 * k + 1259712 * R0 * d * k ^ 2 + 17006112 * d ^ 2 * k ^ 3 =
        1944 * B ^ 3 * (tc - tq) := by
    have h7 := congrArg (fun x : ℤ => 7776 * x) heq
    linear_combination h7 - hdef + 1944 * B ^ 3 * h4mul
  have hshift :
      4 * (u ^ 3 - 9 * w ^ 3) +
        12 * A ^ 2 * (s0 + 162 * k) +
        12 * A * d * (s0 + 162 * k) ^ 2 +
        4 * d ^ 2 * (s0 + 162 * k) ^ 3 =
      (4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3) +
        1944 * (A + d * s0) ^ 2 * k +
        314928 * (A + d * s0) * d * k ^ 2 +
        17006112 * d ^ 2 * k ^ 3 := by
    ring
  calc
    4 * (u ^ 3 - 9 * w ^ 3) +
        12 * A ^ 2 * (s0 + 162 * k) +
        12 * A * d * (s0 + 162 * k) ^ 2 +
        4 * d ^ 2 * (s0 + 162 * k) ^ 3
        = (4 * (u ^ 3 - 9 * w ^ 3) + 12 * A ^ 2 * s0 + 12 * A * d * s0 ^ 2 + 4 * d ^ 2 * s0 ^ 3) +
            1944 * (4 * R0) ^ 2 * k +
            314928 * (4 * R0) * d * k ^ 2 +
            17006112 * d ^ 2 * k ^ 3 := by
          rw [hshift, hAds]
    _ = (defect + B ^ 3 * (d ^ 2 + 243 + 1944 * tq)) +
          31104 * R0 ^ 2 * k + 1259712 * R0 * d * k ^ 2 + 17006112 * d ^ 2 * k ^ 3 := by
          dsimp only [defect]
          ring
    _ = 1944 * B ^ 3 * (tc - tq) + B ^ 3 * (d ^ 2 + 243 + 1944 * tq) := by
          linear_combination hmul
    _ = B ^ 3 * (d ^ 2 + (243 + 1944 * tc)) := by
          ring
    _ = B ^ 3 * (d ^ 2 + 243 * ((2 * c + 1 : ℕ) : ℤ) ^ 2) := by
          rw [← hb2]
