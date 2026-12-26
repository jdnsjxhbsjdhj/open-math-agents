import OMAReductions.R_mo_337954_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H1

lemma booker_lift {a : ℤ} {b d m : ℕ}
    (htr : 2 * a + (b : ℤ) = (d : ℤ))
    (hnorm : (d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2) = 8 * (m : ℤ) ^ 3 - 3) :
    243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 := by
  have hint : 243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 + 12 = 32 * (m : ℤ) ^ 3 := by
    have h1 : 243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 =
        (d : ℤ) * ((2 * a + (b : ℤ)) ^ 2 + 243 * (b : ℤ) ^ 2) := by
      rw [htr]
      ring
    have h2 : (d : ℤ) * ((2 * a + (b : ℤ)) ^ 2 + 243 * (b : ℤ) ^ 2) =
        4 * ((d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2)) := by
      ring
    rw [h1, h2, hnorm]
    ring
  exact_mod_cast hint

lemma odd_of_norm {a : ℤ} {b d m : ℕ}
    (hnorm : (d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2) = 8 * (m : ℤ) ^ 3 - 3) :
    Odd d := by
  rw [Nat.odd_iff]
  by_contra h
  have hd2 : (2 : ℤ) ∣ (d : ℤ) := by omega
  rcases hd2 with ⟨k, hk⟩
  rw [hk, mul_assoc] at hnorm
  omega

lemma not_three_dvd_of_booker {b d m : ℕ}
    (hbooker : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3) :
    ¬ 3 ∣ d := by
  rintro ⟨k, rfl⟩
  have hm9 : (32 * m ^ 3) % 9 = 3 := by
    have hmod := congrArg (· % 9) hbooker
    have hlhs : (243 * (3 * k) * b ^ 2 + (3 * k) ^ 3 + 12) % 9 = 3 := by
      have hrewrite : 243 * (3 * k) * b ^ 2 + (3 * k) ^ 3 + 12 =
          9 * (81 * k * b ^ 2 + 3 * k ^ 3 + 1) + 3 := by
        ring
      rw [hrewrite]
      omega
    omega
  have hcube : ∀ r : ℕ, (32 * (3 * (m / 3) + r) ^ 3) % 9 = (32 * r ^ 3) % 9 := by
    intro r
    have h : 32 * (3 * (m / 3) + r) ^ 3 =
        9 * (32 * (3 * (m / 3) ^ 3 + 3 * (m / 3) ^ 2 * r + (m / 3) * r ^ 2)) + 32 * r ^ 3 := by
      ring
    rw [h]
    omega
  have hmr_eq : (32 * (m % 3) ^ 3) % 9 = 3 := by
    have h1 := hcube (m % 3)
    rw [Nat.div_add_mod m 3] at h1
    omega
  have hmr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmr with hr | hr | hr <;> rw [hr] at hmr_eq <;> norm_num at hmr_eq

end OMA.P_mo_337954_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1.H1 := by
  intro a b d m htr hnorm
  have hbooker := OMA.P_mo_337954_R1_H2_R1_H1.booker_lift htr hnorm
  exact ⟨OMA.P_mo_337954_R1_H2_R1_H1.odd_of_norm hnorm,
    OMA.P_mo_337954_R1_H2_R1_H1.not_three_dvd_of_booker hbooker, hbooker⟩
