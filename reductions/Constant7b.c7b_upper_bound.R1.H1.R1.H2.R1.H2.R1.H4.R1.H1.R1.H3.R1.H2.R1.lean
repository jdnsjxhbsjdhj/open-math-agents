import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open Real

private theorem primitive_mod_two {a b c : ℤ} (hg : Int.gcd a (Int.gcd b c) = 1) :
    a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1 := by
  by_contra h
  push Not at h
  have ha : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
  have hb : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero (by omega)
  have hc : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero (by omega)
  have hd := Int.dvd_coe_gcd ha (Int.dvd_coe_gcd hb hc)
  rw [hg] at hd
  norm_num at hd

private theorem dot_mod_two (a b c r s q : ℤ) :
    (a * r + b * s + c * q) % 2 =
      (a % 2 * (r % 2) + b % 2 * (s % 2) + c % 2 * (q % 2)) % 2 := by
  have hr := (Int.mod_modEq a 2).symm.mul (Int.mod_modEq r 2).symm
  have hs := (Int.mod_modEq b 2).symm.mul (Int.mod_modEq s 2).symm
  have hq := (Int.mod_modEq c 2).symm.mul (Int.mod_modEq q 2).symm
  exact ((hr.add hs).add hq).eq

private theorem abs_cast_int (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem lower_bound {ω : ℝ} {a b c q r s : ℤ} {B : ℕ}
    (hB : 0 < (B : ℝ)) (ha : |(a : ℝ)| ≤ (B : ℝ)) (hb : |(b : ℝ)| ≤ (B : ℝ))
    (hq : 0 < q)
    (hqB : (q : ℝ) ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)))
    (hr : |(q : ℝ) * Real.pi - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)))
    (hs : |(q : ℝ) * ω - (s : ℝ)| ≤ 1 / (4 * (B : ℝ)))
    (hdot : a * r + b * s + c * q ≠ 0) :
    Real.exp (-(89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ≤
      2 * |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| := by
  let L : ℝ := (a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)
  let d : ℤ := a * r + b * s + c * q
  have hd : 1 ≤ |(d : ℝ)| := by
    rw [abs_cast_int]
    exact_mod_cast (Int.natAbs_pos.mpr hdot)
  have haerr : |(a : ℝ) * ((q : ℝ) * Real.pi - (r : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |(a : ℝ)| * |(q : ℝ) * Real.pi - (r : ℝ)|
        ≤ (B : ℝ) * (1 / (4 * (B : ℝ))) :=
          mul_le_mul ha hr (abs_nonneg _) hB.le
      _ = 1 / 4 := by field_simp
  have hberr : |(b : ℝ) * ((q : ℝ) * ω - (s : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |(b : ℝ)| * |(q : ℝ) * ω - (s : ℝ)|
        ≤ (B : ℝ) * (1 / (4 * (B : ℝ))) :=
          mul_le_mul hb hs (abs_nonneg _) hB.le
      _ = 1 / 4 := by field_simp
  have herr : |(q : ℝ) * L - (d : ℝ)| ≤ 1 / 2 := by
    rw [show (q : ℝ) * L - (d : ℝ) =
        (a : ℝ) * ((q : ℝ) * Real.pi - (r : ℝ)) +
        (b : ℝ) * ((q : ℝ) * ω - (s : ℝ)) by
      dsimp [L, d]
      push_cast
      ring]
    linarith only [abs_add_le ((a : ℝ) * ((q : ℝ) * Real.pi - (r : ℝ)))
      ((b : ℝ) * ((q : ℝ) * ω - (s : ℝ))), haerr, hberr]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htri : |(d : ℝ)| ≤ (q : ℝ) * |L| + 1 / 2 := by
    calc |(d : ℝ)| = |(q : ℝ) * L - ((q : ℝ) * L - (d : ℝ))| := by
          congr 1
          ring
      _ ≤ |(q : ℝ) * L| + |(q : ℝ) * L - (d : ℝ)| := by
        rw [sub_eq_add_neg, ← abs_neg ((q : ℝ) * L - (d : ℝ))]
        exact abs_add_le _ _
      _ ≤ (q : ℝ) * |L| + 1 / 2 := by
        rw [abs_mul, abs_of_pos hqpos]
        linarith only [herr]
  have hproduct : 1 ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) * (2 * |L|) := by
    have hqL := mul_le_mul_of_nonneg_right hqB (abs_nonneg L)
    linarith only [hd, htri, hqL]
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  rwa [mul_comm]

private theorem norm_eq_twice_abs (a b c : ℤ) (ω : ℝ) :
    ‖((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
      (b : ℂ) * (2 * (ω : ℂ))‖ =
    2 * |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| := by
  have hform :
      ((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
        (b : ℂ) * (2 * (ω : ℂ)) =
      ((2 * ((a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)) : ℝ) : ℂ) := by
    push_cast
    calc
      _ = 2 * (c : ℂ) - 2 * (a : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) +
          2 * (b : ℂ) * (ω : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hform, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

-- The three residues detect the first, second and third coefficient, respectively.
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ N : ℕ, ∀ B : ℕ, N ≤ B → ∃ q r s : ℤ,
    0 < q ∧
    (q : ℝ) ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ∧
    q % 2 = 0 ∧ r % 2 = 1 ∧ s % 2 = 0 ∧
    |(q : ℝ) * Real.pi - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (s : ℝ)| ≤ 1 / (4 * (B : ℝ))

def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ N : ℕ, ∀ B : ℕ, N ≤ B → ∃ q r s : ℤ,
    0 < q ∧
    (q : ℝ) ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ∧
    q % 2 = 0 ∧ r % 2 = 0 ∧ s % 2 = 1 ∧
    |(q : ℝ) * Real.pi - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (s : ℝ)| ≤ 1 / (4 * (B : ℝ))

def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ N : ℕ, ∀ B : ℕ, N ≤ B → ∃ q r s : ℤ,
    0 < q ∧
    (q : ℝ) ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ∧
    q % 2 = 1 ∧ r % 2 = 0 ∧ s % 2 = 0 ∧
    |(q : ℝ) * Real.pi - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (s : ℝ)| ≤ 1 / (4 * (B : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ⟨N₃, h₃⟩
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let Approx (r₀ s₀ q₀ : ℤ) (B : ℕ) : Prop :=
    ∃ q r s : ℤ,
      0 < q ∧
      (q : ℝ) ≤ Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ∧
      q % 2 = q₀ ∧ r % 2 = r₀ ∧ s % 2 = s₀ ∧
      |(q : ℝ) * Real.pi - (r : ℝ)| ≤ 1 / (4 * (B : ℝ)) ∧
      |(q : ℝ) * ω - (s : ℝ)| ≤ 1 / (4 * (B : ℝ))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro a b c ha _ _ hg _ _ hN _
  let B : ℕ := max a.natAbs b.natAbs
  have hB : 0 < (B : ℝ) := by
    have ha' : 0 < a.natAbs := Int.natAbs_pos.mpr (ne_of_gt ha)
    exact_mod_cast ha'.trans_le (le_max_left a.natAbs b.natAbs)
  have haB : |(a : ℝ)| ≤ (B : ℝ) := by
    rw [abs_cast_int]
    exact_mod_cast le_max_left a.natAbs b.natAbs
  have hbB : |(b : ℝ)| ≤ (B : ℝ) := by
    rw [abs_cast_int]
    exact_mod_cast le_max_right a.natAbs b.natAbs
  have hN₁ : N₁ ≤ B := (le_max_left N₁ _).trans hN
  have hN₂₃ : max N₂ N₃ ≤ B := (le_max_right N₁ _).trans hN
  have hwitness : ∃ r₀ s₀ q₀ : ℤ, Approx r₀ s₀ q₀ B ∧
      (a % 2 * r₀ + b % 2 * s₀ + c % 2 * q₀) % 2 = 1 := by
    rcases primitive_mod_two hg with haa | hbb | hcc
    · exact ⟨1, 0, 0, h₁ B hN₁, by simp [haa]⟩
    · exact ⟨0, 1, 0, h₂ B ((le_max_left N₂ _).trans hN₂₃), by simp [hbb]⟩
    · exact ⟨0, 0, 1, h₃ B ((le_max_right N₂ _).trans hN₂₃), by simp [hcc]⟩
  obtain ⟨r₀, s₀, q₀, ⟨q, r, s, hq, hqB, hq₀, hr₀, hs₀, hr, hs⟩, hodd⟩ := hwitness
  have hdot : a * r + b * s + c * q ≠ 0 := by
    have hh := dot_mod_two a b c r s q
    rw [hq₀, hr₀, hs₀, hodd] at hh
    intro hzero
    rw [hzero] at hh
    norm_num at hh
  try simp only [← Nat.cast_max]
  change Real.exp (-(89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) ≤
    ‖((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
      (b : ℂ) * (2 * (ω : ℂ))‖
  rw [norm_eq_twice_abs]
  exact lower_bound hB haB hbB hq hqB hr hs hdot

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
