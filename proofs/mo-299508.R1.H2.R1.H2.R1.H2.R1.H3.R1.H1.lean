import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1
-- (non-critical small gaps 1 <= a <= floor(Delta / U) in [D, 2*D] near m^(3/10)):
--   (1) Interval 1 (1 <= a <= 6 * Delta / H^(1/3)): Roth-Nair 2nd divided difference +
--       Filaseta-Trifonov 4-point identity S_{a,b} give spacing >= Delta^(5/3) / (6 * a^(1/3))
--       on D_a, bounding sum <= O(H^(5/9) * Delta^(2/3)) = o(m^(1/5 - 1/100000)).
--   (2) Interval 2 (6 * Delta / H^(1/3) < a < Delta^(4/3) / (5 * H^(1/3))): Roth's
--       approximation R_a(d) = m * a^3 / (d^2 * (d + a)^2) lies strictly in (10/Delta, 1 - 10/Delta),
--       so D_a is empty.
--   (3) Interval 3 (Delta^(4/3) / (5 * H^(1/3)) <= a <= Delta / U): S_{a,b} forbids 1 <= b < a,
--       giving gap >= a on D_a; fiber counting over r_a^*(d) = round(R_a(d)) with 2-step spacing
--       Delta^(5/3) / (6 * a^(1/3)) and fiber span <= 1280 * Delta^4 / a^3 yields
--       |D_a| <= (2 + H * a^3 / Delta^4) * (2 + 15360 * Delta^(7/3) / a^(8/3)),
--       whose sum over a <= Delta / U is O(H / U^4 + H / (Delta^(1/3) * U^(4/3)) +
--       H^(8/9) / (Delta^(2/9) * U) + Delta / U) = o(m^(1/5 - 1/100000)).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

open Filter Real Finset
open scoped Topology
open OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- Divisibility witness: `d^2` divides some integer in `[m, m + ⌊m^(1/5)⌋₊]`. -/
private def Hit (m d : ℕ) : Prop :=
  ∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n

private lemma pow_fifth_eq {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (m : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

private lemma hit_approx {m d : ℕ} {D : ℝ} (hD_pos : 0 < D) (hd_ge : D ≤ (d : ℝ))
    (hhit : Hit m d) :
    ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ∧
      (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ) := by
  rcases hhit with ⟨n, hlo, hhi, q, rfl⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  refine ⟨q, ?_, ?_⟩
  · have hlo_r : (m : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * (q : ℝ) := by exact_mod_cast hlo
    have hdiv : (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (pow_pos hd_pos 2)]
      linarith
    linarith
  · have hhi_r : (d : ℝ) ^ (2 : ℕ) * (q : ℝ) ≤ (m : ℝ) + (⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
      exact_mod_cast hhi
    have hfl : (⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hsub : (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤
        (m : ℝ) ^ ((1 : ℝ) / 5) / (d : ℝ) ^ (2 : ℕ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hd_pos 2)]
      linarith
    have hsq : D ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hD_pos.le hd_ge 2
    exact hsub.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (pow_pos hD_pos 2) hsq)

private lemma second_diff_identity (m d0 a b : ℝ)
    (hd0 : d0 ≠ 0) (hd1 : d0 + a ≠ 0) (hd2 : d0 + a + b ≠ 0) :
    b * (m / d0 ^ 2) - (a + b) * (m / (d0 + a) ^ 2) + a * (m / (d0 + a + b) ^ 2) =
      m * a * b * (a + b) * (a ^ 2 + a * b + 4 * a * d0 + 2 * b * d0 + 3 * d0 ^ 2) /
        (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + a + b) ^ 2) := by
  field_simp [hd0, hd1, hd2]
  ring

private lemma roth_nair_triple_gap {m d0 d1 d2 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D)
    (hΔ4 : 4 * (m : ℝ) ^ ((1 : ℝ) / 5) < D)
    (hD2 : 128 * (m : ℝ) ^ ((1 : ℝ) / 5) * D ^ (2 : ℕ) < 3 * (m : ℝ))
    (hd0_ge : D ≤ (d0 : ℝ)) (hd2_le : (d2 : ℝ) ≤ 2 * D)
    (hh0 : Hit m d0) (hh1 : Hit m d1) (hh2 : Hit m d2)
    (h01 : d0 < d1) (h12 : d1 < d2) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    Δ ^ (4 : ℕ) / (52 * H) ≤
      ((d1 - d0 : ℕ) : ℝ) * ((d2 - d1 : ℕ) : ℝ) * ((d2 - d0 : ℕ) : ℝ) := by
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hd1_ge : D ≤ (d1 : ℝ) := hd0_ge.trans (by exact_mod_cast h01.le)
  have hd2_ge : D ≤ (d2 : ℝ) := hd1_ge.trans (by exact_mod_cast h12.le)
  rcases hit_approx hD_pos hd0_ge hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos hd1_ge hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  rcases hit_approx hD_pos hd2_ge hh2 with ⟨q2, hq2_lo, hq2_hi⟩
  set a : ℕ := d1 - d0
  set b : ℕ := d2 - d1
  have ha_pos : 1 ≤ a := by omega
  have hb_pos : 1 ≤ b := by omega
  have hab_eq : d2 - d0 = a + b := by omega
  have hd1_eq : (d1 : ℝ) = (d0 : ℝ) + (a : ℝ) := by exact_mod_cast (by omega : d1 = d0 + a)
  have hd2_eq : (d2 : ℝ) = (d0 : ℝ) + (a : ℝ) + (b : ℝ) := by
    exact_mod_cast (by omega : d2 = d0 + a + b)
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hd0_rpos : (0 : ℝ) < (d0 : ℝ) := lt_of_lt_of_le hD_pos hd0_ge
  have hd1_rpos : (0 : ℝ) < (d0 : ℝ) + (a : ℝ) := by linarith
  have hd2_rpos : (0 : ℝ) < (d0 : ℝ) + (a : ℝ) + (b : ℝ) := by linarith
  have hd0_le_r : (d0 : ℝ) ≤ 2 * D := (by exact_mod_cast (lt_trans h01 h12).le : (d0 : ℝ) ≤ (d2 : ℝ)).trans hd2_le
  have hd1_le_r : (d0 : ℝ) + (a : ℝ) ≤ 2 * D := by
    rw [← hd1_eq]; exact (by exact_mod_cast h12.le : (d1 : ℝ) ≤ (d2 : ℝ)).trans hd2_le
  have hd2_le_r : (d0 : ℝ) + (a : ℝ) + (b : ℝ) ≤ 2 * D := by rw [← hd2_eq]; exact hd2_le
  have hab_le_D : (a : ℝ) + (b : ℝ) ≤ D := by linarith
  have ha_le_D : (a : ℝ) ≤ D := by linarith
  have hb_le_D : (b : ℝ) ≤ D := by linarith
  set E : ℝ := (b : ℝ) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
    ((a : ℝ) + (b : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
    (a : ℝ) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
  have hE_eq : E = (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
      ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
        2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2) /
      ((d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2) :=
    second_diff_identity (m : ℝ) (d0 : ℝ) (a : ℝ) (b : ℝ) hd0_rpos.ne' hd1_rpos.ne' hd2_rpos.ne'
  have hE_lo : 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * D ^ 4) ≤ E := by
    rw [hE_eq]
    have hnum_ge : 3 * D ^ 2 ≤
        (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
          2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2 := by
      have hsq : D ^ 2 ≤ (d0 : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hd0_ge 2
      have hnn : 0 ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) + 2 * (b : ℝ) * (d0 : ℝ) := by
        positivity
      linarith
    have hden_le : (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 ≤
        64 * D ^ 6 := by
      have h1 : (d0 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      have h2 : ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd1_rpos.le hd1_le_r 2; linarith
      have h3 : ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd2_rpos.le hd2_le_r 2; linarith
      have h12 : (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
        have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
      have := mul_le_mul h12 h3 (sq_nonneg _) (by positivity)
      linarith
    have hden_pos : 0 < (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 :=
      by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hfac : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))
    have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ge hfac)
      (by positivity : 0 ≤ 64 * D ^ 4)
    linarith
  have hE_hi : E ≤ 26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / D ^ 4 := by
    rw [hE_eq]
    have hnum_le : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
        2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2 ≤ 26 * D ^ 2 := by
      have h1 : (a : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ ha_rpos.le ha_le_D 2
      have h2 : (a : ℝ) * (b : ℝ) ≤ D ^ 2 := by
        have := mul_le_mul ha_le_D hb_le_D hb_rpos.le hD_pos.le; linarith
      have h3 : (a : ℝ) * (d0 : ℝ) ≤ 2 * D ^ 2 := by
        have := mul_le_mul ha_le_D hd0_le_r hd0_rpos.le hD_pos.le; linarith
      have h4 : (b : ℝ) * (d0 : ℝ) ≤ 2 * D ^ 2 := by
        have := mul_le_mul hb_le_D hd0_le_r hd0_rpos.le hD_pos.le; linarith
      have h5 : (d0 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      linarith
    have hden_ge : D ^ 6 ≤
        (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 := by
      have h1 : D ^ 2 ≤ (d0 : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hd0_ge 2
      have h2 : D ^ 2 ≤ ((d0 : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
      have h3 : D ^ 2 ≤ ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
      have h12 : D ^ 4 ≤ (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
      have := mul_le_mul h12 h3 (by positivity) (by positivity)
      linarith
    have hden_pos : 0 < (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 :=
      by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hfac : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hnum_le hfac
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hD_pos 4).le
    have h3 := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ 26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))
    have hrew : (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) * (26 * D ^ 2) * D ^ 4 =
        26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) * D ^ 6 := by ring
    linarith
  set Nz : ℤ := (b : ℤ) * (q0 : ℤ) - ((a : ℤ) + (b : ℤ)) * (q1 : ℤ) + (a : ℤ) * (q2 : ℤ)
  have hNz_diff : |(Nz : ℝ) - E| ≤ 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) := by
    have hrew : (Nz : ℝ) - E =
        (b : ℝ) * ((q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2) -
        ((a : ℝ) + (b : ℝ)) * ((q1 : ℝ) - (m : ℝ) / (d1 : ℝ) ^ 2) +
        (a : ℝ) * ((q2 : ℝ) - (m : ℝ) / (d2 : ℝ) ^ 2) := by
      dsimp only [Nz, E]; rw [hd1_eq, hd2_eq]; push_cast; ring
    rw [hrew, abs_le]
    set e0 := (q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2
    set e1 := (q1 : ℝ) - (m : ℝ) / (d1 : ℝ) ^ 2
    set e2 := (q2 : ℝ) - (m : ℝ) / (d2 : ℝ) ^ 2
    set Mε := H / D ^ 2
    have hb0_lo : 0 ≤ (b : ℝ) * e0 := mul_nonneg hb_rpos.le hq0_lo
    have hb0_hi : (b : ℝ) * e0 ≤ (b : ℝ) * Mε := mul_le_mul_of_nonneg_left hq0_hi hb_rpos.le
    have hab1_lo : 0 ≤ ((a : ℝ) + (b : ℝ)) * e1 := mul_nonneg (by positivity) hq1_lo
    have hab1_hi : ((a : ℝ) + (b : ℝ)) * e1 ≤ ((a : ℝ) + (b : ℝ)) * Mε :=
      mul_le_mul_of_nonneg_left hq1_hi (by positivity)
    have ha2_lo : 0 ≤ (a : ℝ) * e2 := mul_nonneg ha_rpos.le hq2_lo
    have ha2_hi : (a : ℝ) * e2 ≤ (a : ℝ) * Mε := mul_le_mul_of_nonneg_left hq2_hi ha_rpos.le
    constructor <;> linarith
  have herr_lt_E : 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) < E := by
    have hab1 : (1 : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha_pos) (by exact_mod_cast hb_pos)
    have h1 : 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) <
        3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * D ^ 4) := by
      have hstep : 128 * H * D ^ 2 < 3 * (m : ℝ) * ((a : ℝ) * (b : ℝ)) := by
        have h3m := mul_le_mul_of_nonneg_left hab1 (by positivity : 0 ≤ 3 * (m : ℝ))
        linarith
      have hmul := mul_lt_mul_of_pos_right hstep (by positivity : 0 < (a : ℝ) + (b : ℝ))
      rw [show 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) =
          128 * H * D ^ 2 * ((a : ℝ) + (b : ℝ)) / (64 * D ^ 4) by
            field_simp [hD_pos.ne']; ring]
      rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 64 * D ^ 4)]
      linarith
    exact lt_of_lt_of_le h1 hE_lo
  have hNz_ge1 : (1 : ℝ) ≤ (Nz : ℝ) := by
    have hNz_pos : 0 < (Nz : ℝ) := by linarith [(abs_le.mp hNz_diff).1]
    have hzi : (0 : ℤ) < Nz := by exact_mod_cast hNz_pos
    exact_mod_cast (show (1 : ℤ) ≤ Nz by omega)
  have herr_le_half : 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) ≤ (1 : ℝ) / 2 := by
    have h1 : 2 * ((a : ℝ) + (b : ℝ)) * (H / D ^ 2) ≤ 2 * D * (H / D ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * D * (H / D ^ 2) = 2 * H / D := by field_simp [hD_pos.ne']
    have h3 : 2 * H / D ≤ (1 : ℝ) / 2 := by rw [div_le_iff₀ hD_pos]; linarith
    linarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ E := by linarith [(abs_le.mp hNz_diff).2]
  have hmain := hE_ge_half.trans hE_hi
  have hD4_eq : D ^ (4 : ℕ) / (52 * (m : ℝ)) = Δ ^ (4 : ℕ) / (52 * H) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]
    field_simp [hH_pos.ne', hΔ_pos.ne']
  rw [← hD4_eq, hab_eq]; push_cast
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 52 * (m : ℝ))]
  rw [le_div_iff₀ (pow_pos hD_pos 4)] at hmain
  linarith

private lemma neg_Sab_identity (m d a b : ℝ)
    (hd0 : d ≠ 0) (hd1 : d + a ≠ 0) (hd2 : d + b ≠ 0) (hd3 : d + a + b ≠ 0) :
    (b - a) * (m / d ^ 2) - (b + a) * (m / (d + a) ^ 2) +
      (b + a) * (m / (d + b) ^ 2) - (b - a) * (m / (d + a + b) ^ 2) =
      m * a * b * (b - a) * (b + a) * (a + b + 2 * d) *
        ((a + d) * (b + d) + d * (a + b + d)) /
      (d ^ 2 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2) := by
  field_simp [hd0, hd1, hd2, hd3]
  ring

private lemma neg_Sab_abs_bounds {m D Δ d0 a b : ℝ}
    (hm_pos : 0 < m) (hD_pos : 0 < D) (_hΔ_pos : 0 < Δ)
    (hmD5 : m / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ))
    (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hd0_ge : D ≤ d0) (hd3_le : d0 + a + b ≤ 2 * D) :
    let E := (b - a) * (m / d0 ^ 2) - (b + a) * (m / (d0 + a) ^ 2) +
      (b + a) * (m / (d0 + b) ^ 2) - (b - a) * (m / (d0 + a + b) ^ 2)
    a * b * |b - a| * (b + a) / (64 * Δ ^ (5 : ℕ)) ≤ |E| ∧
      |E| ≤ 32 * a * b * |b - a| * (b + a) / Δ ^ (5 : ℕ) := by
  intro E
  have hd0_pos : 0 < d0 := lt_of_lt_of_le hD_pos hd0_ge
  have hE_eq : E = m * a * b * (b - a) * (b + a) * (a + b + 2 * d0) *
      ((a + d0) * (b + d0) + d0 * (a + b + d0)) /
      (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2) :=
    neg_Sab_identity m d0 a b hd0_pos.ne' (by linarith) (by linarith) (by linarith)
  have hden_pos : 0 < d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by positivity
  have hfac_pos : 0 < (a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0)) := by positivity
  have hE_abs : |E| = m * a * b * |b - a| * (b + a) *
      ((a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0))) /
      (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2) := by
    rw [hE_eq, abs_div, abs_of_pos hden_pos]
    have hnum_rew : m * a * b * (b - a) * (b + a) * (a + b + 2 * d0) *
        ((a + d0) * (b + d0) + d0 * (a + b + d0)) =
        (b - a) * (m * a * b * (b + a) *
          ((a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0)))) := by ring
    rw [hnum_rew, abs_mul, abs_of_pos (mul_pos (mul_pos (mul_pos (mul_pos hm_pos ha_pos) hb_pos) (by linarith)) hfac_pos)]
    ring
  have hd0_le : d0 ≤ 2 * D := by linarith
  have hda_le : d0 + a ≤ 2 * D := by linarith
  have hdb_le : d0 + b ≤ 2 * D := by linarith
  have hlin_ge : 2 * D ≤ a + b + 2 * d0 := by linarith
  have hlin_le : a + b + 2 * d0 ≤ 4 * D := by linarith
  have hquad_ge : 2 * D ^ 2 ≤ (a + d0) * (b + d0) + d0 * (a + b + d0) := by
    have h1 : D ^ 2 ≤ (a + d0) * (b + d0) := by
      have := mul_le_mul (show D ≤ a + d0 by linarith) (show D ≤ b + d0 by linarith)
        hD_pos.le (by linarith)
      linarith
    have h2 : D ^ 2 ≤ d0 * (a + b + d0) := by
      have := mul_le_mul hd0_ge (show D ≤ a + b + d0 by linarith) hD_pos.le hd0_pos.le
      linarith
    linarith
  have hquad_le : (a + d0) * (b + d0) + d0 * (a + b + d0) ≤ 8 * D ^ 2 := by
    have h1 : (a + d0) * (b + d0) ≤ 4 * D ^ 2 := by
      have := mul_le_mul (show a + d0 ≤ 2 * D by linarith) (show b + d0 ≤ 2 * D by linarith)
        (by linarith) (by positivity)
      linarith
    have h2 : d0 * (a + b + d0) ≤ 4 * D ^ 2 := by
      have := mul_le_mul hd0_le (show a + b + d0 ≤ 2 * D by linarith) (by linarith) (by positivity)
      linarith
    linarith
  have hden_ge : D ^ 8 ≤ d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by
    have h1 : D ^ 2 ≤ d0 ^ 2 := pow_le_pow_left₀ hD_pos.le hd0_ge 2
    have h2 : D ^ 2 ≤ (d0 + a) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
    have h3 : D ^ 2 ≤ (d0 + b) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
    have h4 : D ^ 2 ≤ (d0 + a + b) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
    have h12 : D ^ 4 ≤ d0 ^ 2 * (d0 + a) ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have h34 : D ^ 4 ≤ (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by
      have := mul_le_mul h3 h4 (by positivity) (by positivity); linarith
    have := mul_le_mul h12 h34 (by positivity) (by positivity)
    linarith
  have hden_le : d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 256 * D ^ 8 := by
    have h1 : d0 ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ hd0_pos.le hd0_le 2; linarith
    have h2 : (d0 + a) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hda_le 2; linarith
    have h3 : (d0 + b) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hdb_le 2; linarith
    have h4 : (d0 + a + b) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hd3_le 2; linarith
    have h12 : d0 ^ 2 * (d0 + a) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have h34 : (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
    have := mul_le_mul h12 h34 (by positivity) (by positivity)
    linarith
  have hprod_ge : 4 * D ^ 3 ≤ (a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0)) := by
    have := mul_le_mul hlin_ge hquad_ge (by positivity) (by positivity); linarith
  have hprod_le : (a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0)) ≤ 32 * D ^ 3 := by
    have := mul_le_mul hlin_le hquad_le (by positivity) (by positivity); linarith
  have hcoef_nn : 0 ≤ m * a * b * |b - a| * (b + a) := by positivity
  rw [hE_abs]
  constructor
  · have hstep : 4 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / (256 * D ^ 8) ≤
        m * a * b * |b - a| * (b + a) *
          ((a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0))) /
          (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h1 := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ 4 * (m * a * b * |b - a| * (b + a)) * D ^ 3)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge hcoef_nn) (by positivity : 0 ≤ 256 * D ^ 8)
      linarith
    have hlhs : 4 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / (256 * D ^ 8) =
        a * b * |b - a| * (b + a) / (64 * Δ ^ 5) := by
      have : 4 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / (256 * D ^ 8) =
          (m / D ^ 5) * (a * b * |b - a| * (b + a) / 64) := by field_simp [hD_pos.ne']; ring
      rw [this, hmD5]; ring
    linarith
  · have hstep : m * a * b * |b - a| * (b + a) *
          ((a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0))) /
          (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2) ≤
        32 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / D ^ 8 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hcoef_nn) (by positivity : 0 ≤ D ^ 8)
      have h2 := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 32 * (m * a * b * |b - a| * (b + a)) * D ^ 3)
      linarith
    have hrhs : 32 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / D ^ 8 =
        32 * a * b * |b - a| * (b + a) / Δ ^ 5 := by
      have : 32 * (m * a * b * |b - a| * (b + a)) * D ^ 3 / D ^ 8 =
          (m / D ^ 5) * (32 * a * b * |b - a| * (b + a)) := by field_simp [hD_pos.ne']
      rw [this, hmD5]; ring
    linarith

private lemma neg_Sab_error_bound {m d0 a b : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hd0_ge : D ≤ (d0 : ℝ))
    (hh0 : Hit m d0) (hh1 : Hit m (d0 + a)) (hh2 : Hit m (d0 + b)) (hh3 : Hit m (d0 + a + b)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    let E : ℝ := ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
      ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
      ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (b : ℝ)) ^ 2) -
      ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
    ∃ Nz : ℤ, |(Nz : ℝ) - E| ≤ 2 * max (a : ℝ) (b : ℝ) / (H * Δ ^ (2 : ℕ)) := by
  intro H Δ E
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hd1_ge : D ≤ ((d0 + a : ℕ) : ℝ) := hd0_ge.trans (by exact_mod_cast Nat.le_add_right d0 a)
  have hd2_ge : D ≤ ((d0 + b : ℕ) : ℝ) := hd0_ge.trans (by exact_mod_cast Nat.le_add_right d0 b)
  have hd3_ge : D ≤ ((d0 + a + b : ℕ) : ℝ) := hd1_ge.trans (by exact_mod_cast Nat.le_add_right (d0 + a) b)
  rcases hit_approx hD_pos hd0_ge hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos hd1_ge hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  rcases hit_approx hD_pos hd2_ge hh2 with ⟨q2, hq2_lo, hq2_hi⟩
  rcases hit_approx hD_pos hd3_ge hh3 with ⟨q3, hq3_lo, hq3_hi⟩
  refine ⟨((b : ℤ) - (a : ℤ)) * (q0 : ℤ) - ((b : ℤ) + (a : ℤ)) * (q1 : ℤ) +
    ((b : ℤ) + (a : ℤ)) * (q2 : ℤ) - ((b : ℤ) - (a : ℤ)) * (q3 : ℤ), ?_⟩
  set e0 := (q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2
  set e1 := (q1 : ℝ) - (m : ℝ) / ((d0 + a : ℕ) : ℝ) ^ 2
  set e2 := (q2 : ℝ) - (m : ℝ) / ((d0 + b : ℕ) : ℝ) ^ 2
  set e3 := (q3 : ℝ) - (m : ℝ) / ((d0 + a + b : ℕ) : ℝ) ^ 2
  set Mε := 1 / (H * Δ ^ (2 : ℕ))
  have hMε_eq : H / D ^ (2 : ℕ) = Mε := by
    dsimp only [Mε, Δ]; field_simp [hH_pos.ne', hD_pos.ne']
  rw [hMε_eq] at hq0_hi hq1_hi hq2_hi hq3_hi
  have hrew : ((((b : ℤ) - (a : ℤ)) * (q0 : ℤ) - ((b : ℤ) + (a : ℤ)) * (q1 : ℤ) +
      ((b : ℤ) + (a : ℤ)) * (q2 : ℤ) - ((b : ℤ) - (a : ℤ)) * (q3 : ℤ) : ℤ) : ℝ) - E =
      ((b : ℝ) - (a : ℝ)) * (e0 - e3) + ((b : ℝ) + (a : ℝ)) * (e2 - e1) := by
    dsimp only [E, e0, e1, e2, e3]; push_cast; ring
  rw [hrew]
  have hd03 : |e0 - e3| ≤ Mε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd21 : |e2 - e1| ≤ Mε := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |((b : ℝ) - (a : ℝ)) * (e0 - e3) + ((b : ℝ) + (a : ℝ)) * (e2 - e1)| ≤
      (|(b : ℝ) - (a : ℝ)| + ((b : ℝ) + (a : ℝ))) * Mε := by
    calc |((b : ℝ) - (a : ℝ)) * (e0 - e3) + ((b : ℝ) + (a : ℝ)) * (e2 - e1)|
        ≤ |((b : ℝ) - (a : ℝ)) * (e0 - e3)| + |((b : ℝ) + (a : ℝ)) * (e2 - e1)| := abs_add_le _ _
      _ = |(b : ℝ) - (a : ℝ)| * |e0 - e3| + |(b : ℝ) + (a : ℝ)| * |e2 - e1| := by rw [abs_mul, abs_mul]
      _ = |(b : ℝ) - (a : ℝ)| * |e0 - e3| + ((b : ℝ) + (a : ℝ)) * |e2 - e1| := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) + (a : ℝ))]
      _ ≤ |(b : ℝ) - (a : ℝ)| * Mε + ((b : ℝ) + (a : ℝ)) * Mε := by
          gcongr
      _ = (|(b : ℝ) - (a : ℝ)| + ((b : ℝ) + (a : ℝ))) * Mε := by ring
  have hmax_eq : |(b : ℝ) - (a : ℝ)| + ((b : ℝ) + (a : ℝ)) = 2 * max (a : ℝ) (b : ℝ) := by
    rcases le_total (a : ℝ) (b : ℝ) with hle | hle
    · rw [abs_of_nonneg (by linarith), max_eq_right hle]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left hle]; ring
  rw [hmax_eq] at htri
  have hmul_eq : 2 * max (a : ℝ) (b : ℝ) * Mε = 2 * max (a : ℝ) (b : ℝ) / (H * Δ ^ (2 : ℕ)) := by
    dsimp only [Mε]; ring
  linarith

private lemma Da_spacing_of_ge_2a {m a d0 d1 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ4 : 4 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_pos : 1 ≤ a) (hgap : d0 + 2 * a ≤ d1)
    (hd0_ge : D ≤ (d0 : ℝ)) (hd1a_le : ((d1 + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d0) (hh1 : Hit m (d0 + a)) (hh2 : Hit m d1) (hh3 : Hit m (d1 + a))
    (hdom : 256 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) <
      (m : ℝ) ^ ((1 : ℝ) / 5) * (a : ℝ) * ((d1 - d0 : ℕ) : ℝ) ^ (2 : ℕ)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3)) ≤ ((d1 - d0 : ℕ) : ℝ) := by
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  set b : ℕ := d1 - d0
  have hb_ge_2a : 2 * a ≤ b := by omega
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hb_r_ge_2a : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge_2a
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hd1_eq : d0 + b = d1 := by omega
  have hd1a_eq : d0 + a + b = d1 + a := by omega
  have hd3_le : (d0 : ℝ) + (a : ℝ) + (b : ℝ) ≤ 2 * D := by
    have : ((d0 + a + b : ℕ) : ℝ) ≤ 2 * D := hd1a_eq.symm ▸ hd1a_le
    push_cast at this; linarith
  have hmD5 : (m : ℝ) / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  obtain ⟨hE_lo, hE_hi⟩ := neg_Sab_abs_bounds hm_pos hD_pos hΔ_pos hmD5 ha_rpos hb_rpos hd0_ge hd3_le
  obtain ⟨Nz, hNz⟩ := neg_Sab_error_bound hm hD_pos hd0_ge hh0 hh1
    (hd1_eq.symm ▸ hh2) (hd1a_eq.symm ▸ hh3)
  set E : ℝ := ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
    ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
    ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (b : ℝ)) ^ 2) -
    ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
  have habs_ba : |(b : ℝ) - (a : ℝ)| = (b : ℝ) - (a : ℝ) := abs_of_nonneg (by linarith)
  have hmax_ab : max (a : ℝ) (b : ℝ) = (b : ℝ) := max_eq_right (by linarith)
  rw [hmax_ab] at hNz
  have hE_lo' : (a : ℝ) * (b : ℝ) ^ 3 / (128 * Δ ^ 5) ≤ |E| := by
    have h1 : (b : ℝ) ^ 2 / 2 ≤ ((b : ℝ) - (a : ℝ)) * ((b : ℝ) + (a : ℝ)) := by
      have := mul_le_mul (show (b : ℝ) / 2 ≤ (b : ℝ) - (a : ℝ) by linarith)
        (show (b : ℝ) ≤ (b : ℝ) + (a : ℝ) by linarith) hb_rpos.le (by linarith)
      linarith
    have h2 : (a : ℝ) * (b : ℝ) ^ 3 / 2 ≤ (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) := by
      rw [habs_ba]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (a : ℝ) * (b : ℝ))
      linarith
    have h3 : (a : ℝ) * (b : ℝ) ^ 3 / (128 * Δ ^ 5) ≤
        (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) / (64 * Δ ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 128 * Δ ^ 5)
      linarith
    exact h3.trans hE_lo
  have hE_hi' : |E| ≤ 64 * (a : ℝ) * (b : ℝ) ^ 3 / Δ ^ 5 := by
    have h1 : |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 2 * (b : ℝ) ^ 2 := by
      rw [habs_ba]
      have := mul_le_mul (show (b : ℝ) - (a : ℝ) ≤ (b : ℝ) by linarith)
        (show (b : ℝ) + (a : ℝ) ≤ 2 * (b : ℝ) by linarith) (by linarith) hb_rpos.le
      linarith
    have h2 : 32 * (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤
        64 * (a : ℝ) * (b : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * (a : ℝ) * (b : ℝ))
      linarith
    exact hE_hi.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have herr_lt : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) < |E| := by
    have h1 : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) < (a : ℝ) * (b : ℝ) ^ 3 / (128 * Δ ^ 5) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hdom (by positivity : 0 < (b : ℝ) * Δ ^ 2)
      linarith
    exact lt_of_lt_of_le h1 hE_lo'
  have hNz_ne : Nz ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_sub, abs_neg] at hNz
    linarith
  have hNz_ge1 : (1 : ℝ) ≤ |(Nz : ℝ)| := by
    have : (1 : ℤ) ≤ |Nz| := Int.one_le_abs hNz_ne
    exact_mod_cast this
  have herr_le_half : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) ≤ (1 : ℝ) / 2 := by
    have hb_le_D : (b : ℝ) ≤ H * Δ := by
      have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (b : ℝ) ≤ 2 * (H * Δ) := by linarith
    have h2 : 2 * (H * Δ) ≤ (1 : ℝ) / 2 * (H * Δ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hΔ4 (by positivity : 0 ≤ H * Δ)
      nlinarith
    linarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ |E| := by
    have htri := abs_sub_abs_le_abs_sub (Nz : ℝ) E
    linarith
  have hcube : Δ ^ (5 : ℕ) / (128 * (a : ℝ)) ≤ (b : ℝ) ^ (3 : ℕ) := by
    have hcomb := hE_ge_half.trans hE_hi'
    rw [le_div_iff₀ (pow_pos hΔ_pos 5)] at hcomb
    rw [div_le_iff₀ (by positivity)]
    linarith
  set step : ℝ := Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3))
  have hstep_cube : step ^ (3 : ℕ) ≤ (b : ℝ) ^ (3 : ℕ) := by
    have h1 : step ^ (3 : ℕ) = Δ ^ (5 : ℕ) / (216 * (a : ℝ)) := by
      dsimp only [step]
      rw [div_pow, mul_pow]
      have hΔ5 : (Δ ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
      have ha1 : ((a : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (a : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_rpos.le]; norm_num
      rw [hΔ5, ha1]; ring
    rw [h1]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans hcube
  by_contra hlt
  have hlt' : (b : ℝ) < step := not_le.mp hlt
  have := pow_lt_pow_left₀ hlt' hb_rpos.le (by norm_num : 3 ≠ 0)
  linarith

private lemma Da_no_small_gap {m a d0 d1 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ4 : 4 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hd0_ge : D ≤ (d0 : ℝ)) (hd1a_le : ((d1 + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d0) (hh1 : Hit m (d0 + a)) (hh2 : Hit m d1) (hh3 : Hit m (d1 + a))
    (h01 : d0 < d1) (hlt : d1 < d0 + a)
    (ha_lo : 256 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) < (a : ℝ) ^ (2 : ℕ))
    (ha_hi : 128 * (a : ℝ) ^ (4 : ℕ) < (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ)) :
    False := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  set b : ℕ := d1 - d0
  have hb_pos : 1 ≤ b := by omega
  have hb_lt_a : b < a := by omega
  have ha_ge2 : 2 ≤ a := by omega
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hd1_eq : d0 + b = d1 := by omega
  have hd1a_eq : d0 + a + b = d1 + a := by omega
  have hd3_le : (d0 : ℝ) + (a : ℝ) + (b : ℝ) ≤ 2 * D := by
    have : ((d0 + a + b : ℕ) : ℝ) ≤ 2 * D := hd1a_eq.symm ▸ hd1a_le
    push_cast at this; linarith
  have hmD5 : (m : ℝ) / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  obtain ⟨hE_lo, hE_hi⟩ := neg_Sab_abs_bounds hm_pos hD_pos hΔ_pos hmD5 ha_rpos hb_rpos hd0_ge hd3_le
  obtain ⟨Nz, hNz⟩ := neg_Sab_error_bound hm hD_pos hd0_ge hh0 hh1
    (hd1_eq.symm ▸ hh2) (hd1a_eq.symm ▸ hh3)
  set E : ℝ := ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
    ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
    ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (b : ℝ)) ^ 2) -
    ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
  have hba_lt : (b : ℝ) < (a : ℝ) := by exact_mod_cast hb_lt_a
  have habs_ba : |(b : ℝ) - (a : ℝ)| = (a : ℝ) - (b : ℝ) := by
    rw [abs_of_nonpos (by linarith)]; ring
  have hmax_ab : max (a : ℝ) (b : ℝ) = (a : ℝ) := max_eq_left hba_lt.le
  rw [hmax_ab] at hNz
  have hb_ab_ge : (a : ℝ) / 2 ≤ (b : ℝ) * ((a : ℝ) - (b : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    have h2 : (b : ℝ) ≤ (a : ℝ) - 1 := by
      have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have h3 : 0 ≤ ((b : ℝ) - 1) * ((a : ℝ) - 1 - (b : ℝ)) := mul_nonneg (by linarith) (by linarith)
    have h4 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
    nlinarith
  have hE_lo' : (a : ℝ) ^ 3 / (128 * Δ ^ 5) ≤ |E| := by
    have h1 : (a : ℝ) ^ 3 / 2 ≤ (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) := by
      rw [habs_ba]
      have hba_prod : (a : ℝ) ^ 2 / 2 ≤ (b : ℝ) * ((a : ℝ) - (b : ℝ)) * ((b : ℝ) + (a : ℝ)) := by
        have := mul_le_mul hb_ab_ge (show (a : ℝ) ≤ (b : ℝ) + (a : ℝ) by linarith) ha_rpos.le (by positivity)
        linarith
      have := mul_le_mul_of_nonneg_left hba_prod ha_rpos.le
      linarith
    have h2 : (a : ℝ) ^ 3 / (128 * Δ ^ 5) ≤
        (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) / (64 * Δ ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 128 * Δ ^ 5)
      linarith
    exact h2.trans hE_lo
  have hE_hi' : |E| ≤ 64 * (a : ℝ) ^ 4 / Δ ^ 5 := by
    have h1 : (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 2 * (a : ℝ) ^ 4 := by
      rw [habs_ba]
      have hb_le : (b : ℝ) ≤ (a : ℝ) := hba_lt.le
      have hab_le : (a : ℝ) - (b : ℝ) ≤ (a : ℝ) := by linarith
      have hbp_le : (b : ℝ) + (a : ℝ) ≤ 2 * (a : ℝ) := by linarith
      have h12 : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
      have h34 : ((a : ℝ) - (b : ℝ)) * ((b : ℝ) + (a : ℝ)) ≤ 2 * (a : ℝ) ^ 2 := by
        have := mul_le_mul hab_le hbp_le (by linarith) ha_rpos.le; linarith
      have := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith
    have h2 : 32 * (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤
        64 * (a : ℝ) ^ 4 := by linarith
    exact hE_hi.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have herr_lt : 2 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) < |E| := by
    have h1 : 2 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) < (a : ℝ) ^ 3 / (128 * Δ ^ 5) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : 256 * Δ ^ (3 : ℕ) < H * (a : ℝ) ^ (2 : ℕ) := by
        have := (div_lt_iff₀ hH_pos).mp ha_lo; linarith
      have hmul := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (a : ℝ) * Δ ^ 2)
      linarith
    exact lt_of_lt_of_le h1 hE_lo'
  have hNz_ne : Nz ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_sub, abs_neg] at hNz
    linarith
  have hNz_ge1 : (1 : ℝ) ≤ |(Nz : ℝ)| := by
    have : (1 : ℤ) ≤ |Nz| := Int.one_le_abs hNz_ne
    exact_mod_cast this
  have herr_le_half : 2 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) ≤ (1 : ℝ) / 2 := by
    have ha_le_D : (a : ℝ) ≤ H * Δ := by
      have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (a : ℝ) ≤ 2 * (H * Δ) := by linarith
    have h2 : 2 * (H * Δ) ≤ (1 : ℝ) / 2 * (H * Δ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hΔ4 (by positivity : 0 ≤ H * Δ)
      nlinarith
    linarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ |E| := by
    have htri := abs_sub_abs_le_abs_sub (Nz : ℝ) E
    linarith
  have hcomb := hE_ge_half.trans hE_hi'
  rw [le_div_iff₀ (pow_pos hΔ_pos 5)] at hcomb
  linarith

private lemma Ra_eq_lincomb (m a : ℕ) (d : ℝ) (hd : d ≠ 0) (hda : d + (a : ℝ) ≠ 0) :
    (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (d ^ (2 : ℕ) * (d + (a : ℝ)) ^ (2 : ℕ)) =
      -(2 * d - (a : ℝ)) * ((m : ℝ) / d ^ 2) +
        (2 * d + 3 * (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ)) ^ 2) := by
  field_simp [hd, hda]
  ring

private lemma raStar_approx {m a d : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hd_ge : D ≤ (d : ℝ)) (hda_le : ((d + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d) (hh1 : Hit m (d + a)) :
    |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ)| ≤
      10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hda_ge : D ≤ ((d + a : ℕ) : ℝ) := hd_ge.trans (by exact_mod_cast Nat.le_add_right d a)
  rcases hit_approx hD_pos hd_ge hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos hda_ge hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  have hd_rpos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  have hda_le' : (d : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hda_le; exact hda_le
  have hd_le_r : (d : ℝ) ≤ 2 * D := by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
  have ha_le_D : (a : ℝ) ≤ D := by linarith
  set val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  set Nz : ℤ := -(2 * (d : ℤ) - (a : ℤ)) * (q0 : ℤ) + (2 * (d : ℤ) + 3 * (a : ℤ)) * (q1 : ℤ)
  have hdist : |val - (Nz : ℝ)| ≤ 10 / Δ := by
    have hval_eq := Ra_eq_lincomb m a (d : ℝ) hd_rpos.ne' (by positivity)
    have hrew : val - (Nz : ℝ) =
        (2 * (d : ℝ) - (a : ℝ)) * ((q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ 2) -
        (2 * (d : ℝ) + 3 * (a : ℝ)) * ((q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2) := by
      dsimp only [val, Nz]; rw [hval_eq]; push_cast; ring
    rw [hrew]
    set e0 := (q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ 2
    set e1 := (q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2
    set Mε := H / D ^ 2
    have hMε_nn : 0 ≤ Mε := by positivity
    have h2da_nn : 0 ≤ 2 * (d : ℝ) - (a : ℝ) := by linarith
    have h2da_le : 2 * (d : ℝ) - (a : ℝ) ≤ 4 * D := by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
    have h2d3a_nn : 0 ≤ 2 * (d : ℝ) + 3 * (a : ℝ) := by positivity
    have h2d3a_le : 2 * (d : ℝ) + 3 * (a : ℝ) ≤ 5 * D := by linarith
    have h10 : 10 / Δ = 10 * D * Mε := by
      dsimp only [Δ, Mε]; field_simp [hH_pos.ne', hD_pos.ne']
    rw [h10, abs_le]
    constructor <;> nlinarith
  have h10_lt : 10 / Δ < (1 : ℝ) / 4 := by
    rw [div_lt_iff₀ hΔ_pos]; linarith
  have hval_nn : 0 ≤ val := by dsimp only [val]; positivity
  have hNz_nn : 0 ≤ Nz := by
    have : -(1 : ℝ) / 4 < (Nz : ℝ) := by linarith [(abs_le.mp hdist).2]
    have hgt : (-1 : ℤ) < Nz := by exact_mod_cast (by linarith : (-1 : ℝ) < (Nz : ℝ))
    omega
  have hfl_eq : (⌊val + (1 : ℝ) / 2⌋₊ : ℝ) = (Nz : ℝ) := by
    have hnat : ⌊val + (1 : ℝ) / 2⌋₊ = Nz.toNat := by
      refine (Nat.floor_eq_iff (by linarith)).mpr ?_
      have hcast : (Nz.toNat : ℝ) = (Nz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hNz_nn
      rw [hcast]
      constructor <;> linarith [(abs_le.mp hdist).1, (abs_le.mp hdist).2]
    rw [hnat]
    exact_mod_cast Int.toNat_of_nonneg hNz_nn
  change |val - (⌊val + (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 / Δ
  rw [hfl_eq]
  exact hdist

private lemma Ra_sub_identity (m a d1 d2 : ℝ)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd1a : d1 + a ≠ 0) (hd2a : d2 + a ≠ 0) :
    m * a ^ 3 / (d1 ^ 2 * (d1 + a) ^ 2) - m * a ^ 3 / (d2 ^ 2 * (d2 + a) ^ 2) =
      m * a ^ 3 * (d2 - d1) * (a + d1 + d2) * (a * d1 + a * d2 + d1 ^ 2 + d2 ^ 2) /
        (d1 ^ 2 * d2 ^ 2 * (d1 + a) ^ 2 * (d2 + a) ^ 2) := by
  field_simp [hd1, hd2, hd1a, hd2a]
  ring

private lemma Ra_diff_lower {m a d1 d2 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D)
    (hd1_ge : D ≤ (d1 : ℝ)) (hd1a_le : ((d1 + a : ℕ) : ℝ) ≤ 2 * D)
    (hd2_ge : D ≤ (d2 : ℝ)) (hd2a_le : ((d2 + a : ℕ) : ℝ) ≤ 2 * D)
    (h12 : d1 < d2) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    (a : ℝ) ^ (3 : ℕ) * ((d2 - d1 : ℕ) : ℝ) / (64 * Δ ^ (5 : ℕ)) ≤
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) := by
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := lt_of_lt_of_le hD_pos hd1_ge
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := lt_of_lt_of_le hD_pos hd2_ge
  have hd1a_le' : (d1 : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hd1a_le; exact hd1a_le
  have hd2a_le' : (d2 : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hd2a_le; exact hd2a_le
  have hd1_le : (d1 : ℝ) ≤ 2 * D := by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
  have hd2_le : (d2 : ℝ) ≤ 2 * D := by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
  rw [Ra_sub_identity (m : ℝ) (a : ℝ) (d1 : ℝ) (d2 : ℝ)
    hd1_pos.ne' hd2_pos.ne' (by positivity) (by positivity)]
  have hsub_cast : ((d2 - d1 : ℕ) : ℝ) = (d2 : ℝ) - (d1 : ℝ) := Nat.cast_sub h12.le
  rw [hsub_cast]
  have hsub_pos : 0 < (d2 : ℝ) - (d1 : ℝ) := by
    have : (d1 : ℝ) < (d2 : ℝ) := by exact_mod_cast h12
    linarith
  have hnum_ge : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * D ^ 3 ≤
      (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) := by
    have h1 : 2 * D ≤ (a : ℝ) + (d1 : ℝ) + (d2 : ℝ) := by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
    have h2 : 2 * D ^ 2 ≤ (a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2 := by
      have hs1 : D ^ 2 ≤ (d1 : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hd1_ge 2
      have hs2 : D ^ 2 ≤ (d2 : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hd2_ge 2
      have hnn : 0 ≤ (a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) := by positivity
      linarith
    have h12' : 4 * D ^ 3 ≤ ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have := mul_le_mul_of_nonneg_left h12' (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)))
    linarith
  have hden_le : (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤
      256 * D ^ 8 := by
    have h1 : (d1 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ hd1_pos.le hd1_le 2; linarith
    have h2 : (d2 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ hd2_pos.le hd2_le 2; linarith
    have h3 : ((d1 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd1a_le' 2; linarith
    have h4 : ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd2a_le' 2; linarith
    have h12' : (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have h34 : ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
    have := mul_le_mul h12' h34 (by positivity) (by positivity)
    linarith
  have hden_pos : 0 < (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 :=
    by positivity
  have hmD5 : (m : ℝ) / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  have hstep : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * D ^ 3 / (256 * D ^ 8) ≤
      (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) /
      ((d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * D ^ 3)
    have h2 := mul_le_mul_of_nonneg_right hnum_ge (by positivity : 0 ≤ 256 * D ^ 8)
    linarith
  have hlhs : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * D ^ 3 / (256 * D ^ 8) =
      (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) / (64 * Δ ^ 5) := by
    have : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * D ^ 3 / (256 * D ^ 8) =
        ((m : ℝ) / D ^ 5) * ((a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) / 64) := by
      field_simp [hD_pos.ne']; ring
    rw [this, hmD5]; ring
  linarith

/-- Generic cardinality bound for a finite set of naturals with minimum gap `step > 0`
    and span `≤ L`. -/
private lemma card_le_of_step {S : Finset ℕ} {step L : ℝ}
    (hstep : 0 < step) (hL : 0 ≤ L)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → step ≤ ((y - x : ℕ) : ℝ))
    (hspan : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ((y - x : ℕ) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ 1 + L / step := by
  by_cases hS1 : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS1
    have h2 : 0 ≤ L / step := div_nonneg hL hstep.le
    linarith
  · have hS1' : 1 < S.card := not_le.mp hS1
    set l : List ℕ := S.sort (· ≤ ·)
    have hl_len : l.length = S.card := Finset.length_sort (· ≤ ·)
    have hl_strict : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
    have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ S :=
      fun i hi => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hl_mono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
      fun i j hi hj hij => List.pairwise_iff_getElem.mp hl_strict i j hi hj hij
    have htele : ∀ t (ht : t < l.length),
        (t : ℝ) * step ≤ ((l[t]'ht - l[0]'(by omega) : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have ht0 : t < l.length := by omega
        have hih := ih ht0
        have hlt : l[t]'ht0 < l[t + 1]'ht := hl_mono _ _ _ _ (by omega)
        have hle0 : l[0]'(by omega) ≤ l[t]'ht0 := by
          by_cases ht_eq : t = 0
          · subst ht_eq; exact le_rfl
          · exact (hl_mono 0 t _ _ (by omega)).le
        have hg := hgap _ (hl_mem t ht0) _ (hl_mem (t + 1) ht) hlt
        have hadd : ((l[t + 1]'ht - l[0]'(by omega) : ℕ) : ℝ) =
            ((l[t]'ht0 - l[0]'(by omega) : ℕ) : ℝ) + ((l[t + 1]'ht - l[t]'ht0 : ℕ) : ℝ) := by
          exact_mod_cast (show l[t + 1]'ht - l[0]'(by omega) =
            (l[t]'ht0 - l[0]'(by omega)) + (l[t + 1]'ht - l[t]'ht0) by omega)
        rw [hadd, Nat.cast_succ]
        linarith
    have hlast := htele (S.card - 1) (by omega)
    have hsp := hspan _ (hl_mem 0 (by omega)) _ (hl_mem (S.card - 1) (by omega))
      (hl_mono 0 (S.card - 1) _ _ (by omega)).le
    have hmul : ((S.card - 1 : ℕ) : ℝ) * step ≤ L := hlast.trans hsp
    have hdiv : ((S.card - 1 : ℕ) : ℝ) ≤ L / step := (le_div_iff₀ hstep).mpr hmul
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    linarith

/-- Interval 1 (`1 ≤ a ≤ 6 * Δ / H ^ (1 / 3)`): bound on `|D_a|`. -/
private lemma interval1_Da_card_bound {m a : ℕ} {D : ℝ} {Da : Finset ℕ}
    (hm : 1 ≤ m) (hD_pos : 0 < D)
    (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hD2 : 128 * (m : ℝ) ^ ((1 : ℝ) / 5) * D ^ (2 : ℕ) < 3 * (m : ℝ))
    (ha_pos : 1 ≤ a)
    (ha_hi : (a : ℝ) ≤ 6 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3))
    (hDa_mem : ∀ d ∈ Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    (Da.card : ℝ) ≤ 1 + 6 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) := by
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hΔ4 : 4 * H < D := by
    have : 4 < Δ := by linarith
    dsimp only [Δ] at this
    rwa [lt_div_iff₀ hH_pos] at this
  have ha3_hi : (a : ℝ) ^ (3 : ℕ) ≤ 216 * Δ ^ (3 : ℕ) / H := by
    have h1 := pow_le_pow_left₀ ha_rpos.le ha_hi 3
    have hrhs : (6 * Δ / H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 216 * Δ ^ (3 : ℕ) / H := by
      rw [div_pow, mul_pow]
      have hH3 : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
      rw [hH3]; ring
    linarith
  set step : ℝ := Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3))
  have hstep_pos : 0 < step := by positivity
  have hgap : ∀ d0 ∈ Da, ∀ d1 ∈ Da, d0 < d1 → step ≤ ((d1 - d0 : ℕ) : ℝ) := by
    intro d0 hd0 d1 hd1 h01
    have hp0 := hDa_mem d0 hd0
    have hp1 := hDa_mem d1 hd1
    have hd0_le_2D : (d0 : ℝ) ≤ 2 * D := by
      have := hp0.2.1; push_cast at this; linarith
    have hd1_le_2D : (d1 : ℝ) ≤ 2 * D := by
      have := hp1.2.1; push_cast at this; linarith
    -- Show d0 + 2 * a ≤ d1 via Roth-Nair triple gap
    have hge2a : d0 + 2 * a ≤ d1 := by
      by_contra hlt2a
      have hlt2a' : d1 < d0 + 2 * a := not_le.mp hlt2a
      have hcontra : Δ ^ (4 : ℕ) / (52 * H) ≤ 2 * (a : ℝ) ^ (3 : ℕ) := by
        by_cases hlt_a : d1 < d0 + a
        · have hrn := roth_nair_triple_gap hm hD_pos hΔ4 hD2 hp0.1 hp0.2.1
            hp0.2.2.1 hp1.2.2.1 hp0.2.2.2 h01 hlt_a
          have h1 : ((d1 - d0 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : d1 - d0 ≤ a)
          have h2 : ((d0 + a - d1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : d0 + a - d1 ≤ a)
          have h3 : ((d0 + a - d0 : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : d0 + a - d0 = a)
          rw [h3] at hrn
          have hprod : ((d1 - d0 : ℕ) : ℝ) * ((d0 + a - d1 : ℕ) : ℝ) * (a : ℝ) ≤ (a : ℝ) ^ 3 := by
            have := mul_le_mul h1 h2 (Nat.cast_nonneg _) ha_rpos.le
            have := mul_le_mul_of_nonneg_right this ha_rpos.le
            linarith
          linarith [show (0 : ℝ) ≤ (a : ℝ) ^ 3 by positivity]
        · by_cases heq_a : d1 = d0 + a
          · have hrn := roth_nair_triple_gap hm hD_pos hΔ4 hD2 hp0.1 hp1.2.1
              hp0.2.2.1 hp0.2.2.2 hp1.2.2.2 (by omega : d0 < d0 + a) (by omega : d0 + a < d1 + a)
            have h1 : ((d0 + a - d0 : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : d0 + a - d0 = a)
            have h2 : ((d1 + a - (d0 + a) : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : d1 + a - (d0 + a) = a)
            have h3 : ((d1 + a - d0 : ℕ) : ℝ) = 2 * (a : ℝ) := by
              have : d1 + a - d0 = 2 * a := by omega
              rw [this]; push_cast; ring
            rw [h1, h2, h3] at hrn
            linarith
          · have hgt_a : d0 + a < d1 := by omega
            have hrn := roth_nair_triple_gap hm hD_pos hΔ4 hD2 hp0.1 hd1_le_2D
              hp0.2.2.1 hp0.2.2.2 hp1.2.2.1 (by omega : d0 < d0 + a) hgt_a
            have h1 : ((d0 + a - d0 : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : d0 + a - d0 = a)
            have h2 : ((d1 - (d0 + a) : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : d1 - (d0 + a) ≤ a)
            have h3 : ((d1 - d0 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
              have : d1 - d0 ≤ 2 * a := by omega
              exact_mod_cast this
            rw [h1] at hrn
            have hprod : (a : ℝ) * ((d1 - (d0 + a) : ℕ) : ℝ) * ((d1 - d0 : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 3 := by
              have := mul_le_mul h2 h3 (Nat.cast_nonneg _) ha_rpos.le
              have := mul_le_mul_of_nonneg_left this ha_rpos.le
              linarith
            linarith
      have hbad : 2 * (a : ℝ) ^ (3 : ℕ) < Δ ^ (4 : ℕ) / (52 * H) := by
        have h1 : 2 * (a : ℝ) ^ (3 : ℕ) ≤ 432 * Δ ^ (3 : ℕ) / H := by
          have : 2 * (216 * Δ ^ (3 : ℕ) / H) = 432 * Δ ^ (3 : ℕ) / H := by ring
          linarith
        have h2 : 432 * Δ ^ (3 : ℕ) / H < Δ ^ (4 : ℕ) / (52 * H) := by
          rw [div_lt_div_iff₀ hH_pos (by positivity)]
          have hΔ25 : 25000 ≤ Δ := hΔ_big
          have hΔ3H : 0 < Δ ^ 3 * H := by positivity
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
    -- From d0 < d0 + a < d1, Roth-Nair gives a * b^2 ≥ Δ^4 / (52 * H) > 256 * Δ^3 / H
    have hrn := roth_nair_triple_gap hm hD_pos hΔ4 hD2 hp0.1 hd1_le_2D
      hp0.2.2.1 hp0.2.2.2 hp1.2.2.1 (by omega : d0 < d0 + a) (by omega : d0 + a < d1)
    have h1 : ((d0 + a - d0 : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast (by omega : d0 + a - d0 = a)
    have h2 : ((d1 - (d0 + a) : ℕ) : ℝ) ≤ ((d1 - d0 : ℕ) : ℝ) := by exact_mod_cast (by omega : d1 - (d0 + a) ≤ d1 - d0)
    rw [h1] at hrn
    have hab2 : Δ ^ (4 : ℕ) / (52 * H) ≤ (a : ℝ) * ((d1 - d0 : ℕ) : ℝ) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ha_rpos.le)
        (Nat.cast_nonneg (d1 - d0))
      linarith
    have hdom : 256 * Δ ^ (3 : ℕ) < H * (a : ℝ) * ((d1 - d0 : ℕ) : ℝ) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left hab2 hH_pos.le
      have hrew : H * (Δ ^ (4 : ℕ) / (52 * H)) = Δ ^ (4 : ℕ) / 52 := by field_simp [hH_pos.ne']
      have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ_pos 3
      nlinarith
    exact Da_spacing_of_ge_2a hm hD_pos (by linarith) ha_pos hge2a hp0.1 hp1.2.1
      hp0.2.2.1 hp0.2.2.2 hp1.2.2.1 hp1.2.2.2 hdom
  have hspan : ∀ d0 ∈ Da, ∀ d1 ∈ Da, d0 ≤ d1 → ((d1 - d0 : ℕ) : ℝ) ≤ D := by
    intro d0 hd0 d1 hd1 hle
    have hp0 := hDa_mem d0 hd0
    have hp1 := hDa_mem d1 hd1
    have hd1_le : (d1 : ℝ) ≤ 2 * D := by have := hp1.2.1; push_cast at this; linarith
    rw [Nat.cast_sub hle]; linarith
  have hcard := card_le_of_step hstep_pos hD_pos.le hgap hspan
  have hdiv_eq : D / step = 6 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) := by
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    dsimp only [step]
    rw [hD_eq]
    have hΔ_pow : Δ ^ ((5 : ℝ) / 3) = Δ * Δ ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [show ((5 : ℝ) / 3) = 1 + (2 : ℝ) / 3 by norm_num]
      rw [Real.rpow_add hΔ_pos, Real.rpow_one]
    rw [hΔ_pow]
    field_simp [hΔ_pos.ne', (Real.rpow_pos_of_pos hΔ_pos ((2 : ℝ) / 3)).ne']
  linarith

/-- Interval 2 (`6 * Δ / H^(1/3) < a < Δ^(4/3) / (5 * H^(1/3))`): `D_a` is empty. -/
private lemma interval2_Da_empty {m a : ℕ} {D : ℝ} {Da : Finset ℕ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_lo : 6 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3) < (a : ℝ))
    (ha_hi : (a : ℝ) < (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) / (5 * ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3)))
    (hDa_mem : ∀ d ∈ Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    Da = ∅ := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_trans (by positivity) ha_lo
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  have hp := hDa_mem d hd
  have happrox := raStar_approx hm hD_pos hΔ40 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  set val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  set k : ℕ := ⌊val + (1 : ℝ) / 2⌋₊
  have hmD4 : (m : ℝ) / D ^ (4 : ℕ) = H / Δ ^ (4 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  have hda_le : (d : ℝ) + (a : ℝ) ≤ 2 * D := by have := hp.2.1; push_cast at this; exact this
  have hd_le : (d : ℝ) ≤ 2 * D := by linarith
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le hD_pos hp.1
  have happrox' : |val - (k : ℝ)| ≤ 10 / Δ := happrox
  have hval_gt : 10 / Δ < val := by
    have hden_le : (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have h1 : (d : ℝ) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hd_le 2; linarith
      have h2 : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hda_le 2; linarith
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have hval_ge : (m : ℝ) * (a : ℝ) ^ 3 / (16 * D ^ 4) ≤ val :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hlhs : (m : ℝ) * (a : ℝ) ^ 3 / (16 * D ^ 4) = H * (a : ℝ) ^ 3 / (16 * Δ ^ 4) := by
      have : (m : ℝ) * (a : ℝ) ^ 3 / (16 * D ^ 4) = ((m : ℝ) / D ^ 4) * ((a : ℝ) ^ 3 / 16) := by ring
      rw [this, hmD4]; ring
    have ha3_gt : 216 * Δ ^ (3 : ℕ) / H < (a : ℝ) ^ (3 : ℕ) := by
      have h1 := pow_lt_pow_left₀ ha_lo (by positivity) (by norm_num : 3 ≠ 0)
      have hrew : (6 * Δ / H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 216 * Δ ^ (3 : ℕ) / H := by
        rw [div_pow, mul_pow]
        have hH3 : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
        rw [hH3]; ring
      linarith
    have hstep : 10 / Δ < H * (a : ℝ) ^ 3 / (16 * Δ ^ 4) := by
      rw [div_lt_div_iff₀ hΔ_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_left ha3_gt hH_pos
      have hHcancel : H * (216 * Δ ^ 3 / H) = 216 * Δ ^ 3 := by field_simp [hH_pos.ne']
      rw [hHcancel] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul hΔ_pos
      linarith [pow_pos hΔ_pos 4]
    linarith
  have hval_lt : val < 1 - 10 / Δ := by
    have hden_ge : D ^ 4 ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := by
      have h1 : D ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hp.1 2
      have h2 : D ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have hval_le : val ≤ (m : ℝ) * (a : ℝ) ^ 3 / D ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have hrhs : (m : ℝ) * (a : ℝ) ^ 3 / D ^ 4 = H * (a : ℝ) ^ 3 / Δ ^ 4 := by
      have : (m : ℝ) * (a : ℝ) ^ 3 / D ^ 4 = ((m : ℝ) / D ^ 4) * (a : ℝ) ^ 3 := by ring
      rw [this, hmD4]; ring
    have ha3_lt : (a : ℝ) ^ (3 : ℕ) < Δ ^ (4 : ℕ) / (125 * H) := by
      have h1 := pow_lt_pow_left₀ ha_hi ha_rpos.le (by norm_num : 3 ≠ 0)
      have hrew : (Δ ^ ((4 : ℝ) / 3) / (5 * H ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) = Δ ^ (4 : ℕ) / (125 * H) := by
        rw [div_pow, mul_pow]
        have hΔ4 : (Δ ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
        have hH3 : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
        rw [hΔ4, hH3]; ring
      linarith
    have hval_small : H * (a : ℝ) ^ 3 / Δ ^ 4 < 1 / 125 := by
      rw [div_lt_div_iff₀ (pow_pos hΔ_pos 4) (by norm_num)]
      have hmul := mul_lt_mul_of_pos_left ha3_lt hH_pos
      have hHcancel : H * (Δ ^ 4 / (125 * H)) = Δ ^ 4 / 125 := by field_simp [hH_pos.ne']
      rw [hHcancel] at hmul
      linarith
    have h10_lt : 10 / Δ < (1 : ℝ) / 4 := by rw [div_lt_iff₀ hΔ_pos]; linarith
    linarith
  have hk_gt0 : (0 : ℝ) < (k : ℝ) := by linarith [(abs_le.mp happrox').2]
  have hk_lt1 : (k : ℝ) < 1 := by linarith [(abs_le.mp happrox').1]
  have hk_nat0 : 0 < k := by exact_mod_cast hk_gt0
  have hk_nat1 : k < 1 := by exact_mod_cast hk_lt1
  omega

/-- Fiber cardinality bound for Interval 3 (`Δ^(4/3)/(5*H^(1/3)) ≤ a ≤ Δ/U`). -/
private lemma interval3_fiber_card_bound {m a : ℕ} {D : ℝ} {F : Finset ℕ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_lo : (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) / (5 * ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3)) ≤ (a : ℝ))
    (hF_mem : ∀ d ∈ F, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a))
    (hF_gap : ∀ d1 ∈ F, ∀ d2 ∈ F, d1 < d2 → d1 + a ≤ d2)
    (hF_same : ∀ d1 ∈ F, ∀ d2 ∈ F,
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ =
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    (F.card : ℝ) ≤ 2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) := by
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero] at ha_rpos; exact lt_irrefl 0 ha_rpos
  by_cases hF2 : F.card ≤ 2
  · have h1 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF2
    have h2 : 0 ≤ 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) := by positivity
    linarith
  · have hF2' : 2 < F.card := not_le.mp hF2
    set l : List ℕ := F.sort (· ≤ ·)
    have hl_len : l.length = F.card := Finset.length_sort (· ≤ ·)
    have hl_strict : l.Pairwise (· < ·) := (Finset.sortedLT_sort F).pairwise
    have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ F :=
      fun i hi => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hl_mono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
      fun i j hi hj hij => List.pairwise_iff_getElem.mp hl_strict i j hi hj hij
    set s : ℕ := (F.card - 1) / 2
    have hs_bound : 2 * s < l.length := by omega
    set step : ℝ := Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3))
    have hstep_pos : 0 < step := by positivity
    have ha3_lo : Δ ^ (4 : ℕ) / (125 * H) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) ha_lo 3
      have hrew : (Δ ^ ((4 : ℝ) / 3) / (5 * H ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) = Δ ^ (4 : ℕ) / (125 * H) := by
        rw [div_pow, mul_pow]
        have hΔ4 : (Δ ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
        have hH3 : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
        rw [hΔ4, hH3]; ring
      linarith
    have h2step : ∀ t (ht : 2 * t < l.length),
        (t : ℝ) * step ≤ ((l[2 * t]'ht - l[0]'(by omega) : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have ht0 : 2 * t < l.length := by omega
        have hih := ih ht0
        have hm0 := hl_mem (2 * t) ht0
        have hm1 := hl_mem (2 * t + 1) (by omega)
        have hm2 := hl_mem (2 * t + 2) ht
        have hlt01 : l[2 * t] < l[2 * t + 1] := hl_mono _ _ _ _ (by omega)
        have hlt12 : l[2 * t + 1] < l[2 * t + 2] := hl_mono _ _ _ _ (by omega)
        have hg01 : l[2 * t] + a ≤ l[2 * t + 1] := hF_gap _ hm0 _ hm1 hlt01
        have hg12 : l[2 * t + 1] + a ≤ l[2 * t + 2] := hF_gap _ hm1 _ hm2 hlt12
        have hge2a : l[2 * t] + 2 * a ≤ l[2 * t + 2] := by omega
        have hp0 := hF_mem _ hm0
        have hp2 := hF_mem _ hm2
        have hb_ge_2a : 2 * (a : ℝ) ≤ ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * a ≤ l[2 * t + 2] - l[2 * t] by omega)
        have hdom : 256 * Δ ^ (3 : ℕ) < H * (a : ℝ) * ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) ^ (2 : ℕ) := by
          have hsq : 4 * (a : ℝ) ^ 2 ≤ ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hb_ge_2a 2; linarith
          have h4a3 : 4 * (a : ℝ) ^ 3 ≤ (a : ℝ) * ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq ha_rpos.le; linarith
          have hmul := mul_le_mul_of_nonneg_left (le_trans (by linarith : 4 * (Δ ^ 4 / (125 * H)) ≤ 4 * (a : ℝ) ^ 3) h4a3) hH_pos.le
          have hrew : H * (4 * (Δ ^ 4 / (125 * H))) = 4 * Δ ^ 4 / 125 := by field_simp [hH_pos.ne']
          have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ_pos 3
          nlinarith
        have hsp := Da_spacing_of_ge_2a hm hD_pos (by linarith) ha_pos hge2a
          hp0.1 hp2.2.1 hp0.2.2.1 hp0.2.2.2 hp2.2.2.1 hp2.2.2.2 hdom
        have hle0 : l[0]'(by omega) ≤ l[2 * t] := by
          by_cases ht_eq : t = 0
          · subst ht_eq; exact le_rfl
          · exact (hl_mono 0 (2 * t) _ _ (by omega)).le
        have hle2 : l[2 * t] ≤ l[2 * t + 2] := (lt_trans hlt01 hlt12).le
        have hadd_r : ((l[2 * t + 2] - l[0]'(by omega) : ℕ) : ℝ) =
            ((l[2 * t] - l[0]'(by omega) : ℕ) : ℝ) + ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) := by
          exact_mod_cast (show l[2 * t + 2] - l[0]'(by omega) =
            (l[2 * t] - l[0]'(by omega)) + (l[2 * t + 2] - l[2 * t]) by omega)
        have hidx : l[2 * (t + 1)] = l[2 * t + 2] := by congr 1
        rw [hidx, hadd_r, Nat.cast_succ]
        linarith
    have hspan_lo := h2step s hs_bound
    set d1 := l[0]'(by omega)
    set d2 := l[2 * s]'hs_bound
    have hd1_F := hl_mem 0 (by omega)
    have hd2_F := hl_mem (2 * s) hs_bound
    have hd1_lt_d2 : d1 < d2 := hl_mono 0 (2 * s) _ _ (by omega)
    have hp1 := hF_mem d1 hd1_F
    have hp2 := hF_mem d2 hd2_F
    have happrox1 :
        |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
          (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
            (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 / Δ :=
      raStar_approx hm hD_pos (by linarith) hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2
    have happrox2 :
        |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
          (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
            (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 / Δ :=
      raStar_approx hm hD_pos (by linarith) hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2
    have hsame_r : (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ) =
        (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ) := by exact_mod_cast hF_same d1 hd1_F d2 hd2_F
    have hRa_diff_le :
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ≤ 20 / Δ := by
      have h20 : 20 / Δ = 10 / Δ + 10 / Δ := by ring
      linarith [(abs_le.mp happrox1).2, (abs_le.mp happrox2).1, hsame_r, h20]
    have hRa_diff_ge := Ra_diff_lower hm hD_pos hp1.1 hp1.2.1 hp2.1 hp2.2.1 hd1_lt_d2
    have hspan_hi : ((d2 - d1 : ℕ) : ℝ) ≤ 1280 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) := by
      have hcomb := hRa_diff_ge.trans hRa_diff_le
      rw [div_le_div_iff₀ (by positivity) hΔ_pos] at hcomb
      rw [le_div_iff₀ (pow_pos ha_rpos 3)]
      have hΔ5 : Δ ^ 5 = Δ * Δ ^ 4 := by ring
      rw [hΔ5] at hcomb
      have hcomb' : ((a : ℝ) ^ (3 : ℕ) * ((d2 - d1 : ℕ) : ℝ)) * Δ ≤ (1280 * Δ ^ (4 : ℕ)) * Δ := by linarith
      have := le_of_mul_le_mul_right hcomb' hΔ_pos
      linarith
    have hs_le : (s : ℝ) ≤ 7680 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) := by
      have h1 : (s : ℝ) * step ≤ 1280 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) := hspan_lo.trans hspan_hi
      have hdiv : (s : ℝ) ≤ 1280 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) / step :=
        (le_div_iff₀ hstep_pos).mpr h1
      have hrew : 1280 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) / step =
          7680 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) := by
        dsimp only [step]
        have hΔ4 : Δ ^ (4 : ℕ) = Δ ^ ((7 : ℝ) / 3) * Δ ^ ((5 : ℝ) / 3) := by
          rw [← Real.rpow_add hΔ_pos, ← Real.rpow_natCast]; norm_num
        have ha3 : (a : ℝ) ^ (3 : ℕ) = (a : ℝ) ^ ((8 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add ha_rpos, ← Real.rpow_natCast]; norm_num
        rw [hΔ4, ha3]
        field_simp [(Real.rpow_pos_of_pos hΔ_pos ((5 : ℝ) / 3)).ne',
          (Real.rpow_pos_of_pos ha_rpos ((1 : ℝ) / 3)).ne',
          (Real.rpow_pos_of_pos ha_rpos ((8 : ℝ) / 3)).ne']
        ring
      linarith
    have hF_le_2s2 : (F.card : ℝ) ≤ 2 * (s : ℝ) + 2 := by
      exact_mod_cast (show F.card ≤ 2 * s + 2 by omega)
    have h2mul : 2 * (7680 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) =
        15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) := by ring
    linarith

/-- Interval 3 (`Δ^(4/3)/(5*H^(1/3)) ≤ a ≤ Δ/U`): full bound on `|D_a|`. -/
private lemma interval3_Da_card_bound {m a : ℕ} {D : ℝ} {Da : Finset ℕ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_lo : (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) / (5 * ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3)) ≤ (a : ℝ))
    (ha_dom : 256 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) < (a : ℝ) ^ (2 : ℕ))
    (ha_hi4 : 128 * (a : ℝ) ^ (4 : ℕ) < (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ))
    (hDa_mem : ∀ d ∈ Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let Δ : ℝ := D / H
    (Da.card : ℝ) ≤ (2 + H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ)) *
      (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) := by
  classical
  intro H Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  have hDa_gap : ∀ d1 ∈ Da, ∀ d2 ∈ Da, d1 < d2 → d1 + a ≤ d2 := by
    intro d1 hd1 d2 hd2 h12
    by_contra hlt
    have hp1 := hDa_mem d1 hd1
    have hp2 := hDa_mem d2 hd2
    exact Da_no_small_gap hm hD_pos (by linarith) hp1.1 hp2.2.1
      hp1.2.2.1 hp1.2.2.2 hp2.2.2.1 hp2.2.2.2 h12 (not_le.mp hlt) ha_dom ha_hi4
  let rStar : ℕ → ℕ := fun d =>
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
      (1 : ℝ) / 2⌋₊
  set Rmax : ℕ := ⌊H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) + (1 : ℝ) / 2⌋₊
  have hmD4 : (m : ℝ) / D ^ (4 : ℕ) = H / Δ ^ (4 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  have himg_sub : Da.image rStar ⊆ Finset.Icc 0 Rmax := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, Nat.floor_mono ?_⟩
    have hp := hDa_mem d hd
    have hden_ge : D ^ 4 ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := by
      have h1 : D ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hp.1 2
      have h2 : D ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have hval_le : (m : ℝ) * (a : ℝ) ^ 3 / ((d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2) ≤
        H * (a : ℝ) ^ 3 / Δ ^ 4 := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) ^ 3)
        (pow_pos hD_pos 4) hden_ge
      have h2 : (m : ℝ) * (a : ℝ) ^ 3 / D ^ 4 = H * (a : ℝ) ^ 3 / Δ ^ 4 := by
        have : (m : ℝ) * (a : ℝ) ^ 3 / D ^ 4 = ((m : ℝ) / D ^ 4) * (a : ℝ) ^ 3 := by ring
        rw [this, hmD4]; ring
      linarith
    linarith
  have himg_card : ((Da.image rStar).card : ℝ) ≤ 2 + H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) := by
    have h1 : (Da.image rStar).card ≤ (Finset.Icc 0 Rmax).card := Finset.card_le_card himg_sub
    have h2 : (Finset.Icc 0 Rmax).card = Rmax + 1 := by simp
    have h3 : (Rmax : ℝ) ≤ H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) + (1 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have h1_r : ((Da.image rStar).card : ℝ) ≤ (Rmax : ℝ) + 1 := by
      have : (Da.image rStar).card ≤ Rmax + 1 := h2 ▸ h1
      exact_mod_cast this
    linarith
  have hfib_sum : (Da.card : ℝ) = ∑ r ∈ Da.image rStar, ((Da.filter (fun d => rStar d = r)).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_image rStar Da
    exact_mod_cast hnat
  rw [hfib_sum]
  calc ∑ r ∈ Da.image rStar, ((Da.filter (fun d => rStar d = r)).card : ℝ)
      ≤ ∑ _r ∈ Da.image rStar, (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine interval3_fiber_card_bound hm hD_pos hΔ_big ha_lo
          (fun d hd => hDa_mem d (Finset.mem_filter.mp hd).1)
          (fun d1 hd1 d2 hd2 h12 => hDa_gap d1 (Finset.mem_filter.mp hd1).1 d2 (Finset.mem_filter.mp hd2).1 h12)
          (fun d1 hd1 d2 hd2 => by
            have h1 := (Finset.mem_filter.mp hd1).2
            have h2 := (Finset.mem_filter.mp hd2).2
            exact h1.trans h2.symm)
    _ = ((Da.image rStar).card : ℝ) * (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 + H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ)) *
        (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right himg_card (by positivity)

private lemma interval1_sum_bound {m : ℕ} {D Tgt : ℝ} {DaFin : ℕ → Finset ℕ} {S1 : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 0 < D)
    (hΔ_hi : D / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000))
    (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hD2_lt : 128 * (m : ℝ) ^ ((1 : ℝ) / 5) * D ^ (2 : ℕ) < 3 * (m : ℝ))
    (hT1a : (m : ℝ) ^ ((1 : ℝ) / 30 + 2 / 1000000) ≤ (1 : ℝ) / 18 * Tgt)
    (hT1b : (m : ℝ) ^ ((8 : ℝ) / 45 + 4 / 3000000) ≤ (1 : ℝ) / 648 * Tgt)
    (hS1_mem : ∀ a ∈ S1, 1 ≤ a ∧ (a : ℝ) ≤ 6 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3))
    (hDa_mem : ∀ a d, d ∈ DaFin a → D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    ∑ a ∈ S1, ((DaFin a).card : ℝ) ≤ (2 : ℝ) / 3 * Tgt := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  set A0 : ℝ := 6 * Δ / H ^ ((1 : ℝ) / 3)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hS1_card : (S1.card : ℝ) ≤ A0 := by
    have hsub : S1 ⊆ Finset.Icc 1 ⌊A0⌋₊ := by
      intro a ha
      have hf := hS1_mem a ha
      exact Finset.mem_Icc.mpr ⟨hf.1, Nat.le_floor hf.2⟩
    have hc : S1.card ≤ ⌊A0⌋₊ := by
      have := Finset.card_le_card hsub; simp at this; exact this
    exact (by exact_mod_cast hc : (S1.card : ℝ) ≤ (⌊A0⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hterm : ∀ a ∈ S1, ((DaFin a).card : ℝ) ≤ 1 + 6 * H * A0 ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) := by
    intro a ha
    have hf := hS1_mem a ha
    have hbound := interval1_Da_card_bound hm1 hD_pos hΔ_big hD2_lt hf.1 hf.2 (hDa_mem a)
    have ha_pow : (a : ℝ) ^ ((1 : ℝ) / 3) ≤ A0 ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg a) hf.2 (by norm_num)
    have hmul : 6 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) ≤
        6 * H * A0 ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow (by positivity)) (by positivity)
    linarith
  have hsum1 : ∑ a ∈ S1, ((DaFin a).card : ℝ) ≤ A0 + 6 * H * A0 ^ ((4 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hS1_card
      (by positivity : 0 ≤ 1 + 6 * H * A0 ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3))
    have hA0_pos : 0 < A0 := by positivity
    have hA0_pow : A0 * A0 ^ ((1 : ℝ) / 3) = A0 ^ ((4 : ℝ) / 3) := by
      rw [show A0 * A0 ^ ((1 : ℝ) / 3) = A0 ^ (1 : ℝ) * A0 ^ ((1 : ℝ) / 3) by rw [Real.rpow_one],
        ← Real.rpow_add hA0_pos]
      norm_num
    have hexpand : A0 * (1 + 6 * H * A0 ^ ((1 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3)) =
        A0 + 6 * H * (A0 * A0 ^ ((1 : ℝ) / 3)) / Δ ^ ((2 : ℝ) / 3) := by ring
    rw [hexpand, hA0_pow] at h2
    linarith
  have hA0_le : A0 ≤ (1 : ℝ) / 3 * Tgt := by
    have hH13 : H ^ ((1 : ℝ) / 3) = (m : ℝ) ^ ((1 : ℝ) / 15) := by
      dsimp only [H]; rw [← Real.rpow_mul hm_pos.le]; norm_num
    have h1 : A0 ≤ 6 * (m : ℝ) ^ ((1 : ℝ) / 30 + 2 / 1000000) := by
      dsimp only [A0]; rw [hH13]
      calc 6 * Δ / (m : ℝ) ^ ((1 : ℝ) / 15)
          ≤ 6 * (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) / (m : ℝ) ^ ((1 : ℝ) / 15) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_hi (by norm_num)) (by positivity)
        _ = 6 * ((m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) / (m : ℝ) ^ ((1 : ℝ) / 15)) := by ring
        _ = 6 * (m : ℝ) ^ ((1 : ℝ) / 30 + 2 / 1000000) := by
            rw [← Real.rpow_sub hm_pos]; congr 2; norm_num
    linarith
  have hA0_main : 6 * H * A0 ^ ((4 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) ≤ (1 : ℝ) / 3 * Tgt := by
    have hA0_pow : A0 ^ ((4 : ℝ) / 3) =
        (6 : ℝ) ^ ((4 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3) / H ^ ((4 : ℝ) / 9) := by
      dsimp only [A0]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hΔ_pos.le,
        ← Real.rpow_mul hH_pos.le]
      congr 2; norm_num
    have h6_le : (6 : ℝ) ^ ((4 : ℝ) / 3) ≤ 36 := by
      calc (6 : ℝ) ^ ((4 : ℝ) / 3) ≤ (6 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 36 := by norm_num
    have hH_div : H / H ^ ((4 : ℝ) / 9) = H ^ ((5 : ℝ) / 9) := by
      rw [show H / H ^ ((4 : ℝ) / 9) = H ^ (1 : ℝ) / H ^ ((4 : ℝ) / 9) by rw [Real.rpow_one],
        ← Real.rpow_sub hH_pos]
      norm_num
    have hΔ_div : Δ ^ ((4 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) = Δ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_sub hΔ_pos]; norm_num
    have hrew : 6 * H * A0 ^ ((4 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3) =
        (6 * (6 : ℝ) ^ ((4 : ℝ) / 3)) * (H ^ ((5 : ℝ) / 9) * Δ ^ ((2 : ℝ) / 3)) := by
      rw [hA0_pow]
      calc 6 * H * ((6 : ℝ) ^ ((4 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3) / H ^ ((4 : ℝ) / 9)) / Δ ^ ((2 : ℝ) / 3)
          = (6 * (6 : ℝ) ^ ((4 : ℝ) / 3)) * ((H / H ^ ((4 : ℝ) / 9)) * (Δ ^ ((4 : ℝ) / 3) / Δ ^ ((2 : ℝ) / 3))) := by ring
        _ = (6 * (6 : ℝ) ^ ((4 : ℝ) / 3)) * (H ^ ((5 : ℝ) / 9) * Δ ^ ((2 : ℝ) / 3)) := by rw [hH_div, hΔ_div]
    rw [hrew]
    have hH59 : H ^ ((5 : ℝ) / 9) = (m : ℝ) ^ ((1 : ℝ) / 9) := by
      dsimp only [H]; rw [← Real.rpow_mul hm_pos.le]; norm_num
    have hΔ23 : Δ ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 15 + 4 / 3000000) := by
      calc Δ ^ ((2 : ℝ) / 3) ≤ ((m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hΔ_pos.le hΔ_hi (by norm_num)
        _ = (m : ℝ) ^ ((1 : ℝ) / 15 + 4 / 3000000) := by
            rw [← Real.rpow_mul hm_pos.le]; congr 1; norm_num
    have hprod : H ^ ((5 : ℝ) / 9) * Δ ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ ((8 : ℝ) / 45 + 4 / 3000000) := by
      rw [hH59]
      calc (m : ℝ) ^ ((1 : ℝ) / 9) * Δ ^ ((2 : ℝ) / 3)
          ≤ (m : ℝ) ^ ((1 : ℝ) / 9) * (m : ℝ) ^ ((1 : ℝ) / 15 + 4 / 3000000) :=
            mul_le_mul_of_nonneg_left hΔ23 (by positivity)
        _ = (m : ℝ) ^ ((8 : ℝ) / 45 + 4 / 3000000) := by
            rw [← Real.rpow_add hm_pos]; congr 1; norm_num
    have h1 : (6 * (6 : ℝ) ^ ((4 : ℝ) / 3)) * (H ^ ((5 : ℝ) / 9) * Δ ^ ((2 : ℝ) / 3)) ≤
        216 * (m : ℝ) ^ ((8 : ℝ) / 45 + 4 / 3000000) := by
      have hcoef : 6 * (6 : ℝ) ^ ((4 : ℝ) / 3) ≤ 216 := by linarith
      exact mul_le_mul hcoef hprod (by positivity) (by norm_num)
    linarith
  linarith

private lemma interval3_term_bound {m a : ℕ} {D : ℝ} {Da : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 0 < D)
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_hi : D / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000))
    (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hDom_ev : (m : ℝ) ^ ((1 : ℝ) / 10 + 6 / 1000000) ≤ (1 : ℝ) / 10000 * (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000))
    (hHi4_ev : (m : ℝ) ^ (0 : ℝ) ≤ (1 : ℝ) / 200 * (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000 + 4 / 100000))
    (ha_lo : (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) / (5 * ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3)) ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / (m : ℝ) ^ ((1 : ℝ) / 100000))
    (hDa_mem : ∀ d ∈ Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
    let Δ : ℝ := D / H
    let A1 : ℝ := Δ ^ ((4 : ℝ) / 3) / (5 * H ^ ((1 : ℝ) / 3))
    (Da.card : ℝ) ≤ 4 + 2 * H / (Δ * U ^ (3 : ℕ)) +
      30720 * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
      15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3)) := by
  intro H U Δ A1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hA1_pos : 0 < A1 := by positivity
  have ha_rpos : 0 < (a : ℝ) := lt_of_lt_of_le hA1_pos ha_lo
  have ha_dom : 256 * Δ ^ (3 : ℕ) / H < (a : ℝ) ^ (2 : ℕ) := by
    have hA1_sq : (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000) / 25 ≤ A1 ^ (2 : ℕ) := by
      dsimp only [A1]
      rw [div_pow, mul_pow]
      have hΔ_num : (m : ℝ) ^ ((4 : ℝ) / 15 - 16 / 3000000) ≤ (Δ ^ ((4 : ℝ) / 3)) ^ (2 : ℕ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hΔ_lo (show (0 : ℝ) ≤ (4 : ℝ) / 3 by norm_num)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [rpow_pow_nat (by positivity) 2, ← Real.rpow_mul hm_pos.le] at h2
        have hexp : ((1 : ℝ) / 10 - 2 / 1000000) * ((4 : ℝ) / 3 * ((2 : ℕ) : ℝ)) =
            (4 : ℝ) / 15 - 16 / 3000000 := by push_cast; norm_num
        rwa [hexp] at h2
      have hH_den : (H ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (m : ℝ) ^ ((2 : ℝ) / 15) := by
        dsimp only [H]; rw [rpow_pow_nat (by positivity) 2, ← Real.rpow_mul hm_pos.le]
        congr 1; push_cast; norm_num
      rw [hH_den]
      have hdiv := div_le_div_of_nonneg_right hΔ_num (by positivity : 0 ≤ (5 : ℝ) ^ 2 * (m : ℝ) ^ ((2 : ℝ) / 15))
      have hrew : (m : ℝ) ^ ((4 : ℝ) / 15 - 16 / 3000000) / ((5 : ℝ) ^ 2 * (m : ℝ) ^ ((2 : ℝ) / 15)) =
          (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000) / 25 := by
        have hsub : (m : ℝ) ^ ((4 : ℝ) / 15 - 16 / 3000000) / (m : ℝ) ^ ((2 : ℝ) / 15) =
            (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000) := by
          rw [← Real.rpow_sub hm_pos]; congr 1; norm_num
        calc (m : ℝ) ^ ((4 : ℝ) / 15 - 16 / 3000000) / ((5 : ℝ) ^ 2 * (m : ℝ) ^ ((2 : ℝ) / 15))
            = ((m : ℝ) ^ ((4 : ℝ) / 15 - 16 / 3000000) / (m : ℝ) ^ ((2 : ℝ) / 15)) / 25 := by ring
          _ = (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000) / 25 := by rw [hsub]
      linarith
    have hΔ3_H : 256 * Δ ^ (3 : ℕ) / H ≤ 256 * (m : ℝ) ^ ((1 : ℝ) / 10 + 6 / 1000000) := by
      have hΔ3 : Δ ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 6 / 1000000) := by
        have h1 := pow_le_pow_left₀ hΔ_pos.le hΔ_hi 3
        rw [rpow_pow_nat hm_pos.le 3] at h1
        have hexp : ((1 : ℝ) / 10 + 2 / 1000000) * ((3 : ℕ) : ℝ) = (3 : ℝ) / 10 + 6 / 1000000 := by
          push_cast; norm_num
        rwa [hexp] at h1
      calc 256 * Δ ^ (3 : ℕ) / H
          ≤ 256 * (m : ℝ) ^ ((3 : ℝ) / 10 + 6 / 1000000) / H :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ3 (by norm_num)) hH_pos.le
        _ = 256 * ((m : ℝ) ^ ((3 : ℝ) / 10 + 6 / 1000000) / (m : ℝ) ^ ((1 : ℝ) / 5)) := by
            dsimp only [H]; ring
        _ = 256 * (m : ℝ) ^ ((1 : ℝ) / 10 + 6 / 1000000) := by
            rw [← Real.rpow_sub hm_pos]; congr 2; norm_num
    have ha_sq : A1 ^ (2 : ℕ) ≤ (a : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hA1_pos.le ha_lo 2
    have hpos_rhs : 0 < (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000) := by positivity
    linarith
  have ha_hi4 : 128 * (a : ℝ) ^ (4 : ℕ) < Δ ^ (5 : ℕ) := by
    have ha4 : (a : ℝ) ^ (4 : ℕ) ≤ Δ ^ (4 : ℕ) / U ^ (4 : ℕ) := by
      have h1 := pow_le_pow_left₀ ha_rpos.le ha_hi 4
      rwa [div_pow] at h1
    have hΔU4 : 200 ≤ Δ * U ^ (4 : ℕ) := by
      have hU4 : U ^ (4 : ℕ) = (m : ℝ) ^ ((4 : ℝ) / 100000) := by
        dsimp only [U]; rw [rpow_pow_nat hm_pos.le 4]; congr 1; push_cast; norm_num
      rw [hU4]
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000 + 4 / 100000) ≤ Δ * (m : ℝ) ^ ((4 : ℝ) / 100000) := by
        rw [Real.rpow_add hm_pos]
        exact mul_le_mul_of_nonneg_right hΔ_lo (by positivity)
      rw [Real.rpow_zero] at hHi4_ev
      linarith
    have hstep : 128 * (Δ ^ (4 : ℕ) / U ^ (4 : ℕ)) < Δ ^ (5 : ℕ) := by
      rw [mul_div_assoc', div_lt_iff₀ (pow_pos hU_pos 4)]
      have hΔ4_pos : 0 < Δ ^ 4 := pow_pos hΔ_pos 4
      have hΔ5 : Δ ^ 5 * U ^ 4 = Δ ^ 4 * (Δ * U ^ 4) := by ring
      rw [hΔ5]; nlinarith
    linarith
  have hbound : (Da.card : ℝ) ≤ (2 + H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ)) *
      (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) :=
    interval3_Da_card_bound hm1 hD_pos hΔ_big ha_lo ha_dom ha_hi4 hDa_mem
  have hexpand : (2 + H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ)) *
      (2 + 15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) =
      4 + 2 * H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) +
      30720 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) +
      15360 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((5 : ℝ) / 3) := by
    have ha3_eq : (a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3) = (a : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub ha_rpos]; norm_num
    have hΔ4_eq : Δ ^ ((7 : ℝ) / 3) / Δ ^ (4 : ℕ) = (Δ ^ ((5 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hΔ_pos, ← Real.rpow_neg hΔ_pos.le]; norm_num
    have hcross : (H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ)) * (15360 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) =
        15360 * H * ((a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3)) * (Δ ^ ((7 : ℝ) / 3) / Δ ^ (4 : ℕ)) := by ring
    rw [mul_add, add_mul, add_mul, hcross, ha3_eq, hΔ4_eq]
    ring
  rw [hexpand] at hbound
  have ht2 : 2 * H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) ≤ 2 * H / (Δ * U ^ (3 : ℕ)) := by
    have ha3 : (a : ℝ) ^ (3 : ℕ) ≤ (Δ / U) ^ (3 : ℕ) := pow_le_pow_left₀ ha_rpos.le ha_hi 3
    have h1 : 2 * H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) ≤ 2 * H * (Δ / U) ^ (3 : ℕ) / Δ ^ (4 : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by positivity)) (by positivity)
    have hrew : 2 * H * (Δ / U) ^ (3 : ℕ) / Δ ^ (4 : ℕ) = 2 * H / (Δ * U ^ (3 : ℕ)) := by
      rw [div_pow]; field_simp [hΔ_pos.ne', hU_pos.ne']
    linarith
  have ht3 : 30720 * Δ ^ ((7 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) ≤
      30720 * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact Real.rpow_le_rpow hA1_pos.le ha_lo (by norm_num)
  have ht4 : 15360 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((5 : ℝ) / 3) ≤
      15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3)) := by
    have ha13 : (a : ℝ) ^ ((1 : ℝ) / 3) ≤ (Δ / U) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow ha_rpos.le ha_hi (by norm_num)
    have h1 : 15360 * H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((5 : ℝ) / 3) ≤
        15360 * H * (Δ / U) ^ ((1 : ℝ) / 3) / Δ ^ ((5 : ℝ) / 3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 (by positivity)) (by positivity)
    have hrew : 15360 * H * (Δ / U) ^ ((1 : ℝ) / 3) / Δ ^ ((5 : ℝ) / 3) =
        15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3)) := by
      rw [Real.div_rpow hΔ_pos.le hU_pos.le]
      have hΔ_split : Δ ^ ((5 : ℝ) / 3) = Δ ^ ((4 : ℝ) / 3) * Δ ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hΔ_pos]; norm_num
      rw [hΔ_split]
      field_simp [(Real.rpow_pos_of_pos hΔ_pos ((1 : ℝ) / 3)).ne',
        (Real.rpow_pos_of_pos hΔ_pos ((4 : ℝ) / 3)).ne',
        (Real.rpow_pos_of_pos hU_pos ((1 : ℝ) / 3)).ne']
    linarith
  linarith

private lemma interval3_sum_bound {m : ℕ} {D Tgt : ℝ} {DaFin : ℕ → Finset ℕ} {S3 : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 0 < D)
    (hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hΔ_hi : D / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000))
    (hΔ_big : 25000 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hDom_ev : (m : ℝ) ^ ((1 : ℝ) / 10 + 6 / 1000000) ≤ (1 : ℝ) / 10000 * (m : ℝ) ^ ((2 : ℝ) / 15 - 16 / 3000000))
    (hHi4_ev : (m : ℝ) ^ (0 : ℝ) ≤ (1 : ℝ) / 200 * (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000 + 4 / 100000))
    (hT3a : (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000 - 1 / 100000) ≤ (1 : ℝ) / 12 * Tgt)
    (hT3b : (m : ℝ) ^ ((1 : ℝ) / 5 - 4 / 100000) ≤ (1 : ℝ) / 6 * Tgt)
    (hT3c : (m : ℝ) ^ ((7 : ℝ) / 45 + 4 / 9000000 - 1 / 100000) ≤ (1 : ℝ) / (3 * 30720 * 125) * Tgt)
    (hT3d : (m : ℝ) ^ ((1 : ℝ) / 6 + 2 / 3000000 - 4 / 300000) ≤ (1 : ℝ) / (3 * 15360) * Tgt)
    (hS3_card : (S3.card : ℝ) ≤ (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / (m : ℝ) ^ ((1 : ℝ) / 100000))
    (hS3_mem : ∀ a ∈ S3,
      (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) / (5 * ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3)) ≤ (a : ℝ) ∧
      (a : ℝ) ≤ (D / (m : ℝ) ^ ((1 : ℝ) / 5)) / (m : ℝ) ^ ((1 : ℝ) / 100000))
    (hDa_mem : ∀ a d, d ∈ DaFin a → D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a)) :
    ∑ a ∈ S3, ((DaFin a).card : ℝ) ≤ (4 : ℝ) / 3 * Tgt := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
  set Δ : ℝ := D / H
  set A1 : ℝ := Δ ^ ((4 : ℝ) / 3) / (5 * H ^ ((1 : ℝ) / 3))
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hsum3 : ∑ a ∈ S3, ((DaFin a).card : ℝ) ≤
      4 * (Δ / U) + 2 * H / U ^ (4 : ℕ) +
      30720 * (Δ / U) * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
      15360 * H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3)) := by
    have hterm : ∀ a ∈ S3, ((DaFin a).card : ℝ) ≤
        4 + 2 * H / (Δ * U ^ (3 : ℕ)) +
        30720 * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
        15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3)) := fun a ha =>
      interval3_term_bound hm1 hD_pos hΔ_lo hΔ_hi hΔ_big hDom_ev hHi4_ev
        (hS3_mem a ha).1 (hS3_mem a ha).2 (hDa_mem a)
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hS3_card
      (by positivity : 0 ≤ 4 + 2 * H / (Δ * U ^ (3 : ℕ)) +
        30720 * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
        15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3)))
    have hrew1 : (Δ / U) * (2 * H / (Δ * U ^ (3 : ℕ))) = 2 * H / U ^ (4 : ℕ) := by
      field_simp [hΔ_pos.ne', hU_pos.ne']
    have hrew2 : (Δ / U) * (15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3))) =
        15360 * H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3)) := by
      have hΔ_s : Δ ^ ((4 : ℝ) / 3) = Δ * Δ ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num]
        rw [Real.rpow_add hΔ_pos, Real.rpow_one]
      have hU_s : U ^ ((4 : ℝ) / 3) = U * U ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num]
        rw [Real.rpow_add hU_pos, Real.rpow_one]
      rw [hΔ_s, hU_s]
      field_simp [hΔ_pos.ne', hU_pos.ne',
        (Real.rpow_pos_of_pos hΔ_pos ((1 : ℝ) / 3)).ne',
        (Real.rpow_pos_of_pos hU_pos ((1 : ℝ) / 3)).ne']
    have hexp : (Δ / U) * (4 + 2 * H / (Δ * U ^ (3 : ℕ)) +
        30720 * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
        15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3))) =
        4 * (Δ / U) + (Δ / U) * (2 * H / (Δ * U ^ (3 : ℕ))) +
        30720 * (Δ / U) * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) +
        (Δ / U) * (15360 * H / (Δ ^ ((4 : ℝ) / 3) * U ^ ((1 : ℝ) / 3))) := by ring
    rw [hexp, hrew1, hrew2] at h2
    linarith
  have hb1 : 4 * (Δ / U) ≤ (1 : ℝ) / 3 * Tgt := by
    have h1 : Δ / U ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000 - 1 / 100000) := by
      calc Δ / U ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) / U :=
            div_le_div_of_nonneg_right hΔ_hi hU_pos.le
        _ = (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000 - 1 / 100000) := by
            dsimp only [U]; rw [← Real.rpow_sub hm_pos]
    linarith
  have hb2 : 2 * H / U ^ (4 : ℕ) ≤ (1 : ℝ) / 3 * Tgt := by
    have h1 : H / U ^ (4 : ℕ) = (m : ℝ) ^ ((1 : ℝ) / 5 - 4 / 100000) := by
      dsimp only [H, U]; rw [rpow_pow_nat hm_pos.le 4, ← Real.rpow_sub hm_pos]
      congr 1; push_cast; norm_num
    have h2 : 2 * H / U ^ (4 : ℕ) = 2 * (H / U ^ (4 : ℕ)) := by ring
    rw [h2, h1]; linarith
  have hb3 : 30720 * (Δ / U) * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) ≤ (1 : ℝ) / 3 * Tgt := by
    have hA1_pow : A1 ^ ((8 : ℝ) / 3) =
        Δ ^ ((32 : ℝ) / 9) / ((5 : ℝ) ^ ((8 : ℝ) / 3) * H ^ ((8 : ℝ) / 9)) := by
      dsimp only [A1]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hH_pos.le]
      congr 1 <;> congr 1 <;> norm_num
    have hrew : 30720 * (Δ / U) * Δ ^ ((7 : ℝ) / 3) / A1 ^ ((8 : ℝ) / 3) =
        30720 * (5 : ℝ) ^ ((8 : ℝ) / 3) * (H ^ ((8 : ℝ) / 9) / (Δ ^ ((2 : ℝ) / 9) * U)) := by
      rw [hA1_pow]
      have hΔ_s : Δ ^ ((32 : ℝ) / 9) = Δ * Δ ^ ((7 : ℝ) / 3) * Δ ^ ((2 : ℝ) / 9) := by
        conv_lhs => rw [show ((32 : ℝ) / 9) = (1 + (7 : ℝ) / 3) + (2 : ℝ) / 9 by norm_num]
        rw [Real.rpow_add hΔ_pos, Real.rpow_add hΔ_pos, Real.rpow_one]
      rw [hΔ_s]
      field_simp [hΔ_pos.ne', hU_pos.ne',
        (Real.rpow_pos_of_pos hΔ_pos ((7 : ℝ) / 3)).ne',
        (Real.rpow_pos_of_pos hΔ_pos ((2 : ℝ) / 9)).ne',
        (Real.rpow_pos_of_pos hH_pos ((8 : ℝ) / 9)).ne']
    rw [hrew]
    have h5_le : (5 : ℝ) ^ ((8 : ℝ) / 3) ≤ 125 := by
      calc (5 : ℝ) ^ ((8 : ℝ) / 3) ≤ (5 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 125 := by norm_num
    have hfrac : H ^ ((8 : ℝ) / 9) / (Δ ^ ((2 : ℝ) / 9) * U) ≤
        (m : ℝ) ^ ((7 : ℝ) / 45 + 4 / 9000000 - 1 / 100000) := by
      have hH89 : H ^ ((8 : ℝ) / 9) = (m : ℝ) ^ ((8 : ℝ) / 45) := by
        dsimp only [H]; rw [← Real.rpow_mul hm_pos.le]; norm_num
      have hΔ29 : (m : ℝ) ^ ((1 : ℝ) / 45 - 4 / 9000000) ≤ Δ ^ ((2 : ℝ) / 9) := by
        calc (m : ℝ) ^ ((1 : ℝ) / 45 - 4 / 9000000)
            = ((m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000)) ^ ((2 : ℝ) / 9) := by
              rw [← Real.rpow_mul hm_pos.le]; congr 1; norm_num
          _ ≤ Δ ^ ((2 : ℝ) / 9) := Real.rpow_le_rpow (by positivity) hΔ_lo (by norm_num)
      rw [hH89]
      calc (m : ℝ) ^ ((8 : ℝ) / 45) / (Δ ^ ((2 : ℝ) / 9) * U)
          ≤ (m : ℝ) ^ ((8 : ℝ) / 45) / ((m : ℝ) ^ ((1 : ℝ) / 45 - 4 / 9000000) * U) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hΔ29 hU_pos.le)
        _ = (m : ℝ) ^ ((7 : ℝ) / 45 + 4 / 9000000 - 1 / 100000) := by
            dsimp only [U]
            rw [← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos]; congr 1; norm_num
    have h1 : 30720 * (5 : ℝ) ^ ((8 : ℝ) / 3) * (H ^ ((8 : ℝ) / 9) / (Δ ^ ((2 : ℝ) / 9) * U)) ≤
        30720 * 125 * (m : ℝ) ^ ((7 : ℝ) / 45 + 4 / 9000000 - 1 / 100000) := by
      have hcoef : 30720 * (5 : ℝ) ^ ((8 : ℝ) / 3) ≤ 30720 * 125 := by linarith
      exact mul_le_mul hcoef hfrac (by positivity) (by norm_num)
    linarith
  have hb4 : 15360 * H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3)) ≤ (1 : ℝ) / 3 * Tgt := by
    have hΔ13 : (m : ℝ) ^ ((1 : ℝ) / 30 - 2 / 3000000) ≤ Δ ^ ((1 : ℝ) / 3) := by
      calc (m : ℝ) ^ ((1 : ℝ) / 30 - 2 / 3000000)
          = ((m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hm_pos.le]; congr 1; norm_num
        _ ≤ Δ ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hΔ_lo (by norm_num)
    have hU43 : U ^ ((4 : ℝ) / 3) = (m : ℝ) ^ ((4 : ℝ) / 300000) := by
      dsimp only [U]; rw [← Real.rpow_mul hm_pos.le]; norm_num
    have hfrac : H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3)) ≤
        (m : ℝ) ^ ((1 : ℝ) / 6 + 2 / 3000000 - 4 / 300000) := by
      rw [hU43]
      calc H / (Δ ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 300000))
          ≤ H / ((m : ℝ) ^ ((1 : ℝ) / 30 - 2 / 3000000) * (m : ℝ) ^ ((4 : ℝ) / 300000)) :=
            div_le_div_of_nonneg_left hH_pos.le (by positivity)
              (mul_le_mul_of_nonneg_right hΔ13 (by positivity))
        _ = (m : ℝ) ^ ((1 : ℝ) / 6 + 2 / 3000000 - 4 / 300000) := by
            dsimp only [H]
            rw [← Real.rpow_add hm_pos, ← Real.rpow_sub hm_pos]; congr 1; norm_num
    have h1 : 15360 * H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3)) =
        15360 * (H / (Δ ^ ((1 : ℝ) / 3) * U ^ ((4 : ℝ) / 3))) := by ring
    rw [h1]; linarith
  linarith

lemma solution_proof : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1
  have eΔ_big := eventually_rpow_le_mul_rpow (p := 0) (q := (1 : ℝ) / 10 - 2 / 1000000)
    (c := 1 / 25000) (by norm_num) (by norm_num)
  have eD2 := eventually_rpow_le_mul_rpow (p := (4 : ℝ) / 5 + 4 / 1000000) (q := 1)
    (c := 1 / 128) (by norm_num) (by norm_num)
  have eDom := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 10 + 6 / 1000000)
    (q := (2 : ℝ) / 15 - 16 / 3000000) (c := 1 / 10000) (by norm_num) (by norm_num)
  have eHi4 := eventually_rpow_le_mul_rpow (p := 0)
    (q := (1 : ℝ) / 10 - 2 / 1000000 + 4 / 100000) (c := 1 / 200) (by norm_num) (by norm_num)
  have eT1a := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 30 + 2 / 1000000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / 18) (by norm_num) (by norm_num)
  have eT1b := eventually_rpow_le_mul_rpow (p := (8 : ℝ) / 45 + 4 / 3000000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / 648) (by norm_num) (by norm_num)
  have eT3a := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 10 + 2 / 1000000 - 1 / 100000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / 12) (by norm_num) (by norm_num)
  have eT3b := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 5 - 4 / 100000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / 6) (by norm_num) (by norm_num)
  have eT3c := eventually_rpow_le_mul_rpow (p := (7 : ℝ) / 45 + 4 / 9000000 - 1 / 100000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / (3 * 30720 * 125)) (by norm_num) (by norm_num)
  have eT3d := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 6 + 2 / 3000000 - 4 / 300000)
    (q := (1 : ℝ) / 5 - 1 / 100000) (c := 1 / (3 * 15360)) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (10 : ℕ), eΔ_big, eD2, eDom, eHi4,
    eT1a, eT1b, eT3a, eT3b, eT3c, eT3d] with
    m hm hΔ_ev hD2_ev hDom_ev hHi4_ev hT1a hT1b hT3a hT3b hT3c hT3d
  classical
  intro D hD_lo hD_hi
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
  set Δ : ℝ := D / H
  set Tgt : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5 - 1 / 100000)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) ≤ Δ := by
    dsimp only [Δ, H]
    rw [le_div_iff₀ hH_pos, ← Real.rpow_add hm_pos]
    have hexp : ((1 : ℝ) / 10 - 2 / 1000000) + (1 : ℝ) / 5 = (3 : ℝ) / 10 - 2 / 1000000 := by norm_num
    rw [hexp]; exact hD_lo
  have hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) := by
    dsimp only [Δ, H]
    rw [div_le_iff₀ hH_pos, ← Real.rpow_add hm_pos]
    have hexp : ((1 : ℝ) / 10 + 2 / 1000000) + (1 : ℝ) / 5 = (3 : ℝ) / 10 + 2 / 1000000 := by norm_num
    rw [hexp]; exact hD_hi
  have hΔ_big : 25000 ≤ Δ := by
    rw [Real.rpow_zero] at hΔ_ev
    linarith
  have hD2_lt : 128 * H * D ^ (2 : ℕ) < 3 * (m : ℝ) := by
    have hD2_le : D ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 5 + 4 / 1000000) := by
      have h1 := pow_le_pow_left₀ hD_pos.le hD_hi 2
      rw [rpow_pow_nat hm_pos.le 2] at h1
      have hexp : ((3 : ℝ) / 10 + 2 / 1000000) * ((2 : ℕ) : ℝ) = (3 : ℝ) / 5 + 4 / 1000000 := by
        push_cast; norm_num
      rwa [hexp] at h1
    have hHD2 : H * D ^ (2 : ℕ) ≤ (m : ℝ) ^ ((4 : ℝ) / 5 + 4 / 1000000) := by
      calc H * D ^ (2 : ℕ) ≤ H * (m : ℝ) ^ ((3 : ℝ) / 5 + 4 / 1000000) :=
            mul_le_mul_of_nonneg_left hD2_le hH_pos.le
        _ = (m : ℝ) ^ ((4 : ℝ) / 5 + 4 / 1000000) := by
            dsimp only [H]; rw [← Real.rpow_add hm_pos]; congr 1; norm_num
    rw [Real.rpow_one] at hD2_ev
    linarith
  set A0 : ℝ := 6 * Δ / H ^ ((1 : ℝ) / 3)
  set A1 : ℝ := Δ ^ ((4 : ℝ) / 3) / (5 * H ^ ((1 : ℝ) / 3))
  set A2 : ℕ := ⌊D / (H * U)⌋₊
  have hA2_le : (A2 : ℝ) ≤ Δ / U := by
    have hrew : D / (H * U) = Δ / U := by dsimp only [Δ]; ring
    rw [← hrew]
    exact Nat.floor_le (by positivity)
  let DaFin : ℕ → Finset ℕ := fun a =>
    (Finset.Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter (fun d => d + a ≤ ⌊2 * D⌋₊ ∧ Hit m d ∧ Hit m (d + a))
  have hncard_eq : ∀ a : ℕ,
      (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊H⌋₊ ∧ d ^ 2 ∣ n) ∧
        (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊H⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) =
      ((DaFin a).card : ℝ) := by
    intro a
    congr 1
    rw [← Set.ncard_coe_finset (DaFin a)]
    congr 1; ext d
    dsimp only [DaFin]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    simp only [Set.mem_ofPred_eq, Hit, H]
    tauto
  have hDa_mem : ∀ a d, d ∈ DaFin a → D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a) := by
    intro a d hd
    have h1 := Finset.mem_filter.mp hd
    have hI := Finset.mem_Icc.mp h1.1
    refine ⟨(Nat.le_ceil D).trans (by exact_mod_cast hI.1), ?_, h1.2.2.1, h1.2.2.2⟩
    exact (by exact_mod_cast h1.2.1 : ((d + a : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hgoal_rw :
      ∑ a ∈ Finset.Icc 1 A2,
        (Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊H⌋₊ ∧ d ^ 2 ∣ n) ∧
          (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊H⌋₊ ∧ (d + a) ^ 2 ∣ n)} : ℝ) =
      ∑ a ∈ Finset.Icc 1 A2, ((DaFin a).card : ℝ) :=
    Finset.sum_congr rfl fun a _ => hncard_eq a
  rw [hgoal_rw]
  set I : Finset ℕ := Finset.Icc 1 A2
  set S1 : Finset ℕ := I.filter (fun a : ℕ => (a : ℝ) ≤ A0)
  set S2 : Finset ℕ := I.filter (fun a : ℕ => A0 < (a : ℝ) ∧ (a : ℝ) < A1)
  set S3 : Finset ℕ := I.filter (fun a : ℕ => A1 ≤ (a : ℝ))
  have hI_sub : I ⊆ (S1 ∪ S2) ∪ S3 := by
    intro a ha
    by_cases h1 : (a : ℝ) ≤ A0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩))
    · by_cases h2 : (a : ℝ) < A1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ha, lt_of_not_ge h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, not_lt.mp h2⟩)
  have hsum_union_le : ∀ A B : Finset ℕ,
      ∑ a ∈ A ∪ B, ((DaFin a).card : ℝ) ≤
        ∑ a ∈ A, ((DaFin a).card : ℝ) + ∑ a ∈ B, ((DaFin a).card : ℝ) := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun a => ((DaFin a).card : ℝ))
    have hnn : 0 ≤ ∑ a ∈ A ∩ B, ((DaFin a).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hsum_split : ∑ a ∈ I, ((DaFin a).card : ℝ) ≤
      ∑ a ∈ S1, ((DaFin a).card : ℝ) + ∑ a ∈ S2, ((DaFin a).card : ℝ) +
      ∑ a ∈ S3, ((DaFin a).card : ℝ) := by
    have h1 : ∑ a ∈ I, ((DaFin a).card : ℝ) ≤ ∑ a ∈ (S1 ∪ S2) ∪ S3, ((DaFin a).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ => Nat.cast_nonneg _
    have h2 := hsum_union_le (S1 ∪ S2) S3
    have h3 := hsum_union_le S1 S2
    linarith
  have hS1_bound : ∑ a ∈ S1, ((DaFin a).card : ℝ) ≤ (2 : ℝ) / 3 * Tgt :=
    interval1_sum_bound hm1 hD_pos hΔ_hi hΔ_big hD2_lt hT1a hT1b
      (fun a ha => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩)
      hDa_mem
  have hS2_zero : ∑ a ∈ S2, ((DaFin a).card : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have hf := Finset.mem_filter.mp ha
    have hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5) :=
      lt_of_lt_of_le (by norm_num : (40 : ℝ) < 25000) hΔ_big
    have hemp := interval2_Da_empty hm1 hD_pos hΔ40 hf.2.1 hf.2.2 (hDa_mem a)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hS3_card : (S3.card : ℝ) ≤ Δ / U := by
    have hc : S3.card ≤ A2 := by
      have h1 : S3.card ≤ I.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : I.card = A2 := by simp [I]
      omega
    exact (by exact_mod_cast hc : (S3.card : ℝ) ≤ (A2 : ℝ)).trans hA2_le
  have hS3_bound : ∑ a ∈ S3, ((DaFin a).card : ℝ) ≤ (4 : ℝ) / 3 * Tgt :=
    interval3_sum_bound hm1 hD_pos hΔ_lo hΔ_hi hΔ_big hDom_ev hHi4_ev hT3a hT3b hT3c hT3d
      hS3_card
      (fun a ha => ⟨(Finset.mem_filter.mp ha).2,
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2 : (a : ℝ) ≤ (A2 : ℝ)).trans hA2_le⟩)
      hDa_mem
  linarith

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.solution_proof

