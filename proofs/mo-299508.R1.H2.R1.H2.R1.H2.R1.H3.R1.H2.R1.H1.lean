import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1
-- (Roth-Pandey monomial parametrization and fiber bound <= 2 in the critical regime):
--   (1) Filaseta-Trifonov 4-point identity S_{a,b} forbids gaps 1 <= b < a and a < b < 2*a on D_a,
--       and forces b >= Delta^(5/3) / (6 * a^(1/3)) whenever b >= 2*a.
--   (2) Roth's identity R_a(d) = m * a^3 / (d^2 * (d + a)^2) maps each d in D_a to
--       r = round(R_a(d)) in [R_min, R_max] with fiber span <= 1280 * Delta^4 / a^3 < Delta^(5/3) / (6 * a^(1/3)),
--       forcing every r-fiber of D_a to have cardinality <= 2.
--   (3) Pure algebraic linearization of q = q0 - q1 around Q(m, a, r) = 2 * m^(1/4) * a^(-5/4) * r^(3/4)
--       yields k = q - floor(Q) in [-K_max, K_max] and |psi(m, a, r, k) - d| <= m^(-1/20).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open Filter Real Finset
open scoped Topology
open OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

private def Hit (m d : ℕ) : Prop :=
  ∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n

private lemma pow_fifth_eq {m : ℕ} (_hm : 1 ≤ m) :
    ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (m : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

private lemma pow_le_rpow_of_le {x b e : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ b ^ e) : x ^ n ≤ b ^ (e * (n : ℝ)) := by
  calc x ^ n ≤ (b ^ e) ^ n := pow_le_pow_left₀ hx h n
    _ = b ^ (e * (n : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb]

private lemma rpow_le_pow_of_le {x b e : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (h : b ^ e ≤ x) : b ^ (e * (n : ℝ)) ≤ x ^ n := by
  calc b ^ (e * (n : ℝ)) = (b ^ e) ^ n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    _ ≤ x ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hb _) h n

private lemma pow_le_rpow_eq {x b e e' : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ b ^ e) (heq : e * (n : ℝ) = e') : x ^ n ≤ b ^ e' := by
  rw [← heq]; exact pow_le_rpow_of_le hx hb h

private lemma rpow_le_pow_eq {x b e e' : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (h : b ^ e ≤ x) (heq : e * (n : ℝ) = e') : b ^ e' ≤ x ^ n := by
  rw [← heq]; exact rpow_le_pow_of_le hb h

private lemma rpow_le_rpow_eq {x b e p e' : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : x ≤ b ^ e) (heq : e * p = e') : x ^ p ≤ b ^ e' := by
  calc x ^ p ≤ (b ^ e) ^ p := Real.rpow_le_rpow hx h hp
    _ = b ^ (e * p) := (Real.rpow_mul hb e p).symm
    _ = b ^ e' := by rw [heq]

private lemma rpow_eq_le_rpow {x b e p e' : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : b ^ e ≤ x) (heq : e * p = e') : b ^ e' ≤ x ^ p := by
  calc b ^ e' = b ^ (e * p) := by rw [heq]
    _ = (b ^ e) ^ p := Real.rpow_mul hb e p
    _ ≤ x ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hb _) h hp

private lemma eventually_rpow_le_mul_rpow {p q c : ℝ} (hpq : p < q) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ p ≤ c * (m : ℝ) ^ q := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (q - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), h1.eventually (eventually_ge_atTop (1 / c))] with m hm hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul : (m : ℝ) ^ p * (m : ℝ) ^ (q - p) = (m : ℝ) ^ q := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel]
  have h2 : (m : ℝ) ^ p * (1 / c) ≤ (m : ℝ) ^ p * (m : ℝ) ^ (q - p) :=
    mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hm_pos.le _)
  rw [hmul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hlhs : c * ((m : ℝ) ^ p * (1 / c)) = (m : ℝ) ^ p := by field_simp [hc.ne']
  linarith

private lemma hit_approx {m d : ℕ} {D : ℝ} (hD_pos : 0 < D) (hd_ge : D ≤ (d : ℝ))
    (hhit : Hit m d) :
    ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ∧
      (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ) := by
  rcases hhit with ⟨n, hlo, hhi, q, rfl⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  refine ⟨q, ?_, ?_⟩
  · have hlo_r : (m : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * (q : ℝ) := by exact_mod_cast hlo
    have hdiv : (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (pow_pos hd_pos 2)]; linarith
    linarith
  · have hhi_r : (d : ℝ) ^ (2 : ℕ) * (q : ℝ) ≤ (m : ℝ) + (⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) := by
      exact_mod_cast hhi
    have hfl : (⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hsub : (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤
        (m : ℝ) ^ ((1 : ℝ) / 5) / (d : ℝ) ^ (2 : ℕ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hd_pos 2)]; linarith
    have hsq : D ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hD_pos.le hd_ge 2
    exact hsub.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (pow_pos hD_pos 2) hsq)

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
  have hE_eq := neg_Sab_identity m d0 a b hd0_pos.ne' (by linarith) (by linarith) (by linarith)
  have hden_pos : 0 < d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by positivity
  have hfac_pos : 0 < (a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0)) := by positivity
  have hE_abs : |E| = m * a * b * |b - a| * (b + a) *
      ((a + b + 2 * d0) * ((a + d0) * (b + d0) + d0 * (a + b + d0))) /
      (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2) := by
    dsimp only [E]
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
    have h1 := mul_le_mul (show D ≤ a + d0 by linarith) (show D ≤ b + d0 by linarith) hD_pos.le (by linarith)
    have h2 := mul_le_mul hd0_ge (show D ≤ a + b + d0 by linarith) hD_pos.le hd0_pos.le
    linarith
  have hquad_le : (a + d0) * (b + d0) + d0 * (a + b + d0) ≤ 8 * D ^ 2 := by
    have h1 := mul_le_mul (show a + d0 ≤ 2 * D by linarith) (show b + d0 ≤ 2 * D by linarith) (by linarith) (by positivity)
    have h2 := mul_le_mul hd0_le (show a + b + d0 ≤ 2 * D by linarith) (by linarith) (by positivity)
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
    have := mul_le_mul h12 h34 (by positivity) (by positivity); linarith
  have hden_le : d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 256 * D ^ 8 := by
    have h1 : d0 ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ hd0_pos.le hd0_le 2; linarith
    have h2 : (d0 + a) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hda_le 2; linarith
    have h3 : (d0 + b) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hdb_le 2; linarith
    have h4 : (d0 + a + b) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hd3_le 2; linarith
    have h12 : d0 ^ 2 * (d0 + a) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have h34 : (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
    have := mul_le_mul h12 h34 (by positivity) (by positivity); linarith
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
  have hMε_eq : H / D ^ (2 : ℕ) = Mε := by dsimp only [Mε, Δ]; field_simp [hH_pos.ne', hD_pos.ne']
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
      _ ≤ |(b : ℝ) - (a : ℝ)| * Mε + ((b : ℝ) + (a : ℝ)) * Mε := by gcongr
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
        (show (b : ℝ) ≤ (b : ℝ) + (a : ℝ) by linarith) hb_rpos.le (by linarith); linarith
    have h2 : (a : ℝ) * (b : ℝ) ^ 3 / 2 ≤ (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) := by
      rw [habs_ba]; have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (a : ℝ) * (b : ℝ)); linarith
    have h3 : (a : ℝ) * (b : ℝ) ^ 3 / (128 * Δ ^ 5) ≤
        (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) / (64 * Δ ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 128 * Δ ^ 5); linarith
    exact h3.trans hE_lo
  have hE_hi' : |E| ≤ 64 * (a : ℝ) * (b : ℝ) ^ 3 / Δ ^ 5 := by
    have h1 : |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 2 * (b : ℝ) ^ 2 := by
      rw [habs_ba]
      have := mul_le_mul (show (b : ℝ) - (a : ℝ) ≤ (b : ℝ) by linarith)
        (show (b : ℝ) + (a : ℝ) ≤ 2 * (b : ℝ) by linarith) (by linarith) hb_rpos.le; linarith
    have h2 : 32 * (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 64 * (a : ℝ) * (b : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * (a : ℝ) * (b : ℝ)); linarith
    exact hE_hi.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have herr_lt : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) < |E| := by
    have h1 : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) < (a : ℝ) * (b : ℝ) ^ 3 / (128 * Δ ^ 5) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hdom (by positivity : 0 < (b : ℝ) * Δ ^ 2); linarith
    exact lt_of_lt_of_le h1 hE_lo'
  have hNz_ne : Nz ≠ 0 := by intro h0; rw [h0, Int.cast_zero, zero_sub, abs_neg] at hNz; linarith
  have hNz_ge1 : (1 : ℝ) ≤ |(Nz : ℝ)| := by exact_mod_cast (Int.one_le_abs hNz_ne)
  have herr_le_half : 2 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) ≤ (1 : ℝ) / 2 := by
    have hb_le_D : (b : ℝ) ≤ H * Δ := by
      have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (b : ℝ) ≤ 2 * (H * Δ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hΔ4 (by positivity : 0 ≤ H * Δ)
    nlinarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ |E| := by linarith [abs_sub_abs_le_abs_sub (Nz : ℝ) E]
  have hcube : Δ ^ (5 : ℕ) / (128 * (a : ℝ)) ≤ (b : ℝ) ^ (3 : ℕ) := by
    have hcomb := hE_ge_half.trans hE_hi'
    rw [le_div_iff₀ (pow_pos hΔ_pos 5)] at hcomb; rw [div_le_iff₀ (by positivity)]; linarith
  set step : ℝ := Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3))
  have hstep_cube : step ^ (3 : ℕ) ≤ (b : ℝ) ^ (3 : ℕ) := by
    have h1 : step ^ (3 : ℕ) = Δ ^ (5 : ℕ) / (216 * (a : ℝ)) := by
      dsimp only [step]; rw [div_pow, mul_pow]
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

private lemma Da_no_ne_a_gap {m a d0 d1 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ8 : 8 ≤ D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (hd0_ge : D ≤ (d0 : ℝ)) (hd1a_le : ((d1 + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d0) (hh1 : Hit m (d0 + a)) (hh2 : Hit m d1) (hh3 : Hit m (d1 + a))
    (h01 : d0 < d1) (hne : d1 ≠ d0 + a) (hlt : d1 < d0 + 2 * a)
    (ha_lo : 512 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) < (a : ℝ) ^ (2 : ℕ))
    (ha_hi : 512 * (a : ℝ) ^ (4 : ℕ) < (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ)) :
    False := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  set b : ℕ := d1 - d0
  have hb_pos : 1 ≤ b := by omega
  have hb_ne_a : b ≠ a := by omega
  have hb_lt_2a : b < 2 * a := by omega
  have ha_ge1 : 1 ≤ a := by omega
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_ge1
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
  have hba_ge : (a : ℝ) / 2 ≤ (b : ℝ) * |(b : ℝ) - (a : ℝ)| := by
    rcases lt_or_gt_of_ne hb_ne_a with hlt_a | hgt_a
    · have ha_ge2 : 2 ≤ a := by omega
      have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      have h2 : (b : ℝ) ≤ (a : ℝ) - 1 := by
        have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
        linarith
      have h3 : 0 ≤ ((b : ℝ) - 1) * ((a : ℝ) - 1 - (b : ℝ)) := mul_nonneg (by linarith) (by linarith)
      have h4 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · have hb_ge : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hgt_a.le
      have hdiff_ge : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
        linarith
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  have hE_lo' : (a : ℝ) ^ 3 / (128 * Δ ^ 5) ≤ |E| := by
    have h1 : (a : ℝ) ^ 3 / 2 ≤ (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) := by
      have h2 := mul_le_mul hba_ge (show (a : ℝ) ≤ (b : ℝ) + (a : ℝ) by linarith) ha_rpos.le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 ha_rpos.le
      linarith
    have h4 : (a : ℝ) ^ 3 / (128 * Δ ^ 5) ≤
        (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) / (64 * Δ ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 128 * Δ ^ 5); linarith
    exact h4.trans hE_lo
  have hE_hi' : |E| ≤ 256 * (a : ℝ) ^ 4 / Δ ^ 5 := by
    have hb_le : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb_lt_2a.le
    have habs_le : |(b : ℝ) - (a : ℝ)| ≤ (a : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hbp_le : (b : ℝ) + (a : ℝ) ≤ 3 * (a : ℝ) := by linarith
    have h1 : (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 6 * (a : ℝ) ^ 4 := by
      have h12 : (a : ℝ) * (b : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by nlinarith
      have h34 : |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 3 * (a : ℝ) ^ 2 := by
        have := mul_le_mul habs_le hbp_le (by positivity) ha_rpos.le; linarith
      have := mul_le_mul h12 h34 (by positivity) (by positivity); linarith
    have h2 : 32 * (a : ℝ) * (b : ℝ) * |(b : ℝ) - (a : ℝ)| * ((b : ℝ) + (a : ℝ)) ≤ 256 * (a : ℝ) ^ 4 := by
      linarith [show 0 ≤ (a : ℝ) ^ 4 by positivity]
    exact hE_hi.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have hmax_le : max (a : ℝ) (b : ℝ) ≤ 2 * (a : ℝ) :=
    max_le (by linarith) (by exact_mod_cast hb_lt_2a.le)
  have hNz' : |(Nz : ℝ) - E| ≤ 4 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) :=
    hNz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have herr_lt : 4 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) < |E| := by
    have h1 : 4 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) < (a : ℝ) ^ 3 / (128 * Δ ^ 5) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : 512 * Δ ^ (3 : ℕ) < H * (a : ℝ) ^ (2 : ℕ) := by
        have := (div_lt_iff₀ hH_pos).mp ha_lo; linarith
      have hmul := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (a : ℝ) * Δ ^ 2); linarith
    exact lt_of_lt_of_le h1 hE_lo'
  have hNz_ne : Nz ≠ 0 := by intro h0; rw [h0, Int.cast_zero, zero_sub, abs_neg] at hNz'; linarith
  have hNz_ge1 : (1 : ℝ) ≤ |(Nz : ℝ)| := by exact_mod_cast (Int.one_le_abs hNz_ne)
  have herr_le_half : 4 * (a : ℝ) / (H * Δ ^ (2 : ℕ)) ≤ (1 : ℝ) / 2 := by
    have ha_le_D : (a : ℝ) ≤ H * Δ := by
      have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hΔ8 (by positivity : 0 ≤ H * Δ)
    nlinarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ |E| := by linarith [abs_sub_abs_le_abs_sub (Nz : ℝ) E]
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
    have h10 : 10 / Δ = 10 * D * Mε := by dsimp only [Δ, Mε]; field_simp [hH_pos.ne', hD_pos.ne']
    rw [h10, abs_le]
    constructor <;> nlinarith
  have h10_lt : 10 / Δ < (1 : ℝ) / 4 := by rw [div_lt_iff₀ hΔ_pos]; linarith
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

private lemma fiber_span_le {m a d0 d1 : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_pos : 1 ≤ a) (hd0_ge : D ≤ (d0 : ℝ)) (hd01 : d0 ≤ d1)
    (hd1a_le : ((d1 + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d0) (hh1 : Hit m (d0 + a)) (hh2 : Hit m d1) (hh3 : Hit m (d1 + a))
    (hsame : ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ =
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊) :
    ((d1 - d0 : ℕ) : ℝ) ≤ 1280 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hd0a_le : ((d0 + a : ℕ) : ℝ) ≤ 2 * D :=
    (by exact_mod_cast (by omega : d0 + a ≤ d1 + a) : ((d0 + a : ℕ) : ℝ) ≤ ((d1 + a : ℕ) : ℝ)).trans hd1a_le
  have hd1_ge : D ≤ (d1 : ℝ) := hd0_ge.trans (by exact_mod_cast hd01)
  set R0 := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  set R1 := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  have happrox0 : |R0 - (⌊R0 + (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 / Δ :=
    raStar_approx hm hD_pos hΔ40 hd0_ge hd0a_le hh0 hh1
  have happrox1 : |R1 - (⌊R1 + (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 / Δ :=
    raStar_approx hm hD_pos hΔ40 hd1_ge hd1a_le hh2 hh3
  have hdiff_le : R0 - R1 ≤ 20 / Δ := by
    have h1 : |R0 - R1| ≤ 20 / Δ := by
      have htri := abs_sub_le R0 (⌊R0 + (1 : ℝ) / 2⌋₊ : ℝ) R1
      have hsym : |(⌊R0 + (1 : ℝ) / 2⌋₊ : ℝ) - R1| = |R1 - (⌊R1 + (1 : ℝ) / 2⌋₊ : ℝ)| := by
        rw [hsame, abs_sub_comm]
      rw [hsym] at htri
      have h20 : 10 / Δ + 10 / Δ = 20 / Δ := by ring
      linarith
    exact (le_abs_self _).trans h1
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := lt_of_lt_of_le hD_pos hd0_ge
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := lt_of_lt_of_le hD_pos hd1_ge
  have hd0a_le' : (d0 : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hd0a_le; exact hd0a_le
  have hd1a_le' : (d1 : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hd1a_le; exact hd1a_le
  have hd0_le : (d0 : ℝ) ≤ 2 * D := by linarith
  have hd1_le : (d1 : ℝ) ≤ 2 * D := by linarith
  have hdiff_eq : R0 - R1 = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) *
      (((d1 : ℝ) - (d0 : ℝ)) * ((d1 : ℝ) + (d0 : ℝ) + (a : ℝ)) *
        ((d1 : ℝ) * ((d1 : ℝ) + (a : ℝ)) + (d0 : ℝ) * ((d0 : ℝ) + (a : ℝ)))) /
      ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ) *
        ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) := by
    dsimp only [R0, R1]
    field_simp [hd0_pos.ne', hd1_pos.ne', (show (d0 : ℝ) + (a : ℝ) ≠ 0 by linarith),
      (show (d1 : ℝ) + (a : ℝ) ≠ 0 by linarith)]
    ring
  have hnum_ge : 4 * D ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) ≤
      ((d1 : ℝ) - (d0 : ℝ)) * ((d1 : ℝ) + (d0 : ℝ) + (a : ℝ)) *
        ((d1 : ℝ) * ((d1 : ℝ) + (a : ℝ)) + (d0 : ℝ) * ((d0 : ℝ) + (a : ℝ))) := by
    have h1 : 2 * D ≤ (d1 : ℝ) + (d0 : ℝ) + (a : ℝ) := by linarith
    have h2 : 2 * D ^ (2 : ℕ) ≤ (d1 : ℝ) * ((d1 : ℝ) + (a : ℝ)) + (d0 : ℝ) * ((d0 : ℝ) + (a : ℝ)) := by
      have ha1 := mul_le_mul hd1_ge (show D ≤ (d1 : ℝ) + (a : ℝ) by linarith) hD_pos.le hd1_pos.le
      have ha0 := mul_le_mul hd0_ge (show D ≤ (d0 : ℝ) + (a : ℝ) by linarith) hD_pos.le hd0_pos.le
      linarith
    have h3 : 4 * D ^ (3 : ℕ) ≤ ((d1 : ℝ) + (d0 : ℝ) + (a : ℝ)) *
        ((d1 : ℝ) * ((d1 : ℝ) + (a : ℝ)) + (d0 : ℝ) * ((d0 : ℝ) + (a : ℝ))) := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have hsub_nn : 0 ≤ (d1 : ℝ) - (d0 : ℝ) := by
      have : (d0 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd01
      linarith
    have := mul_le_mul_of_nonneg_left h3 hsub_nn
    linarith
  have hden_le : (d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ) *
      ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ≤ 256 * D ^ (8 : ℕ) := by
    have h1 : (d0 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ hd0_pos.le hd0_le 2; linarith
    have h2 : ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hd0a_le' 2; linarith
    have h3 : (d1 : ℝ) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ hd1_pos.le hd1_le 2; linarith
    have h4 : ((d1 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hd1a_le' 2; linarith
    have h12 : (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have h34 : (d1 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
    have := mul_le_mul h12 h34 (by positivity) (by positivity); linarith
  have hdiff_ge : (a : ℝ) ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) / (64 * Δ ^ (5 : ℕ)) ≤ R0 - R1 := by
    rw [hdiff_eq]
    have hmD5 : (m : ℝ) / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
      have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
      have hD_eq : D = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
      rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
    have hden_pos : 0 < (d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ) *
        ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) := by positivity
    have hstep : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (4 * D ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ))) / (256 * D ^ (8 : ℕ)) ≤
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) *
          (((d1 : ℝ) - (d0 : ℝ)) * ((d1 : ℝ) + (d0 : ℝ) + (a : ℝ)) *
            ((d1 : ℝ) * ((d1 : ℝ) + (a : ℝ)) + (d0 : ℝ) * ((d0 : ℝ) + (a : ℝ)))) /
          ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ) *
            ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ))) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hsub_nn : 0 ≤ (d1 : ℝ) - (d0 : ℝ) := by
        have : (d0 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd01
        linarith
      have h1 := mul_le_mul_of_nonneg_left hden_le
        (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (4 * D ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ))))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum_ge (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))
        (by positivity : 0 ≤ 256 * D ^ (8 : ℕ))
      linarith
    have hlhs : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (4 * D ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ))) / (256 * D ^ (8 : ℕ)) =
        (a : ℝ) ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) / (64 * Δ ^ (5 : ℕ)) := by
      have : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (4 * D ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ))) / (256 * D ^ (8 : ℕ)) =
          ((m : ℝ) / D ^ (5 : ℕ)) * ((a : ℝ) ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) / 64) := by
        field_simp [hD_pos.ne']; ring
      rw [this, hmD5]; ring
    linarith
  have hcomb : (a : ℝ) ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) / (64 * Δ ^ (5 : ℕ)) ≤ 20 / Δ :=
    hdiff_ge.trans hdiff_le
  rw [Nat.cast_sub hd01, le_div_iff₀ (pow_pos ha_rpos 3)]
  rw [div_le_div_iff₀ (by positivity) hΔ_pos] at hcomb
  have : (a : ℝ) ^ (3 : ℕ) * ((d1 : ℝ) - (d0 : ℝ)) * Δ ≤ 1280 * Δ ^ (4 : ℕ) * Δ := by linarith
  have hmul := le_of_mul_le_mul_right this hΔ_pos
  linarith

private lemma Q_eq_two_r_u0 {m a r : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) =
      2 * (r : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) / (a : ℝ) ^ (2 : ℕ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [Real.div_rpow (by positivity) hr_pos.le, Real.mul_rpow hm_pos.le (by positivity)]
  have ha3 : ((a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = (a : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; norm_num
  rw [ha3]
  have ha_comb : (a : ℝ) ^ ((3 : ℝ) / 4) / (a : ℝ) ^ (2 : ℕ) = (a : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_sub ha_pos]; congr 1; norm_num
  have hr_comb : (r : ℝ) / (r : ℝ) ^ ((1 : ℝ) / 4) = (r : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 - (1 : ℝ) / 4 by norm_num, Real.rpow_sub hr_pos, Real.rpow_one]
  rw [← ha_comb, ← hr_comb]
  ring

private lemma u0_ratio_bounds {m a d r : ℕ} {D : ℝ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (ha_pos : 1 ≤ a) (hr_pos : 1 ≤ r)
    (hd_ge : D ≤ (d : ℝ)) (hda_le : ((d + a : ℕ) : ℝ) ≤ 2 * D) (ha_le_D4 : (a : ℝ) ≤ D / 4)
    (hr_approx : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤
      10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)))
    (hsmall_eps : 10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ))) :
    let u : ℝ := (d : ℝ) + (a : ℝ) / 2
    let u0 : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)
    let δ : ℝ := 160 * D ^ (4 : ℕ) / ((D / (m : ℝ) ^ ((1 : ℝ) / 5)) * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
      (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ))
    |u / u0 - 1| ≤ δ ∧ u ^ (2 : ℕ) / 2 ≤ u0 ^ (2 : ℕ) ∧ u0 ^ (2 : ℕ) ≤ 2 * u ^ (2 : ℕ) := by
  intro u u0 δ
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  have hda_le' : (d : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hda_le; exact hda_le
  have hd_le : (d : ℝ) ≤ 2 * D := by linarith
  have hu_ge : D ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hD_pos hu_ge
  have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
  have hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) := by
    dsimp only [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hu2_sub : u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4 = (d : ℝ) * ((d : ℝ) + (a : ℝ)) := by
    dsimp only [u]; ring
  have hu2_sub_ge : (3 : ℝ) / 4 * u ^ (2 : ℕ) ≤ u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4 := by
    have : (a : ℝ) ≤ u / 4 := by linarith
    nlinarith
  have hu2_sub_pos : 0 < u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4 := by nlinarith [sq_pos_of_pos hu_pos]
  set Rad : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  have hRad_ge : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (16 * D ^ (4 : ℕ)) ≤ Rad := by
    dsimp only [Rad]
    have h1 : (d : ℝ) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ hd_pos.le hd_le 2; linarith
    have h2 : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hda_le' 2; linarith
    have hden : (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hRad_pos : 0 < Rad := lt_of_lt_of_le (by positivity) hRad_ge
  have hratio_sq : ((u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ)) ^ (2 : ℕ) = (r : ℝ) / Rad := by
    rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, hu0_pow4, hu2_sub]
    dsimp only [Rad]
    field_simp [hd_pos.ne', (show (d : ℝ) + (a : ℝ) ≠ 0 by linarith), hr_rpos.ne', hm_pos.ne', ha_rpos.ne']
  have hratio_diff : |(u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ) - 1| ≤
      160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) := by
    set X := (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ)
    have hX_pos : 0 < X := div_pos hu2_sub_pos (sq_pos_of_pos hu0_pos)
    have hfac : |X - 1| ≤ |X ^ 2 - 1| := by
      have h1 : X ^ 2 - 1 = (X - 1) * (X + 1) := by ring
      rw [h1, abs_mul, abs_of_pos (by linarith : 0 < X + 1)]
      nlinarith [abs_nonneg (X - 1)]
    have hX2 : |X ^ 2 - 1| = |(r : ℝ) - Rad| / Rad := by
      rw [hratio_sq, show (r : ℝ) / Rad - 1 = ((r : ℝ) - Rad) / Rad by field_simp [hRad_pos.ne'],
        abs_div, abs_of_pos hRad_pos]
    have hr_app' : |(r : ℝ) - Rad| ≤ 10 / Δ := by rw [abs_sub_comm]; exact hr_approx
    have h1 : |(r : ℝ) - Rad| / Rad ≤ (10 / Δ) / ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (16 * D ^ (4 : ℕ))) :=
      div_le_div₀ (by positivity) hr_app' (by positivity) hRad_ge
    have h2 : (10 / Δ) / ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (16 * D ^ (4 : ℕ))) =
        160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) := by
      field_simp [hΔ_pos.ne', hm_pos.ne', ha_rpos.ne', hD_pos.ne']; ring
    exact hfac.trans (hX2 ▸ (h1.trans h2.le))
  have hδ_lt : 160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ≤ 1 / 2 := by
    have h1 : 10 / Δ ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)) := hsmall_eps
    rw [div_le_div_iff₀ hΔ_pos (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsq : |u ^ (2 : ℕ) / u0 ^ (2 : ℕ) - 1| ≤ δ := by
      have hrew : u ^ (2 : ℕ) / u0 ^ (2 : ℕ) - 1 =
          ((u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ) - 1) +
            (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ)) := by field_simp [hu0_pos.ne']; ring
      rw [hrew]
      have htri := abs_add_le ((u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ) - 1)
        ((a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ)))
      rw [abs_of_pos (by positivity : 0 < (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ)))] at htri
      dsimp only [δ, Δ, H]; linarith
    have hfac : |u / u0 - 1| ≤ |(u / u0) ^ (2 : ℕ) - 1| := by
      have h1 : (u / u0) ^ (2 : ℕ) - 1 = (u / u0 - 1) * (u / u0 + 1) := by ring
      have hpos_uu0 : 0 < u / u0 := div_pos hu_pos hu0_pos
      rw [h1, abs_mul, abs_of_pos (by linarith : 0 < u / u0 + 1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    rw [div_pow] at hfac
    exact hfac.trans hsq
  · have hX_hi : (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ) ≤ 3 / 2 := by
      linarith [(abs_le.mp hratio_diff).2]
    rw [div_le_iff₀ (sq_pos_of_pos hu0_pos)] at hX_hi
    linarith [hu2_sub_ge, hX_hi]
  · have hX_lo : (1 : ℝ) / 2 ≤ (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) / u0 ^ (2 : ℕ) := by
      linarith [(abs_le.mp hratio_diff).1]
    rw [le_div_iff₀ (sq_pos_of_pos hu0_pos)] at hX_lo
    linarith [hX_lo, sq_nonneg (a : ℝ)]

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ (2 : ℕ) ≤ y ^ (2 : ℕ)) :
    x ≤ y := by
  nlinarith

private lemma corr_a_bound_aux {u u0 a D : ℝ}
    (hD_pos : 0 < D) (ha_pos : 0 < a) (hu_ge : D ≤ u) (hu0_pos : 0 < u0)
    (ha_le_D4 : a ≤ D / 4) (hu0_sq_hi : u0 ^ (2 : ℕ) ≤ 2 * u ^ (2 : ℕ)) :
    |u0 ^ (3 : ℕ) * u / (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) - u0 ^ (3 : ℕ) / u ^ (3 : ℕ)| ≤
      4 * a ^ (2 : ℕ) / D ^ (2 : ℕ) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hD_pos hu_ge
  have ha_le_u4 : a ≤ u / 4 := by linarith
  have hu2_sub_ge : (3 : ℝ) / 4 * u ^ (2 : ℕ) ≤ u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4 := by nlinarith
  have hu2_sub_pos : 0 < u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4 := by nlinarith [sq_pos_of_pos hu_pos]
  have hu0u_sq_le2 : (u0 / u) ^ (2 : ℕ) ≤ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hu_pos)]; exact hu0_sq_hi
  have hu0u3_le3 : (u0 / u) ^ (3 : ℕ) ≤ 3 := by
    apply le_of_sq_le_sq_nonneg (by positivity) (by norm_num)
    rw [show ((u0 / u) ^ (3 : ℕ)) ^ (2 : ℕ) = ((u0 / u) ^ (2 : ℕ)) ^ (3 : ℕ) by ring]
    have := pow_le_pow_left₀ (sq_nonneg _) hu0u_sq_le2 3; linarith
  have hrew : u0 ^ (3 : ℕ) * u / (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) - u0 ^ (3 : ℕ) / u ^ (3 : ℕ) =
      (u0 / u) ^ (3 : ℕ) *
        ((a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2 - a ^ (4 : ℕ) / 16) / (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ)) := by
    have hne1 : u ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hu_pos.ne'
    have hne2 : (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hu2_sub_pos.ne'
    rw [div_pow, div_sub_div _ _ hne2 hne1, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hne2 hne1) (mul_ne_zero hne1 hne2)]
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < (u0 / u) ^ (3 : ℕ))]
  have hnum_nn : 0 ≤ a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2 - a ^ (4 : ℕ) / 16 := by
    have : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha_pos.le (by linarith) 2
    nlinarith [sq_nonneg a]
  rw [abs_of_nonneg (div_nonneg hnum_nn (sq_nonneg _))]
  have hfrac_le : (a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2 - a ^ (4 : ℕ) / 16) /
      (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) ≤ a ^ (2 : ℕ) / D ^ (2 : ℕ) := by
    have hden_ge : (9 : ℝ) / 16 * u ^ (4 : ℕ) ≤ (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ (by positivity) hu2_sub_ge 2; linarith
    have h1 : (a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2 - a ^ (4 : ℕ) / 16) /
        (u ^ (2 : ℕ) - a ^ (2 : ℕ) / 4) ^ (2 : ℕ) ≤
        (a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2) / ((9 : ℝ) / 16 * u ^ (4 : ℕ)) :=
      div_le_div₀ (by positivity) (by linarith [pow_nonneg ha_pos.le 4]) (by positivity) hden_ge
    have h2 : (a ^ (2 : ℕ) * u ^ (2 : ℕ) / 2) / ((9 : ℝ) / 16 * u ^ (4 : ℕ)) =
        (8 : ℝ) / 9 * (a ^ (2 : ℕ) / u ^ (2 : ℕ)) := by field_simp [hu_pos.ne']; ring
    have h3 : a ^ (2 : ℕ) / u ^ (2 : ℕ) ≤ a ^ (2 : ℕ) / D ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hD_pos) (pow_le_pow_left₀ hD_pos.le hu_ge 2)
    have h4 : 0 ≤ a ^ (2 : ℕ) / u ^ (2 : ℕ) := by positivity
    linarith
  have := mul_le_mul hu0u3_le3 hfrac_le (div_nonneg hnum_nn (sq_nonneg _)) (by norm_num)
  have : 0 ≤ a ^ (2 : ℕ) / D ^ (2 : ℕ) := by positivity
  have : 4 * a ^ (2 : ℕ) / D ^ (2 : ℕ) = 4 * (a ^ (2 : ℕ) / D ^ (2 : ℕ)) := by ring
  linarith

private lemma psi_linearization_real {u u0 a D r Q qdiff fsubk corr_a eq_err δ H : ℝ}
    (ha_pos : 0 < a) (hr_pos : 0 < r) (hu_pos : 0 < u) (hu0_pos : 0 < u0) (hQ_pos : 0 < Q)
    (hu_ratio : |u / u0 - 1| ≤ δ) (hu0_sq_hi : u0 ^ (2 : ℕ) ≤ 2 * u ^ (2 : ℕ))
    (hu0_le_2u : u0 ≤ 2 * u) (hu0u3_le3 : (u0 / u) ^ (3 : ℕ) ≤ 3)
    (hQ_eq : Q = 2 * r * u0 / a ^ (2 : ℕ))
    (hq_diff : qdiff - Q = Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) + Q * corr_a + eq_err)
    (hfsubk : fsubk = Q - qdiff)
    (hcorr : |corr_a| ≤ 4 * a ^ (2 : ℕ) / D ^ (2 : ℕ))
    (heq : |eq_err| ≤ H / D ^ (2 : ℕ)) :
    |qdiff - Q| ≤ Q * (8 * δ + 4 * a ^ (2 : ℕ) / D ^ (2 : ℕ)) + H / D ^ (2 : ℕ) ∧
    |u0 + (a ^ (2 : ℕ) / (6 * r)) * fsubk - u| ≤
      8 * u0 * δ ^ (2 : ℕ) + 2 * u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ) +
      a ^ (2 : ℕ) / (6 * r) * (H / D ^ (2 : ℕ)) := by
  have hu0u_sq_le2 : (u0 / u) ^ (2 : ℕ) ≤ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hu_pos)]; exact hu0_sq_hi
  have hu0u_le2 : u0 / u ≤ 2 := (div_le_iff₀ hu_pos).mpr hu0_le_2u
  have hcubic_id : u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1 =
      -3 * ((u - u0) / u0) +
        (u - u0) ^ (2 : ℕ) * (3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ)) / (u ^ (3 : ℕ) * u0) := by
    field_simp [hu_pos.ne', hu0_pos.ne']; ring
  have hu_sub_le : |u - u0| ≤ u0 * δ := by
    have h1 : |u - u0| = u0 * |u / u0 - 1| := by
      rw [show u - u0 = u0 * (u / u0 - 1) by field_simp [hu0_pos.ne'], abs_mul, abs_of_pos hu0_pos]
    rw [h1]; exact mul_le_mul_of_nonneg_left hu_ratio hu0_pos.le
  constructor
  · rw [hq_diff]
    have hcub_bd : |u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1| ≤ 8 * δ := by
      have hfac : u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1 =
          -(u / u0 - 1) * ((u0 / u) ^ (3 : ℕ) + (u0 / u) ^ (2 : ℕ) + (u0 / u)) := by
        field_simp [hu_pos.ne', hu0_pos.ne']; ring
      rw [hfac, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (u0 / u) ^ (3 : ℕ) + (u0 / u) ^ (2 : ℕ) + (u0 / u))]
      have := mul_le_mul hu_ratio (show (u0 / u) ^ (3 : ℕ) + (u0 / u) ^ (2 : ℕ) + (u0 / u) ≤ 8 by linarith)
        (by positivity) ((abs_nonneg _).trans hu_ratio)
      linarith
    have ht1 := abs_add_le (Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) + Q * corr_a) eq_err
    have ht2 := abs_add_le (Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1)) (Q * corr_a)
    rw [abs_mul, abs_of_pos hQ_pos, abs_mul, abs_of_pos hQ_pos] at ht2
    have hm1 := mul_le_mul_of_nonneg_left hcub_bd hQ_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hcorr hQ_pos.le
    linarith
  · have hf1 : a ^ (2 : ℕ) / (6 * r) = u0 / (3 * Q) := by
      rw [hQ_eq]; field_simp [hr_pos.ne', hu0_pos.ne', ha_pos.ne']; ring
    have hpsi_rew : u0 + (a ^ (2 : ℕ) / (6 * r)) * fsubk - u =
        -((u - u0) ^ (2 : ℕ) * (3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ)) / (3 * u ^ (3 : ℕ))) -
          (u0 / 3) * corr_a - (a ^ (2 : ℕ) / (6 * r)) * eq_err := by
      rw [hfsubk, show Q - qdiff = -(Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) + Q * corr_a + eq_err) by
        linarith [hq_diff]]
      have hQ_cancel : (a ^ (2 : ℕ) / (6 * r)) * Q = u0 / 3 := by
        rw [hf1]; field_simp [hQ_pos.ne']
      have h1 : (a ^ (2 : ℕ) / (6 * r)) * (-(Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) + Q * corr_a + eq_err)) =
          -(u0 / 3) * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) - (u0 / 3) * corr_a -
            (a ^ (2 : ℕ) / (6 * r)) * eq_err := by
        linear_combination -(u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1 + corr_a) * hQ_cancel
      rw [h1, hcubic_id]; field_simp [hu0_pos.ne', hu_pos.ne']; ring
    rw [hpsi_rew]
    have ht1 : |(u - u0) ^ (2 : ℕ) * (3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ)) / (3 * u ^ (3 : ℕ))| ≤
        8 * u0 * δ ^ (2 : ℕ) := by
      rw [abs_of_nonneg (by positivity)]
      have hpoly : 3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ) ≤ 11 * u ^ (2 : ℕ) := by
        have h1 : 2 * u * u0 ≤ 4 * u ^ (2 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hu0_le_2u (by linarith : 0 ≤ 2 * u)
          linarith [show 2 * u * (2 * u) = 4 * u ^ (2 : ℕ) by ring]
        linarith [hu0_sq_hi, sq_nonneg u]
      have hsq_le : (u - u0) ^ (2 : ℕ) ≤ (u0 * δ) ^ (2 : ℕ) := by
        rw [← sq_abs (u - u0)]; exact pow_le_pow_left₀ (abs_nonneg _) hu_sub_le 2
      have hnum := mul_le_mul hsq_le hpoly (by positivity) (by positivity)
      have hstep1 : (u - u0) ^ (2 : ℕ) * (3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ)) / (3 * u ^ (3 : ℕ)) ≤
          11 / 3 * (u0 / u) * u0 * δ ^ (2 : ℕ) := by
        rw [div_le_iff₀ (by positivity)]
        have hrew : 11 / 3 * (u0 / u) * u0 * δ ^ (2 : ℕ) * (3 * u ^ (3 : ℕ)) =
            (u0 * δ) ^ (2 : ℕ) * (11 * u ^ (2 : ℕ)) := by field_simp [hu_pos.ne']
        linarith
      have hfin : 11 / 3 * (u0 / u) * (u0 * δ ^ (2 : ℕ)) ≤ 8 * (u0 * δ ^ (2 : ℕ)) := by
        have h1 := mul_le_mul_of_nonneg_right hu0u_le2 (mul_nonneg hu0_pos.le (sq_nonneg δ))
        have hnn : 0 ≤ u0 * δ ^ (2 : ℕ) := mul_nonneg hu0_pos.le (sq_nonneg δ)
        linarith
      have hrew2 : 11 / 3 * (u0 / u) * u0 * δ ^ (2 : ℕ) = 11 / 3 * (u0 / u) * (u0 * δ ^ (2 : ℕ)) := by ring
      linarith
    have ht2 : |(u0 / 3) * corr_a| ≤ 2 * u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < u0 / 3)]
      have := mul_le_mul_of_nonneg_left hcorr (by positivity : 0 ≤ u0 / 3)
      have : 0 ≤ u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ) := by positivity
      have : u0 / 3 * (4 * a ^ (2 : ℕ) / D ^ (2 : ℕ)) = (4 / 3) * (u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ)) := by ring
      have : 2 * u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ) = 2 * (u0 * a ^ (2 : ℕ) / D ^ (2 : ℕ)) := by ring
      linarith
    have ht3 : |(a ^ (2 : ℕ) / (6 * r)) * eq_err| ≤ a ^ (2 : ℕ) / (6 * r) * (H / D ^ (2 : ℕ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ (2 : ℕ) / (6 * r))]
      exact mul_le_mul_of_nonneg_left heq (by positivity)
    set T1 := (u - u0) ^ (2 : ℕ) * (3 * u ^ (2 : ℕ) + 2 * u * u0 + u0 ^ (2 : ℕ)) / (3 * u ^ (3 : ℕ))
    set T2 := (u0 / 3) * corr_a
    set T3 := (a ^ (2 : ℕ) / (6 * r)) * eq_err
    have htri1 := abs_sub (-T1 - T2) T3
    have htri2 := abs_sub (-T1) T2
    rw [abs_neg] at htri2
    linarith

private lemma psi_linearization {m a d r : ℕ} {D : ℝ} {q0 q1 : ℕ}
    (hm : 1 ≤ m) (hD_pos : 0 < D) (ha_pos : 1 ≤ a) (hr_pos : 1 ≤ r)
    (hd_ge : D ≤ (d : ℝ)) (hda_le : ((d + a : ℕ) : ℝ) ≤ 2 * D)
    (ha_le_halfD : (a : ℝ) ≤ D / 4)
    (hq0_lo : 0 ≤ (q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ))
    (hq0_hi : (q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ))
    (hq1_lo : 0 ≤ (q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ (2 : ℕ))
    (hq1_hi : (q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ))
    (hr_approx : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤
      10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)))
    (hsmall_eps : 10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ))) :
    let Q : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)
    let k : ℤ := ((q0 : ℤ) - (q1 : ℤ)) - ⌊Q⌋
    let u0 : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)
    let δ : ℝ := 160 * D ^ (4 : ℕ) / ((D / (m : ℝ) ^ ((1 : ℝ) / 5)) * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
      (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ))
    |((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q| ≤ Q * (8 * δ + 4 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) +
      (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ) ∧
    |u0 - (a : ℝ) / 2 + ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) * (Int.fract Q - (k : ℝ)) - (d : ℝ)| ≤
      8 * u0 * δ ^ (2 : ℕ) + 2 * u0 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) +
      (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) * ((m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ)) ∧
    D / 2 ≤ u0 ∧ u0 ≤ 4 * D := by
  intro Q k u0 δ
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
  have hda_le' : (d : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hda_le; exact hda_le
  set u : ℝ := (d : ℝ) + (a : ℝ) / 2
  have hu_ge : D ≤ u := by dsimp only [u]; linarith
  have hu_le : u ≤ 2 * D := by dsimp only [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hD_pos hu_ge
  have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hu_ratio, hu0_sq_lo, hu0_sq_hi⟩ :=
    u0_ratio_bounds hm hD_pos ha_pos hr_pos hd_ge hda_le ha_le_halfD hr_approx hsmall_eps
  change |u / u0 - 1| ≤ δ at hu_ratio
  change u ^ (2 : ℕ) / 2 ≤ u0 ^ (2 : ℕ) at hu0_sq_lo
  change u0 ^ (2 : ℕ) ≤ 2 * u ^ (2 : ℕ) at hu0_sq_hi
  have hu0_bounds : u / 2 ≤ u0 ∧ u0 ≤ 2 * u :=
    ⟨le_of_sq_le_sq_nonneg (by positivity) hu0_pos.le (by linarith [sq_nonneg u]),
     le_of_sq_le_sq_nonneg hu0_pos.le (by positivity) (by linarith [sq_nonneg u])⟩
  have hu0u_sq_le2 : (u0 / u) ^ (2 : ℕ) ≤ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hu_pos)]; exact hu0_sq_hi
  have hu0u3_le3 : (u0 / u) ^ (3 : ℕ) ≤ 3 := by
    apply le_of_sq_le_sq_nonneg (by positivity) (by norm_num)
    rw [show ((u0 / u) ^ (3 : ℕ)) ^ (2 : ℕ) = ((u0 / u) ^ (2 : ℕ)) ^ (3 : ℕ) by ring]
    have := pow_le_pow_left₀ (sq_nonneg _) hu0u_sq_le2 3; linarith
  have hQ_eq : Q = 2 * (r : ℝ) * u0 / (a : ℝ) ^ (2 : ℕ) := Q_eq_two_r_u0 hm ha_pos hr_pos
  have hQ_pos : 0 < Q := by rw [hQ_eq]; positivity
  have hu0_pow4 : u0 ^ (4 : ℕ) = (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ) := by
    dsimp only [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hu2_sub : u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4 = (d : ℝ) * ((d : ℝ) + (a : ℝ)) := by
    dsimp only [u]; ring
  have hu2_sub_pos : 0 < u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4 := by
    rw [hu2_sub]; positivity
  set eq_err : ℝ := ((q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ)) -
    ((q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ (2 : ℕ))
  have heq_abs : |eq_err| ≤ H / D ^ (2 : ℕ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq_eq : ((q0 : ℤ) - (q1 : ℤ) : ℝ) - eq_err =
      Q * (u0 ^ (3 : ℕ) * u / (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) ^ (2 : ℕ)) := by
    have hdiff_frac : (m : ℝ) / (d : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ (2 : ℕ) =
        2 * (m : ℝ) * (a : ℝ) * u / (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) ^ (2 : ℕ) := by
      push_cast; rw [hu2_sub]; dsimp only [u]
      field_simp [hd_pos.ne', (show (d : ℝ) + (a : ℝ) ≠ 0 by linarith)]; ring
    have hlhs : ((q0 : ℤ) - (q1 : ℤ) : ℝ) - eq_err =
        (m : ℝ) / (d : ℝ) ^ (2 : ℕ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ (2 : ℕ) := by
      dsimp only [eq_err]; push_cast; ring
    rw [hlhs, hdiff_frac, hQ_eq]
    have hma : (m : ℝ) * (a : ℝ) = (r : ℝ) * u0 ^ (4 : ℕ) / (a : ℝ) ^ (2 : ℕ) := by
      rw [hu0_pow4]; field_simp [hr_rpos.ne', ha_rpos.ne']
    rw [show 2 * (m : ℝ) * (a : ℝ) * u = 2 * ((m : ℝ) * (a : ℝ)) * u by ring, hma]
    field_simp [ha_rpos.ne', hu2_sub_pos.ne']
  set corr_a : ℝ := u0 ^ (3 : ℕ) * u / (u ^ (2 : ℕ) - (a : ℝ) ^ (2 : ℕ) / 4) ^ (2 : ℕ) -
    u0 ^ (3 : ℕ) / u ^ (3 : ℕ)
  have hcorr_a_bound : |corr_a| ≤ 4 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) :=
    corr_a_bound_aux hD_pos ha_rpos hu_ge hu0_pos ha_le_halfD hu0_sq_hi
  have hq_diff : ((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q =
      Q * (u0 ^ (3 : ℕ) / u ^ (3 : ℕ) - 1) + Q * corr_a + eq_err := by
    have h1 : ((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q = (((q0 : ℤ) - (q1 : ℤ) : ℝ) - eq_err) - Q + eq_err := by ring
    rw [h1, hq_eq]; dsimp only [corr_a]; ring
  have hfk : Int.fract Q - (k : ℝ) = Q - ((q0 : ℤ) - (q1 : ℤ) : ℝ) := by
    dsimp only [k]; rw [Int.fract]; push_cast; ring
  obtain ⟨hb1, hb2⟩ := psi_linearization_real ha_rpos hr_rpos hu_pos hu0_pos hQ_pos
    hu_ratio hu0_sq_hi hu0_bounds.2 hu0u3_le3 hQ_eq hq_diff hfk hcorr_a_bound heq_abs
  have hrew_u : u0 - (a : ℝ) / 2 + ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) * (Int.fract Q - (k : ℝ)) - (d : ℝ) =
      u0 + ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) * (Int.fract Q - (k : ℝ)) - u := by
    dsimp only [u]; ring
  rw [hrew_u]
  exact ⟨hb1, hb2, by linarith, by linarith⟩

private lemma fiber_card_le_two {m a : ℕ} {D : ℝ} (S_Da : Finset ℕ)
    (hm : 1 ≤ m) (hD_pos : 0 < D) (ha_pos : 1 ≤ a)
    (hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_lo_cond : 512 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) < (a : ℝ) ^ (2 : ℕ))
    (ha_hi_cond : 512 * (a : ℝ) ^ (4 : ℕ) < (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ))
    (hdom_base : 256 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) <
      4 * (m : ℝ) ^ ((1 : ℝ) / 5) * (a : ℝ) ^ (3 : ℕ))
    (hspan_lt_step : 1280 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) <
      (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3)))
    (hS_Da : ∀ d ∈ S_Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a))
    (r : ℕ) :
    (S_Da.filter (fun (d : ℕ) =>
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊ = r)).card ≤ 2 := by
  let rFn : ℕ → ℕ := fun d =>
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊
  set F := S_Da.filter (fun d => rFn d = r)
  by_contra hgt
  have hge3 : 3 ≤ F.card := by omega
  set e := F.orderEmbOfFin rfl
  set d0 := e ⟨0, by omega⟩
  set d1 := e ⟨1, by omega⟩
  set d2 := e ⟨2, by omega⟩
  have h01 : d0 < d1 := e.strictMono (show (⟨0, by omega⟩ : Fin F.card) < ⟨1, by omega⟩ by simp)
  have h12 : d1 < d2 := e.strictMono (show (⟨1, by omega⟩ : Fin F.card) < ⟨2, by omega⟩ by simp)
  have h02 : d0 < d2 := lt_trans h01 h12
  have hmem0 := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl ⟨0, by omega⟩)
  have hmem1 := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl ⟨1, by omega⟩)
  have hmem2 := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl ⟨2, by omega⟩)
  have hb0 := hS_Da d0 hmem0.1
  have hb1 := hS_Da d1 hmem1.1
  have hb2 := hS_Da d2 hmem2.1
  have hlt_2a : ∀ x y, x ∈ S_Da → y ∈ S_Da → x < y → rFn x = rFn y → y < x + 2 * a := by
    intro x y hx hy hxy hsame
    by_contra hge
    have hgap : x + 2 * a ≤ y := by omega
    have hbx := hS_Da x hx
    have hby := hS_Da y hy
    have hdom : 256 * (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) <
        (m : ℝ) ^ ((1 : ℝ) / 5) * (a : ℝ) * ((y - x : ℕ) : ℝ) ^ (2 : ℕ) := by
      have hby_ge : 2 * (a : ℝ) ≤ ((y - x : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ y - x)
      have hsq : 4 * (a : ℝ) ^ (2 : ℕ) ≤ ((y - x : ℕ) : ℝ) ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hby_ge 2; linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 5) * (a : ℝ))
      linarith
    have hstep := Da_spacing_of_ge_2a hm hD_pos (by linarith) ha_pos hgap hbx.1 hby.2.1
      hbx.2.2.1 hbx.2.2.2 hby.2.2.1 hby.2.2.2 hdom
    have hspan := fiber_span_le hm hD_pos hΔ40 ha_pos hbx.1 hxy.le hby.2.1
      hbx.2.2.1 hbx.2.2.2 hby.2.2.1 hby.2.2.2 hsame
    linarith
  have h01_lt : d1 < d0 + 2 * a := hlt_2a d0 d1 hmem0.1 hmem1.1 h01 (hmem0.2.trans hmem1.2.symm)
  have h12_lt : d2 < d1 + 2 * a := hlt_2a d1 d2 hmem1.1 hmem2.1 h12 (hmem1.2.trans hmem2.2.symm)
  have h02_lt : d2 < d0 + 2 * a := hlt_2a d0 d2 hmem0.1 hmem2.1 h02 (hmem0.2.trans hmem2.2.symm)
  have hd1_eq : d1 = d0 + a := by
    by_contra hne
    exact Da_no_ne_a_gap hm hD_pos (by linarith) hb0.1 hb1.2.1
      hb0.2.2.1 hb0.2.2.2 hb1.2.2.1 hb1.2.2.2 h01 hne h01_lt ha_lo_cond ha_hi_cond
  have hd2_eq : d2 = d1 + a := by
    by_contra hne
    exact Da_no_ne_a_gap hm hD_pos (by linarith) hb1.1 hb2.2.1
      hb1.2.2.1 hb1.2.2.2 hb2.2.2.1 hb2.2.2.2 h12 hne h12_lt ha_lo_cond ha_hi_cond
  omega

private lemma map_valid_k_bound {m a : ℕ} {q0 q1 : ℕ} {D Q δ : ℝ}
    (hm : 10 ≤ m) (hD_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D)
    (ha_lo_pow : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ))
    (ha_hi_pow : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000))
    (hK1_ev : (m : ℝ) ^ ((24 : ℝ) / 1000000) ≤ (1 : ℝ) / 100000 * (m : ℝ) ^ ((3 : ℝ) / 100000))
    (hK2_ev : (1 : ℝ) ≤ (1 : ℝ) / 10 * (m : ℝ) ^ ((3 : ℝ) / 100000))
    (hQa_ev : (m : ℝ) ^ (-(1 : ℝ) / 5 + 46 / 1000000) ≤ (1 : ℝ) / 1000)
    (hHD2_ev : (m : ℝ) ^ (-(2 : ℝ) / 5 + 4 / 1000000) ≤ 1)
    (hQ_nn : 0 ≤ Q) (hQ_le : Q ≤ 16 * (m : ℝ) * (a : ℝ) / D ^ (3 : ℕ))
    (hδ_le_split : δ ≤ 160 * D ^ (4 : ℕ) / ((D / (m : ℝ) ^ ((1 : ℝ) / 5)) * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
      (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ))
    (hqQ : |((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q| ≤ Q * (8 * δ + 4 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) +
      (m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ)) :
    |((q0 : ℤ) - (q1 : ℤ)) - ⌊Q⌋| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo_pow
  have hD2_lo : (m : ℝ) ^ ((6 : ℝ) / 10 - 4 / 1000000) ≤ D ^ (2 : ℕ) :=
    rpow_le_pow_eq (n := 2) hm_pos.le hD_lo (by push_cast; norm_num)
  have ha2_lo : (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) ≤ (a : ℝ) ^ (2 : ℕ) :=
    rpow_le_pow_eq (n := 2) hm_pos.le ha_lo_pow (by push_cast; norm_num)
  have ha3_hi : (a : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) :=
    pow_le_rpow_eq (n := 3) ha_rpos.le hm_pos.le ha_hi_pow (by push_cast; norm_num)
  have hQa2_le : Q * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) ≤ 1 / 50 := by
    have h1 : Q * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) ≤ 16 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (5 : ℕ)) := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_le (sq_nonneg (a : ℝ))) (sq_nonneg D)
      have hrew : 16 * (m : ℝ) * (a : ℝ) / D ^ (3 : ℕ) * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) =
          16 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (5 : ℕ)) := by field_simp [hD_pos.ne']
      linarith
    have hD5 : (m : ℝ) ^ ((15 : ℝ) / 10 - 10 / 1000000) ≤ D ^ (5 : ℕ) :=
      rpow_le_pow_eq (n := 5) hm_pos.le hD_lo (by push_cast; norm_num)
    have hma3D5 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (5 : ℕ) ≤ (m : ℝ) ^ (-(1 : ℝ) / 5 + 46 / 1000000) := by
      rw [div_le_iff₀ (pow_pos hD_pos 5)]
      calc (m : ℝ) * (a : ℝ) ^ (3 : ℕ)
          ≤ (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 + 36 / 1000000) := mul_le_mul_of_nonneg_left ha3_hi hm_pos.le
        _ = (m : ℝ) ^ (-(1 : ℝ) / 5 + 46 / 1000000) * (m : ℝ) ^ ((15 : ℝ) / 10 - 10 / 1000000) := by
            rw [← Real.rpow_add hm_pos, show (-(1 : ℝ) / 5 + 46 / 1000000) + ((15 : ℝ) / 10 - 10 / 1000000) =
              (1 : ℝ) + ((3 : ℝ) / 10 + 36 / 1000000) by norm_num, Real.rpow_add hm_pos (1 : ℝ), Real.rpow_one]
        _ ≤ (m : ℝ) ^ (-(1 : ℝ) / 5 + 46 / 1000000) * D ^ (5 : ℕ) :=
            mul_le_mul_of_nonneg_left hD5 (by positivity)
    linarith
  have hHD2_le : H / D ^ (2 : ℕ) ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hD_pos), one_mul]
    calc H = (m : ℝ) ^ (-(2 : ℝ) / 5 + 4 / 1000000) * (m : ℝ) ^ ((6 : ℝ) / 10 - 4 / 1000000) := by
          dsimp only [H]; rw [← Real.rpow_add hm_pos]; congr 1; norm_num
      _ ≤ 1 * D ^ (2 : ℕ) := mul_le_mul hHD2_ev hD2_lo (by positivity) (by norm_num)
      _ = D ^ (2 : ℕ) := one_mul _
  have hQδ1 : Q * (8 * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))) ≤
      20480 * (m : ℝ) ^ ((24 : ℝ) / 1000000) := by
    have h1 := mul_le_mul_of_nonneg_right hQ_le
      (by positivity : 0 ≤ 8 * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ))))
    have h2 : (16 * (m : ℝ) * (a : ℝ) / D ^ (3 : ℕ)) *
          (8 * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))) =
        20480 * (H / (a : ℝ) ^ (2 : ℕ)) := by
      dsimp only [Δ]; field_simp [hD_pos.ne', hH_pos.ne', hm_pos.ne', ha_rpos.ne']; ring
    have hHa2 : H / (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((24 : ℝ) / 1000000) := by
      rw [div_le_iff₀ (sq_pos_of_pos ha_rpos)]
      calc H = (m : ℝ) ^ ((24 : ℝ) / 1000000) * (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) := by
            dsimp only [H]; rw [← Real.rpow_add hm_pos]; congr 1; norm_num
        _ ≤ (m : ℝ) ^ ((24 : ℝ) / 1000000) * (a : ℝ) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left ha2_lo (by positivity)
    linarith
  have hQ_exp : Q * (8 * δ + 4 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) ≤
      Q * (8 * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))) +
        12 * (Q * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) := by
    have h1 := mul_le_mul_of_nonneg_left hδ_le_split hQ_nn
    have h2 : Q * (8 * δ + 4 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) =
        8 * (Q * δ) + 4 * (Q * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) := by ring
    have h3 : Q * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) + (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) =
        Q * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ))) + Q * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) := by ring
    have h4 : Q * (8 * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))) =
        8 * (Q * (160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)))) := by ring
    linarith
  set k : ℤ := ((q0 : ℤ) - (q1 : ℤ)) - ⌊Q⌋
  have hrew_k : (k : ℝ) = (((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q) + Int.fract Q := by
    dsimp only [k]; rw [Int.fract]; push_cast; ring
  have htri := abs_add_le (((q0 : ℤ) - (q1 : ℤ) : ℝ) - Q) (Int.fract Q)
  have hfr : |Int.fract Q| ≤ 1 := abs_le.mpr ⟨by linarith [Int.fract_nonneg Q], (Int.fract_lt_one Q).le⟩
  have hK_ge : (m : ℝ) ^ ((3 : ℝ) / 100000) - 1 ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((m : ℝ) ^ ((3 : ℝ) / 100000)); linarith
  have hk_r : |(k : ℝ)| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℝ) := by rw [hrew_k]; linarith
  exact_mod_cast hk_r

private lemma map_valid_psi_bound {m a r : ℕ} {D u0 δ : ℝ}
    (hm : 10 ≤ m) (hD_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D)
    (hD_hi : D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000))
    (ha_lo_pow : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ))
    (ha_hi_pow : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000))
    (hPsi1_ev : (m : ℝ) ^ (-(1 : ℝ) / 10 + 90 / 1000000) ≤ (1 : ℝ) / 10000000 * (m : ℝ) ^ (-(1 : ℝ) / 20))
    (hPsi3_ev : (m : ℝ) ^ (-(3 : ℝ) / 10 + 16 / 1000000) ≤ (1 : ℝ) / 100 * (m : ℝ) ^ (-(1 : ℝ) / 20))
    (hAD2_ev : (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000) ≤ (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000))
    (hr_lo_r : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) ≤ (r : ℝ))
    (hu0_hi : u0 ≤ 4 * D) (hδ_nn : 0 ≤ δ)
    (hδ_le_split : δ ≤ 160 * D ^ (4 : ℕ) / ((D / (m : ℝ) ^ ((1 : ℝ) / 5)) * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
      (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ)) :
    8 * u0 * δ ^ (2 : ℕ) + 2 * u0 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) +
      (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) * ((m : ℝ) ^ ((1 : ℝ) / 5) / D ^ (2 : ℕ)) ≤
      (m : ℝ) ^ (-((1 : ℝ) / 20)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo_pow
  have hD2_lo : (m : ℝ) ^ ((6 : ℝ) / 10 - 4 / 1000000) ≤ D ^ (2 : ℕ) :=
    rpow_le_pow_eq (n := 2) hm_pos.le hD_lo (by push_cast; norm_num)
  have ha3_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) :=
    rpow_le_pow_eq (n := 3) hm_pos.le ha_lo_pow (by push_cast; norm_num)
  have hδ1_pow : D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ≤
      (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000) := by
    have hrew : D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) =
        H * D ^ (3 : ℕ) / ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) := by
      dsimp only [Δ]; field_simp [hD_pos.ne', hH_pos.ne', hm_pos.ne', ha_rpos.ne']
    rw [hrew, div_le_iff₀ (by positivity)]
    have hD3 : D ^ (3 : ℕ) ≤ (m : ℝ) ^ ((9 : ℝ) / 10 + 6 / 1000000) :=
      pow_le_rpow_eq (n := 3) hD_pos.le hm_pos.le hD_hi (by push_cast; norm_num)
    calc H * D ^ (3 : ℕ)
        ≤ H * (m : ℝ) ^ ((9 : ℝ) / 10 + 6 / 1000000) := mul_le_mul_of_nonneg_left hD3 hH_pos.le
      _ = (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000) * ((m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000)) := by
          dsimp only [H]
          rw [← Real.rpow_add hm_pos, show (1 : ℝ) / 5 + ((9 : ℝ) / 10 + 6 / 1000000) =
            (-(1 : ℝ) / 5 + 42 / 1000000) + ((1 : ℝ) + ((3 : ℝ) / 10 - 36 / 1000000)) by norm_num,
            Real.rpow_add hm_pos (-(1 : ℝ) / 5 + 42 / 1000000),
            Real.rpow_add hm_pos (1 : ℝ), Real.rpow_one]
      _ ≤ (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3_lo hm_pos.le) (by positivity)
  have ha2D2_pow : (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) ≤ (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000) := by
    have ha2_hi : (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2 : ℝ) / 10 + 24 / 1000000) :=
      pow_le_rpow_eq (n := 2) ha_rpos.le hm_pos.le ha_hi_pow (by push_cast; norm_num)
    rw [div_le_iff₀ (sq_pos_of_pos hD_pos)]
    calc (a : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((2 : ℝ) / 10 + 24 / 1000000) := ha2_hi
      _ = (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000) * (m : ℝ) ^ ((6 : ℝ) / 10 - 4 / 1000000) := by
          rw [← Real.rpow_add hm_pos]; congr 1; norm_num
      _ ≤ (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000) * D ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hD2_lo (by positivity)
  have hδ_pow : δ ≤ 161 * (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000) := by
    have : 160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) =
        160 * (D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ))) := by ring
    linarith
  have hu0_hi_pow : u0 ≤ 4 * (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) := by linarith
  have ht1 : 8 * u0 * δ ^ (2 : ℕ) ≤ (1 : ℝ) / 3 * (m : ℝ) ^ (-((1 : ℝ) / 20)) := by
    have hδ2 : δ ^ (2 : ℕ) ≤ 161 ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 5 + 84 / 1000000) := by
      have h := pow_le_pow_left₀ hδ_nn hδ_pow 2
      rw [mul_pow] at h
      have hrp : ((m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000)) ^ (2 : ℕ) =
          (m : ℝ) ^ (-(2 : ℝ) / 5 + 84 / 1000000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; push_cast; norm_num
      rwa [hrp] at h
    have hmul := mul_le_mul hu0_hi_pow hδ2 (sq_nonneg δ) (by positivity)
    have hrew : 8 * (4 * (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) *
          (161 ^ 2 * (m : ℝ) ^ (-(2 : ℝ) / 5 + 84 / 1000000))) =
        (8 * 4 * 161 ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 10 + 86 / 1000000) := by
      calc _ = (8 * 4 * 161 ^ 2) * ((m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) *
            (m : ℝ) ^ (-(2 : ℝ) / 5 + 84 / 1000000)) := by ring
        _ = _ := by rw [← Real.rpow_add hm_pos]; congr 2; norm_num
    have hpow_le : (m : ℝ) ^ (-(1 : ℝ) / 10 + 86 / 1000000) ≤ (m : ℝ) ^ (-(1 : ℝ) / 10 + 90 / 1000000) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have hpos_m : 0 ≤ (m : ℝ) ^ (-((1 : ℝ) / 20)) := by positivity
    linarith
  have ht2 : 2 * u0 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) ≤ (1 : ℝ) / 3 * (m : ℝ) ^ (-((1 : ℝ) / 20)) := by
    have hmul := mul_le_mul hu0_hi_pow ha2D2_pow (by positivity) (by positivity)
    have hrew : 2 * (4 * (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) * (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000)) =
        8 * (m : ℝ) ^ (-(1 : ℝ) / 10 + 30 / 1000000) := by
      calc _ = 8 * ((m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) * (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000)) := by ring
        _ = _ := by rw [← Real.rpow_add hm_pos]; congr 2; norm_num
    have hpow_le : (m : ℝ) ^ (-(1 : ℝ) / 10 + 30 / 1000000) ≤ (m : ℝ) ^ (-(1 : ℝ) / 10 + 90 / 1000000) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have hdiv_rew : 2 * u0 * (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) = 2 * (u0 * ((a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ))) := by ring
    have hpos_m : 0 ≤ (m : ℝ) ^ (-((1 : ℝ) / 20)) := by positivity
    linarith
  have ht3 : (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) * (H / D ^ (2 : ℕ)) ≤
      (1 : ℝ) / 3 * (m : ℝ) ^ (-((1 : ℝ) / 20)) := by
    have hr_inv : (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) ≤ 17 * D ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) := by
      have h1 : (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) ≤
          (a : ℝ) ^ (2 : ℕ) / (6 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h2 : (a : ℝ) ^ (2 : ℕ) / (6 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)))) =
          17 * D ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) := by field_simp [hm_pos.ne', ha_rpos.ne', hD_pos.ne']
      linarith
    have hprod : (a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ)) * (H / D ^ (2 : ℕ)) ≤
        3 * (D ^ (2 : ℕ) * H / ((m : ℝ) * (a : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right hr_inv (by positivity : 0 ≤ H / D ^ (2 : ℕ))
      have h2 : 17 * D ^ (4 : ℕ) / (6 * (m : ℝ) * (a : ℝ)) * (H / D ^ (2 : ℕ)) =
          (17 / 6) * (D ^ (2 : ℕ) * H / ((m : ℝ) * (a : ℝ))) := by field_simp [hD_pos.ne', hm_pos.ne', ha_rpos.ne']
      have hnn : 0 ≤ D ^ (2 : ℕ) * H / ((m : ℝ) * (a : ℝ)) := by positivity
      linarith
    have hD2_hi : D ^ (2 : ℕ) ≤ (m : ℝ) ^ ((6 : ℝ) / 10 + 4 / 1000000) :=
      pow_le_rpow_eq (n := 2) hD_pos.le hm_pos.le hD_hi (by push_cast; norm_num)
    have hpow : D ^ (2 : ℕ) * H / ((m : ℝ) * (a : ℝ)) ≤ (m : ℝ) ^ (-(3 : ℝ) / 10 + 16 / 1000000) := by
      rw [div_le_iff₀ (by positivity)]
      calc D ^ (2 : ℕ) * H ≤ (m : ℝ) ^ ((6 : ℝ) / 10 + 4 / 1000000) * H :=
            mul_le_mul_of_nonneg_right hD2_hi hH_pos.le
        _ = (m : ℝ) ^ (-(3 : ℝ) / 10 + 16 / 1000000) * ((m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000)) := by
            dsimp only [H]
            rw [← Real.rpow_add hm_pos, show ((6 : ℝ) / 10 + 4 / 1000000) + (1 : ℝ) / 5 =
              (-(3 : ℝ) / 10 + 16 / 1000000) + ((1 : ℝ) + ((1 : ℝ) / 10 - 12 / 1000000)) by norm_num,
              Real.rpow_add hm_pos (-(3 : ℝ) / 10 + 16 / 1000000),
              Real.rpow_add hm_pos (1 : ℝ), Real.rpow_one]
        _ ≤ (m : ℝ) ^ (-(3 : ℝ) / 10 + 16 / 1000000) * ((m : ℝ) * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_lo_pow hm_pos.le) (by positivity)
    have hpos_m : 0 ≤ (m : ℝ) ^ (-((1 : ℝ) / 20)) := by positivity
    linarith
  linarith

private lemma map_valid_rk {m a d : ℕ} {D : ℝ}
    (hm : 10 ≤ m) (hD_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D)
    (hD_hi : D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000))
    (ha_lo_pow : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ))
    (ha_hi_pow : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000))
    (hΔ40 : 40 < D / (m : ℝ) ^ ((1 : ℝ) / 5))
    (ha_le_D4 : (a : ℝ) ≤ D / 4)
    (hsmall_eps : 10 / (D / (m : ℝ) ^ ((1 : ℝ) / 5)) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)))
    (hge100 : (100 : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ))
    (hK1_ev : (m : ℝ) ^ ((24 : ℝ) / 1000000) ≤ (1 : ℝ) / 100000 * (m : ℝ) ^ ((3 : ℝ) / 100000))
    (hK2_ev : (1 : ℝ) ≤ (1 : ℝ) / 10 * (m : ℝ) ^ ((3 : ℝ) / 100000))
    (hQa_ev : (m : ℝ) ^ (-(1 : ℝ) / 5 + 46 / 1000000) ≤ (1 : ℝ) / 1000)
    (hHD2_ev : (m : ℝ) ^ (-(2 : ℝ) / 5 + 4 / 1000000) ≤ 1)
    (hPsi1_ev : (m : ℝ) ^ (-(1 : ℝ) / 10 + 90 / 1000000) ≤ (1 : ℝ) / 10000000 * (m : ℝ) ^ (-(1 : ℝ) / 20))
    (hPsi3_ev : (m : ℝ) ^ (-(3 : ℝ) / 10 + 16 / 1000000) ≤ (1 : ℝ) / 100 * (m : ℝ) ^ (-(1 : ℝ) / 20))
    (hAD2_ev : (m : ℝ) ^ (-(2 : ℝ) / 5 + 28 / 1000000) ≤ (m : ℝ) ^ (-(1 : ℝ) / 5 + 42 / 1000000))
    (hd_ge : D ≤ (d : ℝ)) (hda_le : ((d + a : ℕ) : ℝ) ≤ 2 * D)
    (hh0 : Hit m d) (hh1 : Hit m (d + a)) :
    let r : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊ ≤ r ∧
    r ≤ ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊ ∧
    ∃ k : ℤ, |k| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ) ∧
      |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
        ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
          (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
            (k : ℝ)) - ((d : ℤ) : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20)) := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set Δ : ℝ := D / H
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo_pow
  have ha_pos : 1 ≤ a := by
    have h0 : (0 : ℕ) < a := by exact_mod_cast ha_rpos
    omega
  have hda_ge : D ≤ ((d + a : ℕ) : ℝ) := hd_ge.trans (by exact_mod_cast Nat.le_add_right d a)
  rcases hit_approx hD_pos hd_ge hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos hda_ge hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  have hr_app : |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ :=
    raStar_approx (by omega) hD_pos hΔ40 hd_ge hda_le hh0 hh1
  set Rad : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  have hRad_ge : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (16 * D ^ (4 : ℕ)) ≤ Rad := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD_pos hd_ge
    have hda_le' : (d : ℝ) + (a : ℝ) ≤ 2 * D := by push_cast at hda_le; exact hda_le
    have h1 : (d : ℝ) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ hd_pos.le (by linarith : (d : ℝ) ≤ 2 * D) 2; linarith
    have h2 : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * D ^ 2 := by have := pow_le_pow_left₀ (by linarith) hda_le' 2; linarith
    have hden : (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * D ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hRad_le : Rad ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ) := by
    have h1 : D ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hd_ge 2
    have h2 : D ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
    have hden : D ^ 4 ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hD_pos 4) hden
  have h10_quarter : 10 / Δ ≤ (1 : ℝ) / 4 := by rw [div_le_iff₀ hΔ_pos]; linarith
  have hr_lo_r : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) ≤ (r : ℝ) := by
    have h1 := (abs_le.mp hr_app).2
    have hdiff : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (16 * D ^ (4 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) =
        ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) / 272 := by ring
    linarith
  have hr_hi_r : (r : ℝ) ≤ 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ) := by
    have h1 := (abs_le.mp hr_app).1
    have h2 : 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ) = 2 * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) := by ring
    linarith
  have hr_pos : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by
      have h1 : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) =
          ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) / 17 := by ring
      linarith
    exact_mod_cast this
  refine ⟨Nat.floor_le_of_le hr_lo_r, by exact_mod_cast (hr_hi_r.trans (Nat.le_ceil _)), ?_⟩
  obtain ⟨hqQ, hpsi_d, hu0_lo, hu0_hi⟩ :=
    psi_linearization (by omega) hD_pos ha_pos hr_pos hd_ge hda_le ha_le_D4
      hq0_lo hq0_hi hq1_lo hq1_hi hr_app hsmall_eps
  set Q : ℝ := 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)
  set k : ℤ := ((q0 : ℤ) - (q1 : ℤ)) - ⌊Q⌋
  set u0 : ℝ := ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4)
  set δ : ℝ := 160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
    (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ))
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQ_le : Q ≤ 16 * (m : ℝ) * (a : ℝ) / D ^ (3 : ℕ) := by
    rw [show Q = 2 * (r : ℝ) * u0 / (a : ℝ) ^ (2 : ℕ) from Q_eq_two_r_u0 (by omega) ha_pos hr_pos]
    have h1 : 2 * (r : ℝ) * u0 ≤ 2 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) * (4 * D) := by
      have := mul_le_mul hr_hi_r hu0_hi (by linarith : 0 ≤ u0) (by positivity); linarith
    have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (a : ℝ))
    have h3 : 2 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) * (4 * D) / (a : ℝ) ^ (2 : ℕ) =
        16 * (m : ℝ) * (a : ℝ) / D ^ (3 : ℕ) := by field_simp [hD_pos.ne', ha_rpos.ne']; ring
    linarith
  have ha2_u0 : (a : ℝ) ^ (2 : ℕ) / (4 * u0 ^ (2 : ℕ)) ≤ (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) := by
    have : D ^ (2 : ℕ) / 4 ≤ u0 ^ (2 : ℕ) := by have := pow_le_pow_left₀ (by positivity) hu0_lo 2; linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hD_pos) (by linarith)
  have hδ_le_split : δ ≤ 160 * D ^ (4 : ℕ) / (Δ * (m : ℝ) * (a : ℝ) ^ (3 : ℕ)) +
      (a : ℝ) ^ (2 : ℕ) / D ^ (2 : ℕ) := by dsimp only [δ]; linarith
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  refine ⟨k, map_valid_k_bound hm hD_lo ha_lo_pow ha_hi_pow hK1_ev hK2_ev hQa_ev hHD2_ev
    hQ_nn hQ_le hδ_le_split hqQ, ?_⟩
  have hpsi_le := map_valid_psi_bound hm hD_lo hD_hi ha_lo_pow ha_hi_pow
    hPsi1_ev hPsi3_ev hAD2_ev hr_lo_r hu0_hi hδ_nn hδ_le_split
  rw [Int.cast_natCast]
  exact hpsi_d.trans hpsi_le

theorem h1_proof : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1
  have eΔ40 := eventually_rpow_le_mul_rpow (p := 0) (q := (1 : ℝ) / 10 - 2 / 1000000)
    (c := 1 / 50) (by norm_num) (by norm_num)
  have eAD := eventually_rpow_le_mul_rpow (p := -(1 : ℝ) / 5 + 1 / 100000) (q := 0)
    (c := 1 / 4) (by norm_num) (by norm_num)
  have eAlo := eventually_rpow_le_mul_rpow (p := (1 : ℝ) / 10 + 6 / 1000000)
    (q := (2 : ℝ) / 10 - 24 / 1000000) (c := 1 / 1024) (by norm_num) (by norm_num)
  have eAhi := eventually_rpow_le_mul_rpow (p := (4 : ℝ) / 10 + 48 / 1000000)
    (q := (5 : ℝ) / 10 - 10 / 1000000) (c := 1 / 1024) (by norm_num) (by norm_num)
  have eDom := eventually_rpow_le_mul_rpow (p := (3 : ℝ) / 10 + 6 / 1000000)
    (q := (1 : ℝ) / 2 - 36 / 1000000) (c := 1 / 256) (by norm_num) (by norm_num)
  have eSpan := eventually_rpow_le_mul_rpow (p := (7 : ℝ) / 30 + 14 / 3000000)
    (q := (8 : ℝ) / 30 - 96 / 3000000) (c := 1 / 10000) (by norm_num) (by norm_num)
  have eEps := eventually_rpow_le_mul_rpow (p := -(1 : ℝ) / 10 + 2 / 1000000)
    (q := (1 : ℝ) / 10 - 44 / 1000000) (c := 1 / 640) (by norm_num) (by norm_num)
  have eR1 := eventually_rpow_le_mul_rpow (p := 0) (q := (1 : ℝ) / 10 - 44 / 1000000)
    (c := 1 / 100) (by norm_num) (by norm_num)
  have eK1 := eventually_rpow_le_mul_rpow (p := (24 : ℝ) / 1000000) (q := (3 : ℝ) / 100000)
    (c := 1 / 100000) (by norm_num) (by norm_num)
  have eK2 := eventually_rpow_le_mul_rpow (p := 0) (q := (3 : ℝ) / 100000)
    (c := 1 / 10) (by norm_num) (by norm_num)
  have eQa := eventually_rpow_le_mul_rpow (p := -(1 : ℝ) / 5 + 46 / 1000000) (q := 0)
    (c := 1 / 1000) (by norm_num) (by norm_num)
  have eHD2 := eventually_rpow_le_mul_rpow (p := -(2 : ℝ) / 5 + 4 / 1000000) (q := 0)
    (c := 1) (by norm_num) (by norm_num)
  have ePsi1 := eventually_rpow_le_mul_rpow (p := -(1 : ℝ) / 10 + 90 / 1000000) (q := -(1 : ℝ) / 20)
    (c := 1 / 10000000) (by norm_num) (by norm_num)
  have ePsi3 := eventually_rpow_le_mul_rpow (p := -(3 : ℝ) / 10 + 16 / 1000000) (q := -(1 : ℝ) / 20)
    (c := 1 / 100) (by norm_num) (by norm_num)
  have eAD2 := eventually_rpow_le_mul_rpow (p := -(2 : ℝ) / 5 + 28 / 1000000)
    (q := -(1 : ℝ) / 5 + 42 / 1000000) (c := 1) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (10 : ℕ), eΔ40, eAD, eAlo, eAhi, eDom, eSpan, eEps, eR1,
    eK1, eK2, eQa, eHD2, ePsi1, ePsi3, eAD2] with
    m hm hΔ40_ev hAD_ev hAlo_ev hAhi_ev hDom_ev hSpan_ev hEps_ev hR1_ev
    hK1_ev hK2_ev hQa_ev hHD2_ev hPsi1_ev hPsi3_ev hAD2_ev
  intro D hD_lo hD_hi a ha_lo ha_hi
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  set U : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100000)
  set Δ : ℝ := D / H
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hm_pos _
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) ≤ Δ := by
    dsimp only [Δ, H]; rw [le_div_iff₀ hH_pos, ← Real.rpow_add hm_pos]
    rwa [show ((1 : ℝ) / 10 - 2 / 1000000) + (1 : ℝ) / 5 = (3 : ℝ) / 10 - 2 / 1000000 by norm_num]
  have hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) := by
    dsimp only [Δ, H]; rw [div_le_iff₀ hH_pos, ← Real.rpow_add hm_pos]
    rwa [show ((1 : ℝ) / 10 + 2 / 1000000) + (1 : ℝ) / 5 = (3 : ℝ) / 10 + 2 / 1000000 by norm_num]
  have hΔ40 : 40 < Δ := by rw [Real.rpow_zero] at hΔ40_ev; linarith
  have ha_ge_DU : D / (H * U) ≤ (a : ℝ) := by
    have hlt := Nat.lt_floor_add_one (D / (H * U))
    have hcast : ((⌊D / (H * U)⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
    push_cast at hcast; linarith
  have ha_le_DU : (a : ℝ) ≤ D / H * U :=
    (by exact_mod_cast ha_hi : (a : ℝ) ≤ (⌊D / H * U⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have ha_lo_pow : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ) := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) = (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) / U := by
      dsimp only [U]; rw [eq_div_iff hU_pos.ne', ← Real.rpow_add hm_pos]; congr 1; norm_num
    have h2 : D / (H * U) = Δ / U := by dsimp only [Δ]; field_simp [hH_pos.ne', hU_pos.ne']
    rw [h1]; rw [h2] at ha_ge_DU
    exact (div_le_div_of_nonneg_right hΔ_lo hU_pos.le).trans ha_ge_DU
  have ha_hi_pow : (a : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 10 + 12 / 1000000) = (m : ℝ) ^ ((1 : ℝ) / 10 + 2 / 1000000) * U := by
      dsimp only [U]; rw [← Real.rpow_add hm_pos]; congr 1; norm_num
    rw [h1]; exact ha_le_DU.trans (mul_le_mul_of_nonneg_right hΔ_hi hU_pos.le)
  have ha_rpos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo_pow
  have ha_pos : 1 ≤ a := by
    have h0 : (0 : ℕ) < a := by exact_mod_cast ha_rpos
    omega
  have ha_le_D4 : (a : ℝ) ≤ D / 4 := by
    have h1 : D / H * U = D * (m : ℝ) ^ (-(1 : ℝ) / 5 + 1 / 100000) := by
      dsimp only [H, U]
      rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, mul_assoc, ← Real.rpow_add hm_pos]
      congr 2; norm_num
    rw [Real.rpow_zero] at hAD_ev
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ^ (-(1 : ℝ) / 5 + 1 / 100000) ≤ 1 / 4) hD_pos.le
    linarith
  have hΔ3_hi : Δ ^ (3 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 6 / 1000000) :=
    pow_le_rpow_eq (n := 3) hΔ_pos.le hm_pos.le hΔ_hi (by push_cast; norm_num)
  have ha3_lo : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) :=
    rpow_le_pow_eq (n := 3) hm_pos.le ha_lo_pow (by push_cast; norm_num)
  have ha_lo_cond : 512 * Δ ^ (3 : ℕ) / H < (a : ℝ) ^ (2 : ℕ) := by
    have hΔ3H : Δ ^ (3 : ℕ) / H ≤ (m : ℝ) ^ ((1 : ℝ) / 10 + 6 / 1000000) := by
      rw [div_le_iff₀ hH_pos]; dsimp only [H]; rw [← Real.rpow_add hm_pos]
      rwa [show ((1 : ℝ) / 10 + 6 / 1000000) + (1 : ℝ) / 5 = (3 : ℝ) / 10 + 6 / 1000000 by norm_num]
    have ha2 : (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) ≤ (a : ℝ) ^ (2 : ℕ) :=
      rpow_le_pow_eq (n := 2) hm_pos.le ha_lo_pow (by push_cast; norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ ((2 : ℝ) / 10 - 24 / 1000000) := by positivity
    rw [mul_div_assoc]
    linarith
  have ha_hi_cond : 512 * (a : ℝ) ^ (4 : ℕ) < Δ ^ (5 : ℕ) := by
    have ha4 : (a : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ^ ((4 : ℝ) / 10 + 48 / 1000000) :=
      pow_le_rpow_eq (n := 4) ha_rpos.le hm_pos.le ha_hi_pow (by push_cast; norm_num)
    have hΔ5 : (m : ℝ) ^ ((5 : ℝ) / 10 - 10 / 1000000) ≤ Δ ^ (5 : ℕ) :=
      rpow_le_pow_eq (n := 5) hm_pos.le hΔ_lo (by push_cast; norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ ((5 : ℝ) / 10 - 10 / 1000000) := by positivity
    linarith
  have hdom_base : 256 * Δ ^ (3 : ℕ) < 4 * H * (a : ℝ) ^ (3 : ℕ) := by
    have hHa3 : (m : ℝ) ^ ((1 : ℝ) / 2 - 36 / 1000000) ≤ H * (a : ℝ) ^ (3 : ℕ) := by
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 2 - 36 / 1000000) = H * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; congr 1; norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left ha3_lo hH_pos.le
    have hpos : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 2 - 36 / 1000000) := by positivity
    linarith
  have hspan_lt_step : 1280 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) <
      Δ ^ ((5 : ℝ) / 3) / (6 * (a : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [div_lt_div_iff₀ (pow_pos ha_rpos 3) (by positivity)]
    have hΔ7 : Δ ^ ((7 : ℝ) / 3) ≤ (m : ℝ) ^ ((7 : ℝ) / 30 + 14 / 3000000) :=
      rpow_le_rpow_eq hΔ_pos.le hm_pos.le (by norm_num) hΔ_hi (by norm_num)
    have ha8 : (m : ℝ) ^ ((8 : ℝ) / 30 - 96 / 3000000) ≤ (a : ℝ) ^ ((8 : ℝ) / 3) :=
      rpow_eq_le_rpow hm_pos.le (by norm_num) ha_lo_pow (by norm_num)
    have h78 : 7680 * Δ ^ ((7 : ℝ) / 3) < (a : ℝ) ^ ((8 : ℝ) / 3) := by
      have hpos : (0 : ℝ) < (m : ℝ) ^ ((8 : ℝ) / 30 - 96 / 3000000) := by positivity
      linarith
    have hmul := mul_lt_mul_of_pos_right h78 (by positivity : 0 < Δ ^ ((5 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3))
    have hΔ4 : Δ ^ ((7 : ℝ) / 3) * Δ ^ ((5 : ℝ) / 3) = Δ ^ (4 : ℕ) := by
      rw [← Real.rpow_add hΔ_pos, ← Real.rpow_natCast]; congr 1; push_cast; norm_num
    have ha3 : (a : ℝ) ^ ((8 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3) = (a : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_add ha_rpos, ← Real.rpow_natCast]; congr 1; push_cast; norm_num
    have hlhs : 7680 * Δ ^ ((7 : ℝ) / 3) * (Δ ^ ((5 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3)) =
        1280 * Δ ^ (4 : ℕ) * (6 * (a : ℝ) ^ ((1 : ℝ) / 3)) := by
      calc _ = 1280 * (Δ ^ ((7 : ℝ) / 3) * Δ ^ ((5 : ℝ) / 3)) * (6 * (a : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = _ := by rw [hΔ4]
    have hrhs : (a : ℝ) ^ ((8 : ℝ) / 3) * (Δ ^ ((5 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3)) =
        Δ ^ ((5 : ℝ) / 3) * (a : ℝ) ^ (3 : ℕ) := by
      calc _ = Δ ^ ((5 : ℝ) / 3) * ((a : ℝ) ^ ((8 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = _ := by rw [ha3]
    linarith
  have hma3D4_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ) := by
    have hD4 : D ^ (4 : ℕ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) :=
      pow_le_rpow_eq (n := 4) hD_pos.le hm_pos.le hD_hi (by push_cast; norm_num)
    rw [le_div_iff₀ (pow_pos hD_pos 4)]
    calc (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) * D ^ (4 : ℕ)
        ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) * (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) :=
          mul_le_mul_of_nonneg_left hD4 (by positivity)
      _ = (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) := by
          rw [← Real.rpow_add hm_pos, show ((1 : ℝ) / 10 - 44 / 1000000) + ((12 : ℝ) / 10 + 8 / 1000000) =
            1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      _ ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := mul_le_mul_of_nonneg_left ha3_lo hm_pos.le
  have hsmall_eps : 10 / Δ ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)) := by
    have h1 : 10 / Δ ≤ 10 * (m : ℝ) ^ (-(1 : ℝ) / 10 + 2 / 1000000) := by
      have : 10 / Δ ≤ 10 / (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hΔ_lo
      have hrew : 10 / (m : ℝ) ^ ((1 : ℝ) / 10 - 2 / 1000000) = 10 * (m : ℝ) ^ (-(1 : ℝ) / 10 + 2 / 1000000) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]; congr 2; ring
      linarith
    have h3 : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) / 32 ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)) := by
      rw [show (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)) = ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) / 32 by ring]
      exact div_le_div_of_nonneg_right hma3D4_lo (by norm_num)
    calc 10 / Δ
        ≤ 10 * (m : ℝ) ^ (-(1 : ℝ) / 10 + 2 / 1000000) := h1
      _ ≤ 10 * ((1 : ℝ) / 640 * (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000)) :=
          mul_le_mul_of_nonneg_left hEps_ev (by norm_num)
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) / 32 := by
          have hpos_m : (0 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) := by positivity
          have hrew : 10 * ((1 : ℝ) / 640 * (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000)) =
              (1 : ℝ) / 64 * (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) := by ring
          have hrew2 : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) / 32 =
              (1 : ℝ) / 32 * (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos_m
      _ ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (32 * D ^ (4 : ℕ)) := h3
  have hge100 : (100 : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ) := by
    rw [Real.rpow_zero] at hR1_ev; linarith
  rw [Real.rpow_zero] at hK2_ev hQa_ev hHD2_ev
  rw [one_mul] at hHD2_ev hAD2_ev
  rw [mul_one] at hQa_ev
  set Rmin : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
  set Rmax : ℕ := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
  set Kmax : ℕ := ⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊
  set S_Da : Finset ℕ := (Finset.Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter
    (fun d => d + a ≤ ⌊2 * D⌋₊ ∧ Hit m d ∧ Hit m (d + a))
  let rFn : ℕ → ℕ := fun d =>
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊
  let G : ℤ → Finset ℕ := fun k =>
    (Finset.Icc Rmin Rmax).filter (fun r => ∃ z : ℤ,
      |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
        ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
          (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
            (k : ℝ)) - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20)))
  have hS_ncard : Set.ncard {d : ℕ | ⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧
      (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ d ^ 2 ∣ n) ∧
      (∃ n : ℕ, m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ∧ (d + a) ^ 2 ∣ n)} = S_Da.card := by
    rw [← Set.ncard_coe_finset S_Da]
    congr 1; ext d
    rw [Finset.mem_coe]
    change (⌈D⌉₊ ≤ d ∧ d ≤ ⌊2 * D⌋₊ ∧ d + a ≤ ⌊2 * D⌋₊ ∧ Hit m d ∧ Hit m (d + a)) ↔
      d ∈ (Finset.Icc ⌈D⌉₊ ⌊2 * D⌋₊).filter (fun d => d + a ≤ ⌊2 * D⌋₊ ∧ Hit m d ∧ Hit m (d + a))
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2⟩, h3, h4, h5⟩,
      fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
  have hG_ncard : ∀ k : ℤ,
      Set.ncard {r : ℕ | Rmin ≤ r ∧ r ≤ Rmax ∧ ∃ z : ℤ,
        |((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
          ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
            (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
              (k : ℝ)) - (z : ℝ)| ≤ (m : ℝ) ^ (-((1 : ℝ) / 20))} = (G k).card := by
    intro k
    rw [← Set.ncard_coe_finset (G k)]
    congr 1; ext r
    rw [Finset.mem_coe]
    change (Rmin ≤ r ∧ r ≤ Rmax ∧ _) ↔ r ∈ (Finset.Icc Rmin Rmax).filter _
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hS_Da_mem : ∀ d ∈ S_Da, D ≤ (d : ℝ) ∧ ((d + a : ℕ) : ℝ) ≤ 2 * D ∧ Hit m d ∧ Hit m (d + a) := by
    intro d hd
    have hF := Finset.mem_filter.mp hd
    have hI := Finset.mem_Icc.mp hF.1
    exact ⟨(Nat.le_ceil D).trans (by exact_mod_cast hI.1),
      (by exact_mod_cast hF.2.1 : ((d + a : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans (Nat.floor_le (by positivity)),
      hF.2.2.1, hF.2.2.2⟩
  have hfiber_le2 : ∀ r : ℕ, (S_Da.filter (fun d => rFn d = r)).card ≤ 2 :=
    fun r => fiber_card_le_two S_Da (by omega) hD_pos ha_pos hΔ40 ha_lo_cond ha_hi_cond hdom_base hspan_lt_step hS_Da_mem r
  have hcard_nat : S_Da.card ≤ 2 * ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ), (G k).card := by
    have hsub : S_Da ⊆ (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).biUnion
        (fun k => (G k).biUnion (fun r => S_Da.filter (fun d => rFn d = r))) := by
      intro d hd
      have hF := Finset.mem_filter.mp hd
      have hI := Finset.mem_Icc.mp hF.1
      have hd_ge : D ≤ (d : ℝ) := (Nat.le_ceil D).trans (by exact_mod_cast hI.1)
      have hda_le : ((d + a : ℕ) : ℝ) ≤ 2 * D :=
        (by exact_mod_cast hF.2.1 : ((d + a : ℕ) : ℝ) ≤ (⌊2 * D⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      obtain ⟨hr_lo, hr_hi, k, hk_abs, hpsi_d⟩ :=
        map_valid_rk hm hD_lo hD_hi ha_lo_pow ha_hi_pow hΔ40 ha_le_D4 hsmall_eps hge100
          hK1_ev hK2_ev hQa_ev hHD2_ev hPsi1_ev hPsi3_ev hAD2_ev hd_ge hda_le hF.2.2.1 hF.2.2.2
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk_abs),
        Finset.mem_biUnion.mpr ⟨rFn d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, ⟨(d : ℤ), hpsi_d⟩⟩,
          Finset.mem_filter.mpr ⟨hd, rfl⟩⟩⟩
    calc S_Da.card
        ≤ ((Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).biUnion
            (fun k => (G k).biUnion (fun r => S_Da.filter (fun d => rFn d = r)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
            ((G k).biUnion (fun r => S_Da.filter (fun d => rFn d = r))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ),
            ∑ r ∈ G k, (S_Da.filter (fun d => rFn d = r)).card :=
          Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ), ∑ _r ∈ G k, 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => hfiber_le2 r
      _ = 2 * ∑ k ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ), (G k).card := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.mul_sum, mul_comm _ 2]
  rw [hS_ncard]
  simp_rw [hG_ncard]
  exact_mod_cast hcard_nat

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.h1_proof
