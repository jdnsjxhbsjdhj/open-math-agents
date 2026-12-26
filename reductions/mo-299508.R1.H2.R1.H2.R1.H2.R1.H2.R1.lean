import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2.R1.H2 (Pandey 2024 Section 4 regime
-- m^(21/100) < p <= m^(3/10) / (log m)^130 for k = 5, h = floor(m^(1/5))):
--   (1) Dyadic splitting into blocks (D, 2*D] with Delta = D / m^(1/5), U = (log m)^(5/4);
--   (2) Roth-Nair 2nd divided difference elimination of consecutive tiny gaps a < (1/5)*Delta^(4/3)/H^(1/3);
--   (3) Filaseta-Trifonov 2-step spacing on D_a via exact S_{a,b}(d) identity;
--   (4) Approximate parametrization r_a^* : D_a -> R_a via Roth's differencing R_a(d) = m*a^3/(d^2*(d+a)^2),
--       discarding small gaps a < Delta/U^(3/4) and sparse R_a (< R_0/U^5);
--   (5) Pigeonhole extraction of triples r, r + l1, r + l2 in R_a with 1 <= l1 < l2 <= 5*U^5;
--   (6) Splitting triples by defect |v(r)| <= Vcut (H1: small/medium defects, Pandey Prop 4.2)
--       versus |v(r)| > Vcut (H2: large defects, Pandey Prop 4.3).

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Real Finset
open scoped Topology

/-- Small and medium defect bound for triples in `R_a` (Pandey 2024, Section 4.2). -/
def H1 : Prop :=
  ∃ M0 : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m D a l1 l2 : ℕ, M0 ≤ m →
      let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
      let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))
      let Δ : ℝ := (D : ℝ) / H
      let Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
      (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ) →
      Δ / U ^ ((3 : ℝ) / (4 : ℝ)) ≤ (a : ℝ) → (a : ℝ) ≤ Δ * U →
      1 ≤ l1 → l1 < l2 → (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ) →
      ∀ S : Finset ℕ,
        (∀ r ∈ S, ∃ d0 d1 d2 : ℕ,
          D < d0 ∧ d0 ≤ 2 * D ∧ D < d1 ∧ d1 ≤ 2 * D ∧ D < d2 ∧ d2 ≤ 2 * D ∧
          (∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
            ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊H⌋₊) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤ 10 / Δ ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤ 10 / Δ ∧
          |(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))| ≤ Vcut) →
        (S.card : ℝ) ≤ C * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))

/-- Large defect bound for triples in `R_a` (Pandey 2024, Section 4.3). -/
def H2 : Prop :=
  ∃ M0 : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m D a l1 l2 : ℕ, M0 ≤ m →
      let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
      let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))
      let Δ : ℝ := (D : ℝ) / H
      let Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
      (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ) →
      Δ / U ^ ((3 : ℝ) / (4 : ℝ)) ≤ (a : ℝ) → (a : ℝ) ≤ Δ * U →
      1 ≤ l1 → l1 < l2 → (l2 : ℝ) ≤ 5 * U ^ (5 : ℕ) →
      ∀ S : Finset ℕ,
        (∀ r ∈ S, ∃ d0 d1 d2 : ℕ,
          D < d0 ∧ d0 ≤ 2 * D ∧ D < d1 ∧ d1 ≤ 2 * D ∧ D < d2 ∧ d2 ≤ 2 * D ∧
          (∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
            ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊H⌋₊) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤ 10 / Δ ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤ 10 / Δ ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤ 10 / Δ ∧
          Vcut < |(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))|) →
        (S.card : ℝ) ≤ C * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))

lemma pow_fifth_eq {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ (5 : ℕ) = (m : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

lemma log_gt_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he hm3)
  rwa [Real.log_exp] at h

lemma hit_approx {m D d : ℕ} (hD_pos : 1 ≤ D) (hd_gt : D < d)
    (hhit : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) :
    ∃ q : ℕ, 0 ≤ (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ∧
      (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (D : ℝ) ^ (2 : ℕ) := by
  rcases hhit with ⟨q, hlo, hhi⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  refine ⟨q, ?_, ?_⟩
  · have hlo_r : (m : ℝ) ≤ (q : ℝ) * (d : ℝ) ^ (2 : ℕ) := by exact_mod_cast hlo
    have hdiv : (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (pow_pos hd_pos 2)]; exact hlo_r
    linarith
  · have hhi_r : (q : ℝ) * (d : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) + (⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ : ℝ) := by
      exact_mod_cast hhi
    have hfl : (⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hsub : (q : ℝ) - (m : ℝ) / (d : ℝ) ^ (2 : ℕ) ≤
        (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (d : ℝ) ^ (2 : ℕ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hd_pos 2)]; linarith
    have hsq : (D : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hD_rpos.le (by exact_mod_cast hd_gt.le) 2
    exact hsub.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (pow_pos hD_rpos 2) hsq)

lemma second_diff_identity (m d0 a b : ℝ)
    (hd0 : d0 ≠ 0) (hd1 : d0 + a ≠ 0) (hd2 : d0 + a + b ≠ 0) :
    b * (m / d0 ^ 2) - (a + b) * (m / (d0 + a) ^ 2) + a * (m / (d0 + a + b) ^ 2) =
      m * a * b * (a + b) * (a ^ 2 + a * b + 4 * a * d0 + 2 * b * d0 + 3 * d0 ^ 2) /
        (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + a + b) ^ 2) := by
  field_simp [hd0, hd1, hd2]
  ring

lemma roth_nair_triple_gap {m D d0 d1 d2 : ℕ}
    (hD_pos : 1 ≤ D) (hΔ4 : 4 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) < (D : ℝ))
    (hD2 : 128 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * (D : ℝ) ^ (2 : ℕ) < 3 * (m : ℝ))
    (hd0_gt : D < d0) (hd0_le : d0 ≤ 2 * D)
    (hd1_gt : D < d1) (hd1_le : d1 ≤ 2 * D)
    (hd2_gt : D < d2) (hd2_le : d2 ≤ 2 * D)
    (hh0 : ∃ q : ℕ, m ≤ q * d0 ^ 2 ∧ q * d0 ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh1 : ∃ q : ℕ, m ≤ q * d1 ^ 2 ∧ q * d1 ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh2 : ∃ q : ℕ, m ≤ q * d2 ^ 2 ∧ q * d2 ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (h01 : d0 < d1) (h12 : d1 < d2) :
    (D : ℝ) ^ (4 : ℕ) / (52 * (m : ℝ)) ≤
      ((d1 - d0 : ℕ) : ℝ) * ((d2 - d1 : ℕ) : ℝ) * ((d2 - d0 : ℕ) : ℝ) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hH_nn : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg m) _
    nlinarith
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  rcases hit_approx hD_pos hd0_gt hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos hd1_gt hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  rcases hit_approx hD_pos hd2_gt hh2 with ⟨q2, hq2_lo, hq2_hi⟩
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
  have hd0_rpos : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast (by omega : 0 < d0)
  have hd1_rpos : (0 : ℝ) < (d0 : ℝ) + (a : ℝ) := by linarith
  have hd2_rpos : (0 : ℝ) < (d0 : ℝ) + (a : ℝ) + (b : ℝ) := by linarith
  set E : ℝ := (b : ℝ) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
    ((a : ℝ) + (b : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
    (a : ℝ) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
  have hE_eq : E = (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
      ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
        2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2) /
      ((d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2) :=
    second_diff_identity (m : ℝ) (d0 : ℝ) (a : ℝ) (b : ℝ) hd0_rpos.ne' hd1_rpos.ne' hd2_rpos.ne'
  have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
  have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
  have hd1_le_r : (d0 : ℝ) + (a : ℝ) ≤ 2 * (D : ℝ) := by rw [← hd1_eq]; exact_mod_cast hd1_le
  have hd2_le_r : (d0 : ℝ) + (a : ℝ) + (b : ℝ) ≤ 2 * (D : ℝ) := by rw [← hd2_eq]; exact_mod_cast hd2_le
  have ha_le_D : (a : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show d1 - d0 ≤ D by omega)
  have hb_le_D : (b : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show d2 - d1 ≤ D by omega)
  have hab_le_D : (a : ℝ) + (b : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show a + b ≤ D by omega)
  have hE_lo : 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * (D : ℝ) ^ 4) ≤ E := by
    rw [hE_eq]
    have hnum_ge : 3 * (D : ℝ) ^ 2 ≤
        (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
          2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2 := by
      have hsq : (D : ℝ) ^ 2 ≤ (d0 : ℝ) ^ 2 := pow_le_pow_left₀ hD_rpos.le hd0_ge 2
      have hnn : 0 ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) + 2 * (b : ℝ) * (d0 : ℝ) := by
        positivity
      linarith
    have hden_le : (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 ≤
        64 * (D : ℝ) ^ 6 := by
      have h1 : (d0 : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      have h2 : ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hd1_rpos.le hd1_le_r 2; linarith
      have h3 : ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hd2_rpos.le hd2_le_r 2; linarith
      have h12 : (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 ≤ 16 * (D : ℝ) ^ 4 := by
        have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
      have h123 := mul_le_mul h12 h3 (sq_nonneg _) (by positivity)
      linarith
    have hden_pos : 0 < (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 :=
      by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hfac : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))
    have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ge hfac)
      (by positivity : 0 ≤ 64 * (D : ℝ) ^ 4)
    linarith
  have hE_hi : E ≤ 26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (D : ℝ) ^ 4 := by
    rw [hE_eq]
    have hnum_le : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + 4 * (a : ℝ) * (d0 : ℝ) +
        2 * (b : ℝ) * (d0 : ℝ) + 3 * (d0 : ℝ) ^ 2 ≤ 26 * (D : ℝ) ^ 2 := by
      have h1 : (a : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ ha_rpos.le ha_le_D 2
      have h2 : (a : ℝ) * (b : ℝ) ≤ (D : ℝ) ^ 2 := by
        have := mul_le_mul ha_le_D hb_le_D hb_rpos.le hD_rpos.le; linarith
      have h3 : (a : ℝ) * (d0 : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
        have := mul_le_mul ha_le_D hd0_le_r hd0_rpos.le hD_rpos.le; linarith
      have h4 : (b : ℝ) * (d0 : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
        have := mul_le_mul hb_le_D hd0_le_r hd0_rpos.le hD_rpos.le; linarith
      have h5 : (d0 : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      linarith
    have hden_ge : (D : ℝ) ^ 6 ≤
        (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 := by
      have h1 : (D : ℝ) ^ 2 ≤ (d0 : ℝ) ^ 2 := pow_le_pow_left₀ hD_rpos.le hd0_ge 2
      have h2 : (D : ℝ) ^ 2 ≤ ((d0 : ℝ) + (a : ℝ)) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
      have h3 : (D : ℝ) ^ 2 ≤ ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
      have h12 : (D : ℝ) ^ 4 ≤ (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      linarith
    have hden_pos : 0 < (d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2 :=
      by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hfac : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hnum_le hfac
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hD_rpos 4).le
    have h3 := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ 26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))
    have hrew : (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) * (26 * (D : ℝ) ^ 2) * (D : ℝ) ^ 4 =
        26 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) * (D : ℝ) ^ 6 := by ring
    linarith
  set Nz : ℤ := (b : ℤ) * (q0 : ℤ) - ((a : ℤ) + (b : ℤ)) * (q1 : ℤ) + (a : ℤ) * (q2 : ℤ)
  have hNz_diff : |(Nz : ℝ) - E| ≤ 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) := by
    have hrew : (Nz : ℝ) - E =
        (b : ℝ) * ((q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2) -
        ((a : ℝ) + (b : ℝ)) * ((q1 : ℝ) - (m : ℝ) / (d1 : ℝ) ^ 2) +
        (a : ℝ) * ((q2 : ℝ) - (m : ℝ) / (d2 : ℝ) ^ 2) := by
      dsimp only [Nz, E]; rw [hd1_eq, hd2_eq]; push_cast; ring
    rw [hrew, abs_le]
    set e0 := (q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2
    set e1 := (q1 : ℝ) - (m : ℝ) / (d1 : ℝ) ^ 2
    set e2 := (q2 : ℝ) - (m : ℝ) / (d2 : ℝ) ^ 2
    set Mε := H / (D : ℝ) ^ 2
    have hMε_nn : 0 ≤ Mε := by positivity
    have he0_lo : 0 ≤ e0 := hq0_lo
    have he0_hi : e0 ≤ Mε := hq0_hi
    have he1_lo : 0 ≤ e1 := hq1_lo
    have he1_hi : e1 ≤ Mε := hq1_hi
    have he2_lo : 0 ≤ e2 := hq2_lo
    have he2_hi : e2 ≤ Mε := hq2_hi
    have hb0_lo : 0 ≤ (b : ℝ) * e0 := mul_nonneg hb_rpos.le he0_lo
    have hb0_hi : (b : ℝ) * e0 ≤ (b : ℝ) * Mε := mul_le_mul_of_nonneg_left he0_hi hb_rpos.le
    have hab1_lo : 0 ≤ ((a : ℝ) + (b : ℝ)) * e1 := mul_nonneg (by positivity) he1_lo
    have hab1_hi : ((a : ℝ) + (b : ℝ)) * e1 ≤ ((a : ℝ) + (b : ℝ)) * Mε :=
      mul_le_mul_of_nonneg_left he1_hi (by positivity)
    have ha2_lo : 0 ≤ (a : ℝ) * e2 := mul_nonneg ha_rpos.le he2_lo
    have ha2_hi : (a : ℝ) * e2 ≤ (a : ℝ) * Mε := mul_le_mul_of_nonneg_left he2_hi ha_rpos.le
    constructor <;> linarith
  have herr_lt_E : 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) < E := by
    have hab1 : (1 : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha_pos) (by exact_mod_cast hb_pos)
    have h1 : 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) <
        3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * (D : ℝ) ^ 4) := by
      have hstep : 128 * H * (D : ℝ) ^ 2 < 3 * (m : ℝ) * ((a : ℝ) * (b : ℝ)) := by
        have h3m := mul_le_mul_of_nonneg_left hab1 (by positivity : 0 ≤ 3 * (m : ℝ))
        linarith
      have hmul := mul_lt_mul_of_pos_right hstep (by positivity : 0 < (a : ℝ) + (b : ℝ))
      rw [show 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) =
          128 * H * (D : ℝ) ^ 2 * ((a : ℝ) + (b : ℝ)) / (64 * (D : ℝ) ^ 4) by
            field_simp [hD_rpos.ne']; ring]
      rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 64 * (D : ℝ) ^ 4)]
      linarith
    exact lt_of_lt_of_le h1 hE_lo
  have hNz_ge1 : (1 : ℝ) ≤ (Nz : ℝ) := by
    have hNz_pos : 0 < (Nz : ℝ) := by linarith [(abs_le.mp hNz_diff).1]
    have hzi : (0 : ℤ) < Nz := by exact_mod_cast hNz_pos
    exact_mod_cast (show (1 : ℤ) ≤ Nz by omega)
  have herr_le_half : 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) ≤ (1 : ℝ) / 2 := by
    have h1 : 2 * ((a : ℝ) + (b : ℝ)) * (H / (D : ℝ) ^ 2) ≤ 2 * (D : ℝ) * (H / (D : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * (D : ℝ) * (H / (D : ℝ) ^ 2) = 2 * H / (D : ℝ) := by field_simp [hD_rpos.ne']
    have h3 : 2 * H / (D : ℝ) ≤ (1 : ℝ) / 2 := by rw [div_le_iff₀ hD_rpos]; linarith
    linarith
  have hE_ge_half : (1 : ℝ) / 2 ≤ E := by linarith [(abs_le.mp hNz_diff).2]
  have hmain := hE_ge_half.trans hE_hi
  rw [hab_eq]; push_cast
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 52 * (m : ℝ))]
  rw [le_div_iff₀ (pow_pos hD_rpos 4)] at hmain
  linarith

lemma neg_Sab_identity (m d a b : ℝ)
    (hd0 : d ≠ 0) (hd1 : d + a ≠ 0) (hd2 : d + b ≠ 0) (hd3 : d + a + b ≠ 0) :
    (b - a) * (m / d ^ 2) - (b + a) * (m / (d + a) ^ 2) +
      (b + a) * (m / (d + b) ^ 2) - (b - a) * (m / (d + a + b) ^ 2) =
      m * a * b * (b - a) * (b + a) * (a + b + 2 * d) *
        (a * b + 2 * a * d + 2 * b * d + 2 * d ^ 2) /
      (d ^ 2 * (d + a) ^ 2 * (d + b) ^ 2 * (d + a + b) ^ 2) := by
  field_simp [hd0, hd1, hd2, hd3]
  ring

lemma neg_Sab_bounds {m D Δ d0 a b : ℝ}
    (hm_pos : 0 < m) (hD_rpos : 0 < D) (hΔ_pos : 0 < Δ)
    (hmD5 : m / D ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ))
    (ha_pos : 0 < a) (hb_r_ge_2a : 2 * a ≤ b) (hb_le : b ≤ D / 2)
    (hd0_ge : D ≤ d0) (hd0_le_r : d0 ≤ 2 * D) :
    let E := m * a * b * (b - a) * (b + a) * (a + b + 2 * d0) *
      (a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2) /
      (d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2)
    a * b ^ (3 : ℕ) / (1500 * Δ ^ (5 : ℕ)) ≤ E ∧ E ≤ 130 * a * b ^ (3 : ℕ) / Δ ^ (5 : ℕ) := by
  intro E
  have hb_rpos : 0 < b := by linarith
  have hd0_rpos : 0 < d0 := by linarith
  have hden_pos : 0 < d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by positivity
  constructor
  · have hba_ge : b / 2 ≤ b - a := by linarith
    have hbp_ge : b ≤ b + a := by linarith
    have hlin_ge : 2 * D ≤ a + b + 2 * d0 := by linarith
    have hquad_ge : 2 * D ^ 2 ≤ a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2 := by
      have hsq : D ^ 2 ≤ d0 ^ 2 := pow_le_pow_left₀ hD_rpos.le hd0_ge 2
      have hnn : 0 ≤ a * b + 2 * a * d0 + 2 * b * d0 := by positivity
      linarith
    have hnum_ge : 2 * m * a * b ^ 3 * D ^ 3 ≤
        m * a * b * (b - a) * (b + a) * (a + b + 2 * d0) *
          (a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2) := by
      have h1 : b ^ 2 / 2 ≤ (b - a) * (b + a) := by
        have := mul_le_mul hba_ge hbp_ge hb_rpos.le (by linarith); linarith
      have h2 : 4 * D ^ 3 ≤ (a + b + 2 * d0) * (a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2) := by
        have := mul_le_mul hlin_ge hquad_ge (by positivity) (by linarith); linarith
      have h12 := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ m * a * b)
      linarith
    have hden_le : d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 3000 * D ^ 8 := by
      have h1 : d0 ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      have h2 : (d0 + a) ^ 2 ≤ 9 * D ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (show d0 + a ≤ 3 * D by linarith) 2; linarith
      have h3 : (d0 + b) ^ 2 ≤ 9 * D ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (show d0 + b ≤ 3 * D by linarith) 2; linarith
      have h4 : (d0 + a + b) ^ 2 ≤ 9 * D ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (show d0 + a + b ≤ 3 * D by linarith) 2; linarith
      have h12 : d0 ^ 2 * (d0 + a) ^ 2 ≤ 36 * D ^ 4 := by
        have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
      have h34 : (d0 + b) ^ 2 * (d0 + a + b) ^ 2 ≤ 81 * D ^ 4 := by
        have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      have hD8 : 0 ≤ D ^ 8 := by positivity
      linarith
    have hstep : 2 * m * a * b ^ 3 * D ^ 3 / (3000 * D ^ 8) ≤ E := by
      dsimp only [E]; rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h1 := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ 2 * m * a * b ^ 3 * D ^ 3)
      have h2 := mul_le_mul_of_nonneg_right hnum_ge (by positivity : 0 ≤ 3000 * D ^ 8)
      linarith
    have hlhs : 2 * m * a * b ^ 3 * D ^ 3 / (3000 * D ^ 8) = a * b ^ 3 / (1500 * Δ ^ 5) := by
      have : 2 * m * a * b ^ 3 * D ^ 3 / (3000 * D ^ 8) = (m / D ^ 5) * (a * b ^ 3 / 1500) := by
        field_simp [hD_rpos.ne']; ring
      rw [this, hmD5]; ring
    linarith
  · have hba_le : b - a ≤ b := by linarith
    have hbp_le : b + a ≤ 2 * b := by linarith
    have hlin_le : a + b + 2 * d0 ≤ 5 * D := by linarith
    have hquad_le : a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2 ≤ 13 * D ^ 2 := by
      have h1 : a * b ≤ D ^ 2 := by
        have := mul_le_mul (show a ≤ D by linarith) (show b ≤ D by linarith) hb_rpos.le hD_rpos.le; linarith
      have h2 : a * d0 ≤ D ^ 2 := by
        have := mul_le_mul (show a ≤ D / 2 by linarith) hd0_le_r hd0_rpos.le (by positivity); linarith
      have h3 : b * d0 ≤ D ^ 2 := by
        have := mul_le_mul hb_le hd0_le_r hd0_rpos.le (by positivity); linarith
      have h4 : d0 ^ 2 ≤ 4 * D ^ 2 := by
        have := pow_le_pow_left₀ hd0_rpos.le hd0_le_r 2; linarith
      linarith
    have hnum_le : m * a * b * (b - a) * (b + a) * (a + b + 2 * d0) *
          (a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2) ≤ 130 * m * a * b ^ 3 * D ^ 3 := by
      have h1 : (b - a) * (b + a) ≤ 2 * b ^ 2 := by
        have := mul_le_mul hba_le hbp_le (by positivity) hb_rpos.le; linarith
      have h2 : (a + b + 2 * d0) * (a * b + 2 * a * d0 + 2 * b * d0 + 2 * d0 ^ 2) ≤ 65 * D ^ 3 := by
        have := mul_le_mul hlin_le hquad_le (by positivity) (by positivity); linarith
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ m * a * b)
      linarith
    have hden_ge : D ^ 8 ≤ d0 ^ 2 * (d0 + a) ^ 2 * (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by
      have h1 : D ^ 2 ≤ d0 ^ 2 := pow_le_pow_left₀ hD_rpos.le hd0_ge 2
      have h2 : D ^ 2 ≤ (d0 + a) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
      have h3 : D ^ 2 ≤ (d0 + b) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
      have h4 : D ^ 2 ≤ (d0 + a + b) ^ 2 := pow_le_pow_left₀ hD_rpos.le (by linarith) 2
      have h12 : D ^ 4 ≤ d0 ^ 2 * (d0 + a) ^ 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
      have h34 : D ^ 4 ≤ (d0 + b) ^ 2 * (d0 + a + b) ^ 2 := by
        have := mul_le_mul h3 h4 (by positivity) (by positivity); linarith
      have := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith
    have hstep : E ≤ 130 * m * a * b ^ 3 * D ^ 3 / D ^ 8 := by
      dsimp only [E]; rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hnum_le (by positivity : 0 ≤ D ^ 8)
      have h2 := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 130 * m * a * b ^ 3 * D ^ 3)
      linarith
    have hrhs : 130 * m * a * b ^ 3 * D ^ 3 / D ^ 8 = 130 * a * b ^ 3 / Δ ^ 5 := by
      have : 130 * m * a * b ^ 3 * D ^ 3 / D ^ 8 = (m / D ^ 5) * (130 * a * b ^ 3) := by
        field_simp [hD_rpos.ne']
      rw [this, hmD5]; ring
    linarith

lemma Da_two_step_gap {m D a d0 d2 : ℕ}
    (hm : 1 ≤ m) (hD_pos : 1 ≤ D)
    (hΔ_big : 200000 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) < (D : ℝ))
    (ha_lo : (1 : ℝ) / 5 * ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((4 : ℝ) / 3) /
        ((m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((1 : ℝ) / 3) ≤ (a : ℝ))
    (ha_hi : 2 * (a : ℝ) ≤ (D : ℝ))
    (hD_half : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((5 : ℝ) / 3) ≤ (D : ℝ) / 2)
    (hd0_gt : D < d0) (hd0_le : d0 ≤ 2 * D)
    (hgap : d0 + 2 * a ≤ d2)
    (hh0 : ∃ q : ℕ, m ≤ q * d0 ^ 2 ∧ q * d0 ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh1 : ∃ q : ℕ, m ≤ q * (d0 + a) ^ 2 ∧ q * (d0 + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh2 : ∃ q : ℕ, m ≤ q * d2 ^ 2 ∧ q * d2 ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh3 : ∃ q : ℕ, m ≤ q * (d2 + a) ^ 2 ∧ q * (d2 + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) :
    ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ (5 : ℕ) / (260 * (a : ℝ)) ≤
      ((d2 - d0 : ℕ) : ℝ) ^ (3 : ℕ) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
  have hH_pos : 0 < H := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  set Δ : ℝ := (D : ℝ) / H
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hΔ_gt : 200000 < Δ := by dsimp only [Δ]; rw [lt_div_iff₀ hH_pos]; linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  have ha_nat_pos : 1 ≤ a :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at ha_pos; exact lt_irrefl 0 ha_pos
  set b : ℕ := d2 - d0
  have hb_ge_2a : 2 * a ≤ b := by omega
  have hb_r_ge_2a : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge_2a
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by linarith
  by_cases hb_big : (D : ℝ) / 2 < (b : ℝ)
  · have hpow : Δ ^ (5 : ℕ) ≤ (b : ℝ) ^ (3 : ℕ) := by
      have h1 : Δ ^ ((5 : ℝ) / 3) ≤ (b : ℝ) := le_trans hD_half hb_big.le
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hΔ_pos.le _) h1 3
      have h3 : (Δ ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
      linarith
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_nat_pos
    have hdiv : Δ ^ (5 : ℕ) / (260 * (a : ℝ)) ≤ Δ ^ (5 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ 260 * (a : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hΔ_pos 5).le
      linarith
    exact hdiv.trans hpow
  · have hb_le : (b : ℝ) ≤ (D : ℝ) / 2 := not_lt.mp hb_big
    have hd2_eq : d0 + b = d2 := by omega
    have hd2a_eq : d0 + a + b = d2 + a := by omega
    rcases hit_approx hD_pos hd0_gt hh0 with ⟨q0, hq0_lo, hq0_hi⟩
    rcases hit_approx hD_pos (by omega : D < d0 + a) hh1 with ⟨q1, hq1_lo, hq1_hi⟩
    rcases hit_approx hD_pos (by omega : D < d0 + b) (hd2_eq.symm ▸ hh2) with ⟨q2, hq2_lo, hq2_hi⟩
    rcases hit_approx hD_pos (by omega : D < d0 + a + b) (hd2a_eq.symm ▸ hh3) with ⟨q3, hq3_lo, hq3_hi⟩
    have hd0_ge : (D : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_gt.le
    have hd0_le_r : (d0 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd0_le
    have hd0_rpos : (0 : ℝ) < (d0 : ℝ) := by linarith
    set E : ℝ := ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / (d0 : ℝ) ^ 2) -
      ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ)) ^ 2) +
      ((b : ℝ) + (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (b : ℝ)) ^ 2) -
      ((b : ℝ) - (a : ℝ)) * ((m : ℝ) / ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2)
    have hE_eq : E = (m : ℝ) * (a : ℝ) * (b : ℝ) * ((b : ℝ) - (a : ℝ)) * ((b : ℝ) + (a : ℝ)) *
        ((a : ℝ) + (b : ℝ) + 2 * (d0 : ℝ)) *
        ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ) * (d0 : ℝ) + 2 * (b : ℝ) * (d0 : ℝ) + 2 * (d0 : ℝ) ^ 2) /
        ((d0 : ℝ) ^ 2 * ((d0 : ℝ) + (a : ℝ)) ^ 2 * ((d0 : ℝ) + (b : ℝ)) ^ 2 *
          ((d0 : ℝ) + (a : ℝ) + (b : ℝ)) ^ 2) :=
      neg_Sab_identity (m : ℝ) (d0 : ℝ) (a : ℝ) (b : ℝ)
        hd0_rpos.ne' (by positivity) (by positivity) (by positivity)
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    have hmD5 : (m : ℝ) / (D : ℝ) ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
      rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨hE_lo, hE_hi⟩ := neg_Sab_bounds hm_rpos hD_rpos hΔ_pos hmD5 ha_pos hb_r_ge_2a hb_le hd0_ge hd0_le_r
    rw [← hE_eq] at hE_lo hE_hi
    set Nz : ℤ := ((b : ℤ) - (a : ℤ)) * (q0 : ℤ) - ((b : ℤ) + (a : ℤ)) * (q1 : ℤ) +
      ((b : ℤ) + (a : ℤ)) * (q2 : ℤ) - ((b : ℤ) - (a : ℤ)) * (q3 : ℤ)
    have hNz_diff : |(Nz : ℝ) - E| ≤ 4 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) := by
      have hrew : (Nz : ℝ) - E =
          ((b : ℝ) - (a : ℝ)) * ((q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2) -
          ((b : ℝ) + (a : ℝ)) * ((q1 : ℝ) - (m : ℝ) / ((d0 + a : ℕ) : ℝ) ^ 2) +
          ((b : ℝ) + (a : ℝ)) * ((q2 : ℝ) - (m : ℝ) / ((d0 + b : ℕ) : ℝ) ^ 2) -
          ((b : ℝ) - (a : ℝ)) * ((q3 : ℝ) - (m : ℝ) / ((d0 + a + b : ℕ) : ℝ) ^ 2) := by
        dsimp only [Nz, E]; push_cast; ring
      rw [hrew]
      have hMε_eq : H / (D : ℝ) ^ 2 = 1 / (H * Δ ^ 2) := by
        rw [hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
      set e0 := (q0 : ℝ) - (m : ℝ) / (d0 : ℝ) ^ 2
      set e1 := (q1 : ℝ) - (m : ℝ) / ((d0 + a : ℕ) : ℝ) ^ 2
      set e2 := (q2 : ℝ) - (m : ℝ) / ((d0 + b : ℕ) : ℝ) ^ 2
      set e3 := (q3 : ℝ) - (m : ℝ) / ((d0 + a + b : ℕ) : ℝ) ^ 2
      set Mε := 1 / (H * Δ ^ 2)
      have he0 : 0 ≤ e0 ∧ e0 ≤ Mε := ⟨hq0_lo, hMε_eq ▸ hq0_hi⟩
      have he1 : 0 ≤ e1 ∧ e1 ≤ Mε := ⟨hq1_lo, hMε_eq ▸ hq1_hi⟩
      have he2 : 0 ≤ e2 ∧ e2 ≤ Mε := ⟨hq2_lo, hMε_eq ▸ hq2_hi⟩
      have he3 : 0 ≤ e3 ∧ e3 ≤ Mε := ⟨hq3_lo, hMε_eq ▸ hq3_hi⟩
      have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := by linarith
      have hbp_nn : 0 ≤ (b : ℝ) + (a : ℝ) := by linarith
      have h0_lo : 0 ≤ ((b : ℝ) - (a : ℝ)) * e0 := mul_nonneg hba_nn he0.1
      have h0_hi : ((b : ℝ) - (a : ℝ)) * e0 ≤ ((b : ℝ) - (a : ℝ)) * Mε := mul_le_mul_of_nonneg_left he0.2 hba_nn
      have h1_lo : 0 ≤ ((b : ℝ) + (a : ℝ)) * e1 := mul_nonneg hbp_nn he1.1
      have h1_hi : ((b : ℝ) + (a : ℝ)) * e1 ≤ ((b : ℝ) + (a : ℝ)) * Mε := mul_le_mul_of_nonneg_left he1.2 hbp_nn
      have h2_lo : 0 ≤ ((b : ℝ) + (a : ℝ)) * e2 := mul_nonneg hbp_nn he2.1
      have h2_hi : ((b : ℝ) + (a : ℝ)) * e2 ≤ ((b : ℝ) + (a : ℝ)) * Mε := mul_le_mul_of_nonneg_left he2.2 hbp_nn
      have h3_lo : 0 ≤ ((b : ℝ) - (a : ℝ)) * e3 := mul_nonneg hba_nn he3.1
      have h3_hi : ((b : ℝ) - (a : ℝ)) * e3 ≤ ((b : ℝ) - (a : ℝ)) * Mε := mul_le_mul_of_nonneg_left he3.2 hba_nn
      rw [show 4 * (b : ℝ) / (H * Δ ^ 2) = 4 * (b : ℝ) * Mε by dsimp only [Mε]; ring, abs_le]
      have hMε_nn : 0 ≤ Mε := by positivity
      have hbM_nn : 0 ≤ (b : ℝ) * Mε := mul_nonneg hb_rpos.le hMε_nn
      constructor <;> linarith
    have ha3_lo : Δ ^ (4 : ℕ) / (125 * H) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) ha_lo 3
      have hlhs : ((1 : ℝ) / 5 * Δ ^ ((4 : ℝ) / 3) / H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
          Δ ^ (4 : ℕ) / (125 * H) := by
        rw [div_pow, mul_pow]
        have hΔ3 : (Δ ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
        have hH3 : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
        rw [hΔ3, hH3]; ring
      linarith
    have herr_lt_E : 4 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) < E := by
      have hab2 : 4 * (a : ℝ) ^ 3 ≤ (a : ℝ) * (b : ℝ) ^ 2 := by
        have hsq : 4 * (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hb_r_ge_2a 2; linarith
        have := mul_le_mul_of_nonneg_left hsq ha_pos.le; linarith
      have h1 : 4 * (b : ℝ) / (H * Δ ^ 2) < (a : ℝ) * (b : ℝ) ^ 3 / (1500 * Δ ^ 5) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hstep : 6000 * Δ ^ 3 < H * ((a : ℝ) * (b : ℝ) ^ 2) := by
          have h4a3 : 4 * Δ ^ 4 / (125 * H) ≤ (a : ℝ) * (b : ℝ) ^ 2 := by
            have h4eq : 4 * Δ ^ 4 / (125 * H) = 4 * (Δ ^ 4 / (125 * H)) := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left h4a3 hH_pos.le
          have hrew : H * (4 * Δ ^ 4 / (125 * H)) = 4 * Δ ^ 4 / 125 := by field_simp [hH_pos.ne']
          have hΔ4 : 6000 * Δ ^ 3 < 4 * Δ ^ 4 / 125 := by
            have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ_pos 3
            have hlt : (6000 : ℝ) < 4 * Δ / 125 := by linarith
            have := mul_lt_mul_of_pos_right hlt hΔ3_pos
            have : 4 * Δ / 125 * Δ ^ 3 = 4 * Δ ^ 4 / 125 := by ring
            linarith
          linarith
        have hmul := mul_lt_mul_of_pos_right hstep (by positivity : 0 < (b : ℝ) * Δ ^ 2)
        linarith
      exact lt_of_lt_of_le h1 hE_lo
    have hNz_ge1 : (1 : ℝ) ≤ (Nz : ℝ) := by
      have hNz_pos : 0 < (Nz : ℝ) := by linarith [(abs_le.mp hNz_diff).1]
      have hzi : (0 : ℤ) < Nz := by exact_mod_cast hNz_pos
      exact_mod_cast (show (1 : ℤ) ≤ Nz by omega)
    have herr_le_half : 4 * (b : ℝ) / (H * Δ ^ (2 : ℕ)) ≤ (1 : ℝ) / 2 := by
      have h1 : 4 * (b : ℝ) ≤ 2 * (H * Δ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 * (H * Δ) ≤ (1 : ℝ) / 2 * ((H * Δ) * Δ) := by
        have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ Δ by linarith) (by positivity : 0 ≤ H * Δ)
        linarith
      have : H * Δ ^ 2 = (H * Δ) * Δ := by ring
      rw [this]; linarith
    have hE_ge_half : (1 : ℝ) / 2 ≤ E := by linarith [(abs_le.mp hNz_diff).2]
    have hmain := hE_ge_half.trans hE_hi
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (pow_pos hΔ_pos 5)] at hmain
    linarith

lemma Ra_eq_lincomb (m a : ℕ) (d : ℝ) (hd : d ≠ 0) (hda : d + (a : ℝ) ≠ 0) :
    (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (d ^ (2 : ℕ) * (d + (a : ℝ)) ^ (2 : ℕ)) =
      -(2 * d - (a : ℝ)) * ((m : ℝ) / d ^ 2) +
        (2 * d + 3 * (a : ℝ)) * ((m : ℝ) / (d + (a : ℝ)) ^ 2) := by
  field_simp [hd, hda]
  ring

lemma raStar_approx {m D a d : ℕ}
    (hD_pos : 1 ≤ D) (hΔ40 : 40 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) < (D : ℝ))
    (ha_le : 2 * (a : ℝ) ≤ (D : ℝ))
    (hd_gt : D < d) (hd_le : d ≤ 2 * D)
    (hh0 : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)
    (hh1 : ∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) :
    |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ)| ≤
      10 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (D : ℝ) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  rcases hit_approx hD_pos hd_gt hh0 with ⟨q0, hq0_lo, hq0_hi⟩
  rcases hit_approx hD_pos (by omega : D < d + a) hh1 with ⟨q1, hq1_lo, hq1_hi⟩
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le_r : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd_le
  set val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ))
  set Nz : ℤ := -(2 * (d : ℤ) - (a : ℤ)) * (q0 : ℤ) + (2 * (d : ℤ) + 3 * (a : ℤ)) * (q1 : ℤ)
  have hdist : |val - (Nz : ℝ)| ≤ 10 * H / (D : ℝ) := by
    have hval_eq := Ra_eq_lincomb m a (d : ℝ) hd_rpos.ne' (by positivity)
    have hrew : val - (Nz : ℝ) =
        (2 * (d : ℝ) - (a : ℝ)) * ((q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ 2) -
        (2 * (d : ℝ) + 3 * (a : ℝ)) * ((q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2) := by
      dsimp only [val, Nz]; rw [hval_eq]; push_cast; ring
    rw [hrew]
    set e0 := (q0 : ℝ) - (m : ℝ) / (d : ℝ) ^ 2
    set e1 := (q1 : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2
    set Mε := H / (D : ℝ) ^ 2
    have hMε_nn : 0 ≤ Mε := by positivity
    have h2da_nn : 0 ≤ 2 * (d : ℝ) - (a : ℝ) := by
      have : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
      linarith
    have h2da_le : 2 * (d : ℝ) - (a : ℝ) ≤ 4 * (D : ℝ) := by linarith
    have h2d3a_nn : 0 ≤ 2 * (d : ℝ) + 3 * (a : ℝ) := by positivity
    have h2d3a_le : 2 * (d : ℝ) + 3 * (a : ℝ) ≤ 6 * (D : ℝ) := by linarith
    have h10 : 10 * H / (D : ℝ) = 10 * (D : ℝ) * Mε := by
      dsimp only [Mε]; field_simp [hD_rpos.ne']
    rw [h10, abs_le]
    constructor <;> nlinarith
  have h10_lt : 10 * H / (D : ℝ) < (1 : ℝ) / 4 := by rw [div_lt_iff₀ hD_rpos]; linarith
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
  change |val - (⌊val + (1 : ℝ) / 2⌋₊ : ℝ)| ≤ 10 * H / (D : ℝ)
  rw [hfl_eq]
  exact hdist

lemma Ra_sub_identity (m a d1 d2 : ℝ)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd1a : d1 + a ≠ 0) (hd2a : d2 + a ≠ 0) :
    m * a ^ 3 / (d1 ^ 2 * (d1 + a) ^ 2) - m * a ^ 3 / (d2 ^ 2 * (d2 + a) ^ 2) =
      m * a ^ 3 * (d2 - d1) * (a + d1 + d2) * (a * d1 + a * d2 + d1 ^ 2 + d2 ^ 2) /
        (d1 ^ 2 * d2 ^ 2 * (d1 + a) ^ 2 * (d2 + a) ^ 2) := by
  field_simp [hd1, hd2, hd1a, hd2a]
  ring

lemma Ra_diff_lower {m D a d1 d2 : ℕ}
    (hm : 1 ≤ m) (hD_pos : 1 ≤ D)
    (ha_hi : 2 * (a : ℝ) ≤ (D : ℝ))
    (hd1_gt : D < d1) (hd1_le : d1 ≤ 2 * D)
    (hd2_gt : D < d2) (hd2_le : d2 ≤ 2 * D)
    (h12 : d1 < d2) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    let Δ : ℝ := (D : ℝ) / H
    (a : ℝ) ^ (3 : ℕ) * ((d2 - d1 : ℕ) : ℝ) / (325 * Δ ^ (5 : ℕ)) ≤
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
      (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) := by
  intro H Δ
  have hH_pos : 0 < H := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hd1_ge : (D : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_gt.le
  have hd1_le_r : (d1 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd1_le
  have hd2_ge : (D : ℝ) ≤ (d2 : ℝ) := by exact_mod_cast hd2_gt.le
  have hd2_le_r : (d2 : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hd2_le
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := lt_of_lt_of_le hD_rpos hd1_ge
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := lt_of_lt_of_le hD_rpos hd2_ge
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rw [Ra_sub_identity (m : ℝ) (a : ℝ) (d1 : ℝ) (d2 : ℝ)
    hd1_pos.ne' hd2_pos.ne' (by linarith) (by linarith)]
  have hsub_cast : ((d2 - d1 : ℕ) : ℝ) = (d2 : ℝ) - (d1 : ℝ) := Nat.cast_sub h12.le
  rw [hsub_cast]
  have hsub_pos : 0 < (d2 : ℝ) - (d1 : ℝ) := by
    have : (d1 : ℝ) < (d2 : ℝ) := by exact_mod_cast h12
    linarith
  have hnum_ge : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * (D : ℝ) ^ 3 ≤
      (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) := by
    have h1 : 2 * (D : ℝ) ≤ (a : ℝ) + (d1 : ℝ) + (d2 : ℝ) := by linarith
    have h2 : 2 * (D : ℝ) ^ 2 ≤ (a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2 := by
      have hs1 : (D : ℝ) ^ 2 ≤ (d1 : ℝ) ^ 2 := pow_le_pow_left₀ hD_rpos.le hd1_ge 2
      have hs2 : (D : ℝ) ^ 2 ≤ (d2 : ℝ) ^ 2 := pow_le_pow_left₀ hD_rpos.le hd2_ge 2
      have hnn : 0 ≤ (a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) := by positivity
      linarith
    have h12' : 4 * (D : ℝ) ^ 3 ≤ ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have := mul_le_mul_of_nonneg_left h12'
      (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)))
    linarith
  have hden_le : (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤
      1300 * (D : ℝ) ^ 8 := by
    have h1 : (d1 : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hd1_pos.le hd1_le_r 2; linarith
    have h2 : (d2 : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hd2_pos.le hd2_le_r 2; linarith
    have h3 : ((d1 : ℝ) + (a : ℝ)) ^ 2 ≤ 9 * (D : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (show (d1 : ℝ) + (a : ℝ) ≤ 3 * (D : ℝ) by linarith) 2; linarith
    have h4 : ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤ 9 * (D : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (show (d2 : ℝ) + (a : ℝ) ≤ 3 * (D : ℝ) by linarith) 2; linarith
    have h12' : (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 ≤ 16 * (D : ℝ) ^ 4 := by
      have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity); linarith
    have h34 : ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 ≤ 81 * (D : ℝ) ^ 4 := by
      have := mul_le_mul h3 h4 (sq_nonneg _) (by positivity); linarith
    have h1234 := mul_le_mul h12' h34 (by positivity) (by positivity)
    have hD8 : 0 ≤ (D : ℝ) ^ 8 := by positivity
    linarith
  have hden_pos : 0 < (d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2 :=
    by positivity
  have hmD5 : (m : ℝ) / (D : ℝ) ^ (5 : ℕ) = 1 / Δ ^ (5 : ℕ) := by
    have hm_eq : (m : ℝ) = H ^ (5 : ℕ) := (pow_fifth_eq hm).symm
    have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
    rw [hm_eq, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']
  have hstep : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * (D : ℝ) ^ 3 / (1300 * (D : ℝ) ^ 8) ≤
      (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * ((a : ℝ) + (d1 : ℝ) + (d2 : ℝ)) *
        ((a : ℝ) * (d1 : ℝ) + (a : ℝ) * (d2 : ℝ) + (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2) /
      ((d1 : ℝ) ^ 2 * (d2 : ℝ) ^ 2 * ((d1 : ℝ) + (a : ℝ)) ^ 2 * ((d2 : ℝ) + (a : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * (D : ℝ) ^ 3)
    have h2 := mul_le_mul_of_nonneg_right hnum_ge (by positivity : 0 ≤ 1300 * (D : ℝ) ^ 8)
    linarith
  have hlhs : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * (D : ℝ) ^ 3 / (1300 * (D : ℝ) ^ 8) =
      (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) / (325 * Δ ^ 5) := by
    have : 4 * (m : ℝ) * (a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) * (D : ℝ) ^ 3 / (1300 * (D : ℝ) ^ 8) =
        ((m : ℝ) / (D : ℝ) ^ 5) * ((a : ℝ) ^ 3 * ((d2 : ℝ) - (d1 : ℝ)) / 325) := by
      field_simp [hD_rpos.ne']; ring
    rw [this, hmD5]; ring
  linarith

lemma fiber_card_bound {m D a : ℕ} {F : Finset ℕ}
    (hm : 1 ≤ m) (hD_pos : 1 ≤ D)
    (hΔ_big : 200000 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) < (D : ℝ))
    (ha_lo : (1 : ℝ) / 5 * ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((4 : ℝ) / 3) /
        ((m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((1 : ℝ) / 3) ≤ (a : ℝ))
    (ha_hi : 2 * (a : ℝ) ≤ (D : ℝ))
    (hD_half : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ ((5 : ℝ) / 3) ≤ (D : ℝ) / 2)
    (hF_mem : ∀ d ∈ F, D < d ∧ d ≤ 2 * D ∧
      (∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊) ∧
      (∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊))
    (hF_gap : ∀ d1 ∈ F, ∀ d2 ∈ F, d1 < d2 → d1 + a ≤ d2)
    (hF_same : ∀ d1 ∈ F, ∀ d2 ∈ F,
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ =
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊) :
    (F.card : ℝ) ≤ 100000 * (1 + (((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) / (a : ℝ)) ^ ((8 : ℝ) / 3)) := by
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
  have hH_pos : 0 < H := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  set Δ : ℝ := (D : ℝ) / H
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  by_cases hF2 : F.card ≤ 2
  · have hF_r : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF2
    have hnn : 0 ≤ (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) := by positivity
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
    set step : ℝ := Δ ^ ((5 : ℝ) / 3) / (7 * (a : ℝ) ^ ((1 : ℝ) / 3))
    have hstep_pos : 0 < step := by positivity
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
        have hp0 := hF_mem _ hm0
        have hp2 := hF_mem _ hm2
        have hcube := Da_two_step_gap hm hD_pos hΔ_big ha_lo ha_hi hD_half
          hp0.1 hp0.2.1 (by omega) hp0.2.2.1 hp0.2.2.2 hp2.2.2.1 hp2.2.2.2
        have hstep_cube : step ^ (3 : ℕ) ≤ Δ ^ (5 : ℕ) / (260 * (a : ℝ)) := by
          dsimp only [step]
          rw [div_pow, mul_pow]
          have hΔ5 : (Δ ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
          have ha1 : ((a : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (a : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; norm_num
          rw [hΔ5, ha1, show (7 : ℝ) ^ (3 : ℕ) = 343 by norm_num]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have hgap_ge : step ≤ ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) := by
          have h3 : step ^ (3 : ℕ) ≤ ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) ^ (3 : ℕ) :=
            hstep_cube.trans hcube
          by_contra hlt
          have hlt' : ((l[2 * t + 2] - l[2 * t] : ℕ) : ℝ) < step := not_le.mp hlt
          have := pow_lt_pow_left₀ hlt' (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)
          linarith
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
    have hΔ40 : 40 * H < (D : ℝ) := by linarith
    have happrox1 := raStar_approx hD_pos hΔ40 ha_hi hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2
    have happrox2 := raStar_approx hD_pos hΔ40 ha_hi hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2
    have hsame_r : (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ) =
        (⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) +
        (1 : ℝ) / 2⌋₊ : ℝ) := by exact_mod_cast hF_same d1 hd1_F d2 hd2_F
    have hRa_diff_le :
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ≤ 20 / Δ := by
      have hrew : 10 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) / (D : ℝ) = 10 / Δ := by
        dsimp only [Δ, H]; field_simp [hH_pos.ne', hD_rpos.ne']
      rw [hrew] at happrox1 happrox2
      have h20 : 20 / Δ = 10 / Δ + 10 / Δ := by ring
      linarith [(abs_le.mp happrox1).2, (abs_le.mp happrox2).1, hsame_r, h20]
    have hRa_diff_ge : (a : ℝ) ^ (3 : ℕ) * ((d2 - d1 : ℕ) : ℝ) / (325 * Δ ^ (5 : ℕ)) ≤
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) :=
      Ra_diff_lower hm hD_pos ha_hi hp1.1 hp1.2.1 hp2.1 hp2.2.1 hd1_lt_d2
    have hspan_hi : ((d2 - d1 : ℕ) : ℝ) ≤ 6500 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) := by
      have hcomb := hRa_diff_ge.trans hRa_diff_le
      rw [div_le_div_iff₀ (by positivity) hΔ_pos] at hcomb
      rw [le_div_iff₀ (pow_pos ha_pos 3)]
      have : Δ ^ 5 = Δ * Δ ^ 4 := by ring
      rw [this] at hcomb
      have hcomb' : ((a : ℝ) ^ (3 : ℕ) * ((d2 - d1 : ℕ) : ℝ)) * Δ ≤ (6500 * Δ ^ (4 : ℕ)) * Δ := by linarith
      have := le_of_mul_le_mul_right hcomb' hΔ_pos
      linarith
    have hs_le : (s : ℝ) ≤ 45500 * (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) := by
      have h1 : (s : ℝ) * step ≤ 6500 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) := hspan_lo.trans hspan_hi
      have hdiv : (s : ℝ) ≤ 6500 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) / step :=
        (le_div_iff₀ hstep_pos).mpr h1
      have hrew : 6500 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) / step ≤
          45500 * (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) := by
        dsimp only [step]
        rw [Real.div_rpow hΔ_pos.le ha_pos.le]
        have hΔ_r : Δ ^ (4 : ℕ) / Δ ^ ((5 : ℝ) / 3) = Δ ^ ((7 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_sub hΔ_pos]; norm_num
        have hΔ_le : Δ ^ ((7 : ℝ) / 3) ≤ Δ ^ ((8 : ℝ) / 3) := by
          have hΔ_ge1 : (1 : ℝ) ≤ Δ := by
            dsimp only [Δ]; rw [le_div_iff₀ hH_pos]; linarith
          exact Real.rpow_le_rpow_of_exponent_le hΔ_ge1 (by norm_num)
        have ha_r : (a : ℝ) ^ ((1 : ℝ) / 3) / (a : ℝ) ^ (3 : ℕ) = ((a : ℝ) ^ ((8 : ℝ) / 3))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_sub ha_pos, ← Real.rpow_neg ha_pos.le]; norm_num
        have hstep_eq : 6500 * Δ ^ (4 : ℕ) / (a : ℝ) ^ (3 : ℕ) /
              (Δ ^ ((5 : ℝ) / 3) / (7 * (a : ℝ) ^ ((1 : ℝ) / 3))) =
            45500 * (Δ ^ (4 : ℕ) / Δ ^ ((5 : ℝ) / 3)) * ((a : ℝ) ^ ((1 : ℝ) / 3) / (a : ℝ) ^ (3 : ℕ)) := by
          field_simp [hΔ_pos.ne', ha_pos.ne']; ring
        rw [hstep_eq, hΔ_r, ha_r]
        have h1 : 45500 * Δ ^ ((7 : ℝ) / 3) * ((a : ℝ) ^ ((8 : ℝ) / 3))⁻¹ ≤
            45500 * Δ ^ ((8 : ℝ) / 3) * ((a : ℝ) ^ ((8 : ℝ) / 3))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) (by positivity)
        have h2 : 45500 * Δ ^ ((8 : ℝ) / 3) * ((a : ℝ) ^ ((8 : ℝ) / 3))⁻¹ =
            45500 * (Δ ^ ((8 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3)) := by
          rw [mul_assoc, ← div_eq_mul_inv]
        linarith
      exact hdiv.trans hrew
    have hF_le : (F.card : ℝ) ≤ 2 * (s : ℝ) + 2 := by
      exact_mod_cast (show F.card ≤ 2 * s + 2 by omega)
    linarith

lemma pigeonhole_triples {Rset : Finset ℕ} {R0 W : ℝ}
    (hW1 : 1 ≤ W) (hR0_big : 100 * W ≤ R0)
    (hbound : ∀ r ∈ Rset, (r : ℝ) ≤ R0 + 1)
    (hdense : R0 / W ≤ (Rset.card : ℝ)) :
    ∃ l1 l2 : ℕ, 1 ≤ l1 ∧ l1 < l2 ∧ (l2 : ℝ) ≤ 5 * W ∧
      (Rset.card : ℝ) ≤ 100 * W ^ (2 : ℕ) *
        ((Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card : ℝ) := by
  classical
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set N : ℕ := Rset.card
  have hN_ge : 100 ≤ (N : ℝ) := le_trans ((le_div_iff₀ hW_pos).mpr (by linarith)) hdense
  have hN_nat : 100 ≤ N := by exact_mod_cast hN_ge
  set l : List ℕ := Rset.sort (· ≤ ·)
  have hl_len : l.length = N := Finset.length_sort (· ≤ ·)
  have hl_strict : l.Pairwise (· < ·) := (Finset.sortedLT_sort Rset).pairwise
  have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ Rset :=
    fun i hi => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hl_mono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hl_strict i j hi hj hij
  set gap1 : ℕ → ℕ := fun i => if hi : i + 1 < l.length then l[i + 1] - l[i] else 0
  set gap2 : ℕ → ℕ := fun i => if hi : i + 2 < l.length then l[i + 2] - l[i] else 0
  have hsum_gap2 : (∑ i ∈ Finset.range (N - 2), (gap2 i : ℝ)) ≤ 2 * (R0 + 1) := by
    have htel : ∀ k (hk : k ≤ N - 2),
        ∑ i ∈ Finset.range k, (gap2 i : ℝ) ≤
          (l[k]'(by omega) : ℝ) + (l[k + 1]'(by omega) : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp; positivity
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ]
        have hih := ih (by omega)
        have hk2 : k + 2 < l.length := by omega
        have hle : l[k]'(by omega) ≤ l[k + 2]'hk2 := (hl_mono k (k + 2) _ _ (by omega)).le
        have hgk : gap2 k = l[k + 2]'hk2 - l[k]'(by omega) := by simp [gap2, hk2]
        rw [hgk]
        have hsub : ((l[k + 2]'hk2 - l[k]'(by omega) : ℕ) : ℝ) =
            (l[k + 2]'hk2 : ℝ) - (l[k]'(by omega) : ℝ) := Nat.cast_sub hle
        rw [hsub]; linarith
    have h1 := htel (N - 2) le_rfl
    have hb1 := hbound _ (hl_mem (N - 2) (by omega))
    have hb2 := hbound _ (hl_mem (N - 2 + 1) (by omega))
    linarith
  set K : ℕ := ⌊5 * W⌋₊
  have hK_le : (K : ℝ) ≤ 5 * W := Nat.floor_le (by positivity)
  have hK_gt : 5 * W < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  set good : Finset ℕ := (Finset.range (N - 2)).filter (fun i => gap2 i ≤ K)
  set bad : Finset ℕ := (Finset.range (N - 2)).filter (fun i => ¬ (gap2 i ≤ K))
  have hpart : good.card + bad.card = N - 2 := by
    simpa [good, bad] using Finset.sum_filter_add_sum_filter_not (Finset.range (N - 2))
      (fun i => gap2 i ≤ K) (fun _ => (1 : ℕ))
  have hbad_le : (bad.card : ℝ) * ((K : ℝ) + 1) ≤ 2 * (R0 + 1) := by
    have h1 : (bad.card : ℝ) * ((K : ℝ) + 1) ≤ ∑ i ∈ bad, (gap2 i : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      have hgt : K < gap2 i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      exact_mod_cast (show K + 1 ≤ gap2 i by omega)
    have h2 : ∑ i ∈ bad, (gap2 i : ℝ) ≤ ∑ i ∈ Finset.range (N - 2), (gap2 i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    exact (h1.trans h2).trans hsum_gap2
  have hbad_frac : (bad.card : ℝ) ≤ (45 : ℝ) / 100 * (N : ℝ) := by
    have h2R0 : 2 * (R0 + 1) ≤ (21 : ℝ) / 10 * R0 := by linarith
    have hR0_le : R0 ≤ W * (N : ℝ) := by
      have := (div_le_iff₀ hW_pos).mp hdense; linarith
    have hmul : (bad.card : ℝ) * (5 * W) ≤ (21 : ℝ) / 10 * (W * (N : ℝ)) := by
      have hstep := mul_le_mul_of_nonneg_left hK_gt.le (Nat.cast_nonneg (α := ℝ) bad.card)
      linarith
    nlinarith
  have hgood_ge : (N : ℝ) / 2 ≤ (good.card : ℝ) := by
    have hpart_r : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) - 2 := by
      have h1 : (good.card : ℝ) + (bad.card : ℝ) = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hpart
      have h2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ N)
      linarith
    linarith
  set P : Finset (ℕ × ℕ) := (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)
  let pairMap : ℕ → ℕ × ℕ := fun i => (gap1 i, gap2 i)
  have hmaps : ∀ i ∈ good, pairMap i ∈ P := by
    intro i hi
    have hi_r := Finset.mem_filter.mp hi
    have hi_lt : i < N - 2 := Finset.mem_range.mp hi_r.1
    have h1_lt : i + 1 < l.length := by omega
    have h2_lt : i + 2 < l.length := by omega
    have hlt01 : l[i]'(by omega) < l[i + 1]'h1_lt := hl_mono i (i + 1) _ _ (by omega)
    have hlt12 : l[i + 1]'h1_lt < l[i + 2]'h2_lt := hl_mono (i + 1) (i + 2) _ _ (by omega)
    have hg1 : gap1 i = l[i + 1]'h1_lt - l[i]'(by omega) := by simp [gap1, h1_lt]
    have hg2 : gap2 i = l[i + 2]'h2_lt - l[i]'(by omega) := by simp [gap2, h2_lt]
    have hg2_le : gap2 i ≤ K := hi_r.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only [pairMap]; omega
  have hgood_pos : 0 < good.card := by
    have : (0 : ℝ) < (good.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨p0, hp0_mem, hp0_max⟩ := Finset.exists_max_image (good.image pairMap)
    (fun p => (good.filter (fun i => pairMap i = p)).card) ((Finset.card_pos.mp hgood_pos).image pairMap)
  obtain ⟨i0, hi0_good, hp0_eq⟩ := Finset.mem_image.mp hp0_mem
  have hcard_le : good.card ≤
      (good.image pairMap).card * (good.filter (fun i => pairMap i = p0)).card := by
    rw [Finset.card_eq_sum_card_image pairMap good]
    calc
      ∑ p ∈ good.image pairMap, (good.filter (fun i => pairMap i = p)).card
          ≤ ∑ _p ∈ good.image pairMap, (good.filter (fun i => pairMap i = p0)).card :=
            Finset.sum_le_sum fun p hp => hp0_max p hp
      _ = (good.image pairMap).card * (good.filter (fun i => pairMap i = p0)).card := by
            rw [Finset.sum_const, smul_eq_mul]
  have himg_le : (good.image pairMap).card ≤ K * K := by
    have hsub : good.image pairMap ⊆ P := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact hmaps i hi
    have hPcard : P.card = K * K := by
      rw [Finset.card_product, Nat.card_Icc]; simp
    exact (Finset.card_le_card hsub).trans hPcard.le
  rcases p0 with ⟨l1, l2⟩
  have hl12_props : 1 ≤ l1 ∧ l1 < l2 ∧ l2 ≤ K := by
    have hi0_r := Finset.mem_filter.mp hi0_good
    have hi0_lt : i0 < N - 2 := Finset.mem_range.mp hi0_r.1
    have h1_lt : i0 + 1 < l.length := by omega
    have h2_lt : i0 + 2 < l.length := by omega
    have hlt01 : l[i0]'(by omega) < l[i0 + 1]'h1_lt := hl_mono i0 (i0 + 1) _ _ (by omega)
    have hlt12 : l[i0 + 1]'h1_lt < l[i0 + 2]'h2_lt := hl_mono (i0 + 1) (i0 + 2) _ _ (by omega)
    have hg1 : gap1 i0 = l[i0 + 1]'h1_lt - l[i0]'(by omega) := by simp [gap1, h1_lt]
    have hg2 : gap2 i0 = l[i0 + 2]'h2_lt - l[i0]'(by omega) := by simp [gap2, h2_lt]
    have heq1 : l1 = gap1 i0 := (Prod.mk.inj hp0_eq).1.symm
    have heq2 : l2 = gap2 i0 := (Prod.mk.inj hp0_eq).2.symm
    have hg2_le : gap2 i0 ≤ K := hi0_r.2
    omega
  set fib := good.filter (fun i => pairMap i = (l1, l2))
  let toR : ℕ → ℕ := fun i => if hi : i < l.length then l[i] else 0
  have hfib_le : fib.card ≤ (Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card := by
    refine Finset.card_le_card_of_injOn toR ?_ ?_
    · intro i hi
      have hif := Finset.mem_filter.mp hi
      have hi_lt : i < N - 2 := Finset.mem_range.mp (Finset.mem_filter.mp hif.1).1
      have h0_lt : i < l.length := by omega
      have h1_lt : i + 1 < l.length := by omega
      have h2_lt : i + 2 < l.length := by omega
      have hlt01 : l[i]'h0_lt < l[i + 1]'h1_lt := hl_mono i (i + 1) _ _ (by omega)
      have hlt12 : l[i + 1]'h1_lt < l[i + 2]'h2_lt := hl_mono (i + 1) (i + 2) _ _ (by omega)
      have hg1 : gap1 i = l[i + 1]'h1_lt - l[i]'h0_lt := by simp [gap1, h1_lt]
      have hg2 : gap2 i = l[i + 2]'h2_lt - l[i]'h0_lt := by simp [gap2, h2_lt]
      have heq1 : gap1 i = l1 := (Prod.mk.inj hif.2).1
      have heq2 : gap2 i = l2 := (Prod.mk.inj hif.2).2
      rw [show toR i = l[i]'h0_lt from dif_pos h0_lt]
      show l[i]'h0_lt ∈ Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)
      rw [Finset.mem_filter]
      refine ⟨hl_mem i h0_lt, ?_, ?_⟩
      · have : l[i]'h0_lt + l1 = l[i + 1]'h1_lt := by omega
        rw [this]; exact hl_mem (i + 1) h1_lt
      · have : l[i]'h0_lt + l2 = l[i + 2]'h2_lt := by omega
        rw [this]; exact hl_mem (i + 2) h2_lt
    · intro i hi j hj hij
      have hi_lt : i < l.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega
      have hj_lt : j < l.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1; omega
      have h1 : toR i = l[i]'hi_lt := dif_pos hi_lt
      have h2 : toR j = l[j]'hj_lt := dif_pos hj_lt
      rw [h1, h2] at hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (hl_mono i j hi_lt hj_lt hlt).ne
      · exact heq
      · exact absurd hij.symm (hl_mono j i hj_lt hi_lt hgt).ne
  refine ⟨l1, l2, hl12_props.1, hl12_props.2.1, le_trans (by exact_mod_cast hl12_props.2.2) hK_le, ?_⟩
  have hgood_le_rt : (good.card : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) *
      ((Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card : ℝ) := by
    have hnat : good.card ≤ (K * K) * (Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card :=
      hcard_le.trans (Nat.mul_le_mul himg_le hfib_le)
    have hr : (good.card : ℝ) ≤ ((K : ℝ) * (K : ℝ)) *
        ((Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card : ℝ) := by exact_mod_cast hnat
    linarith [sq (K : ℝ)]
  have hK2_le : (K : ℝ) ^ (2 : ℕ) ≤ 25 * W ^ (2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
    linarith [show (5 * W) ^ (2 : ℕ) = 25 * W ^ (2 : ℕ) by ring]
  have hmul := mul_le_mul_of_nonneg_right hK2_le
    (Nat.cast_nonneg (α := ℝ) (Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)).card)
  linarith

lemma tendsto_log_rpow_div_rpow (p q : ℝ) (hq : 0 < q) :
    Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ p / (m : ℝ) ^ q) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ p / x ^ q) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop p hq).tendsto_div_nhds_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

open Classical in
lemma Dset_card_le_sum_Dgap {m D : ℕ}
    (hm : 3 ≤ m) (hD_pos : 1 ≤ D)
    (hΔ4 : 4 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) < (D : ℝ))
    (hD2 : 128 * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) * (D : ℝ) ^ (2 : ℕ) < 3 * (m : ℝ)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))
    let Δ : ℝ := (D : ℝ) / H
    let Dset : Finset ℕ := (Finset.Ioc D (2 * D)).filter (fun d =>
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊H⌋₊)
    let Dgap : ℕ → Finset ℕ := fun a =>
      Dset.filter (fun d => d + a ∈ Dset ∧ ∀ x ∈ Dset, ¬ (d < x ∧ x < d + a))
    (Dset.card : ℝ) ≤ 2 + 2 * H / U +
      2 * ∑ a ∈ Finset.Icc ⌈(1 : ℝ) / 5 * Δ ^ ((4 : ℝ) / 3) / H ^ ((1 : ℝ) / 3)⌉₊ ⌊Δ * U⌋₊,
        ((Dgap a).card : ℝ) := by
  intro H U Δ Dset Dgap
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hL_gt1 : 1 < Real.log (m : ℝ) := log_gt_one_of_three_le hm
  have hU_pos : 0 < U := Real.rpow_pos_of_pos (lt_trans zero_lt_one hL_gt1) _
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  set G0 : ℝ := (1 : ℝ) / 5 * Δ ^ ((4 : ℝ) / 3) / H ^ ((1 : ℝ) / 3)
  set Alo : ℕ := ⌈G0⌉₊
  set Ahi : ℕ := ⌊Δ * U⌋₊
  set N : ℕ := Dset.card
  by_cases hN2 : N ≤ 2
  · have hN_r : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc Alo Ahi, ((Dgap a).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hHU_nn : 0 ≤ H / U := by positivity
    have hHU2 : 2 * H / U = 2 * (H / U) := by ring
    linarith
  · have hN2' : 2 < N := not_le.mp hN2
    set l : List ℕ := Dset.sort (· ≤ ·)
    have hl_len : l.length = N := Finset.length_sort (· ≤ ·)
    have hl_strict : l.Pairwise (· < ·) := (Finset.sortedLT_sort Dset).pairwise
    have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ Dset :=
      fun i hi => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hl_mono : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
      fun i j hi hj hij => List.pairwise_iff_getElem.mp hl_strict i j hi hj hij
    set g : ℕ → ℕ := fun i => if hi : i + 1 < l.length then l[i + 1] - l[i] else 0
    set small : Finset ℕ := (Finset.range (N - 1)).filter (fun i => g i < Alo)
    set large : Finset ℕ := (Finset.range (N - 1)).filter (fun i => ¬ (g i < Alo))
    have hpart1 : small.card + large.card = N - 1 := by
      simpa [small, large] using Finset.sum_filter_add_sum_filter_not (Finset.range (N - 1))
        (fun i => g i < Alo) (fun _ => (1 : ℕ))
    have hsmall_le : small.card ≤ large.card + 1 := by
      have herase : (small.erase (N - 2)).card ≤ large.card := by
        refine Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_
        · intro i hi
          have hi_ne : i ≠ N - 2 := (Finset.mem_erase.mp hi).1
          have hi_s := Finset.mem_filter.mp (Finset.mem_erase.mp hi).2
          have hi_lt : i < N - 1 := Finset.mem_range.mp hi_s.1
          have hi2 : i + 2 < l.length := by omega
          show i + 1 ∈ large
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          intro hlt_next
          have hgi_lt : (g i : ℝ) < G0 := Nat.lt_ceil.mp hi_s.2
          have hgn_lt : (g (i + 1) : ℝ) < G0 := Nat.lt_ceil.mp hlt_next
          have h01 : l[i]'(by omega) < l[i + 1]'(by omega) := hl_mono i (i + 1) _ _ (by omega)
          have h12 : l[i + 1]'(by omega) < l[i + 2]'hi2 := hl_mono (i + 1) (i + 2) _ _ (by omega)
          have hgi_eq : g i = l[i + 1]'(by omega) - l[i]'(by omega) := by
            simp [g, show i + 1 < l.length by omega]
          have hgn_eq : g (i + 1) = l[i + 2]'hi2 - l[i + 1]'(by omega) := by simp [g, hi2]
          have hmem0 := Finset.mem_filter.mp (hl_mem i (by omega))
          have hmem1 := Finset.mem_filter.mp (hl_mem (i + 1) (by omega))
          have hmem2 := Finset.mem_filter.mp (hl_mem (i + 2) hi2)
          have htriple := roth_nair_triple_gap hD_pos hΔ4 hD2
            (Finset.mem_Ioc.mp hmem0.1).1 (Finset.mem_Ioc.mp hmem0.1).2
            (Finset.mem_Ioc.mp hmem1.1).1 (Finset.mem_Ioc.mp hmem1.1).2
            (Finset.mem_Ioc.mp hmem2.1).1 (Finset.mem_Ioc.mp hmem2.1).2
            hmem0.2 hmem1.2 hmem2.2 h01 h12
          have hadd : l[i + 2]'hi2 - l[i]'(by omega) = g i + g (i + 1) := by omega
          rw [hadd, ← hgi_eq, ← hgn_eq] at htriple
          push_cast at htriple
          have hG0_nn : 0 ≤ G0 := by positivity
          have hprod_lt : (g i : ℝ) * (g (i + 1) : ℝ) * ((g i : ℝ) + (g (i + 1) : ℝ)) < 2 * G0 ^ (3 : ℕ) := by
            have h1 := mul_lt_mul'' hgi_lt hgn_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have h2 : (g i : ℝ) + (g (i + 1) : ℝ) < 2 * G0 := by linarith
            have h3 := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
            linarith [show G0 * G0 * (2 * G0) = 2 * G0 ^ (3 : ℕ) by ring]
          have h2G0 : 2 * G0 ^ (3 : ℕ) = 2 / 125 * ((D : ℝ) ^ (4 : ℕ) / (m : ℝ)) := by
            dsimp only [G0]; rw [div_pow, mul_pow]
            have hΔ4p : (Δ ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (4 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
            have hH1p : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
            rw [hΔ4p, hH1p, (pow_fifth_eq hm1).symm, hD_eq, mul_pow]
            field_simp [hH_pos.ne', hΔ_pos.ne']; ring
          have hDm_pos : 0 < (D : ℝ) ^ (4 : ℕ) / (m : ℝ) := by positivity
          have h152 : (D : ℝ) ^ (4 : ℕ) / (52 * (m : ℝ)) = (1 / 52) * ((D : ℝ) ^ (4 : ℕ) / (m : ℝ)) := by ring
          linarith
        · intro i _ j _ hij; dsimp only at hij; omega
      have hcard_er : small.card ≤ (small.erase (N - 2)).card + 1 := by
        by_cases hm' : N - 2 ∈ small
        · rw [Finset.card_erase_of_mem hm']; omega
        · rw [Finset.erase_eq_of_notMem hm']; omega
      omega
    set mid : Finset ℕ := large.filter (fun i => g i ≤ Ahi)
    set huge : Finset ℕ := large.filter (fun i => ¬ (g i ≤ Ahi))
    have hpart2 : mid.card + huge.card = large.card := by
      simpa [mid, huge] using Finset.sum_filter_add_sum_filter_not large
        (fun i => g i ≤ Ahi) (fun _ => (1 : ℕ))
    have hhuge_le : (huge.card : ℝ) ≤ H / U := by
      have htel : ∀ k (hk : k ≤ N - 1),
          ∑ i ∈ Finset.range k, (g i : ℝ) = (l[k]'(by omega) : ℝ) - (l[0]'(by omega) : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have hk1 : k + 1 < l.length := by omega
          have hlt : l[k]'(by omega) < l[k + 1]'hk1 := hl_mono k (k + 1) _ _ (by omega)
          rw [show g k = l[k + 1]'hk1 - l[k]'(by omega) by simp [g, hk1]]
          have hsub : ((l[k + 1]'hk1 - l[k]'(by omega) : ℕ) : ℝ) =
              (l[k + 1]'hk1 : ℝ) - (l[k]'(by omega) : ℝ) := Nat.cast_sub hlt.le
          rw [hsub]; ring
      have hsum_le_D : ∑ i ∈ Finset.range (N - 1), (g i : ℝ) ≤ (D : ℝ) := by
        rw [htel (N - 1) le_rfl]
        have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hl_mem 0 (by omega))).1).1
        have hhi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hl_mem (N - 1) (by omega))).1).2
        have hlo_r : (D : ℝ) ≤ (l[0]'(by omega) : ℝ) := by exact_mod_cast hlo.le
        have hhi_r : (l[N - 1]'(by omega) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hhi
        linarith
      have h1 : (huge.card : ℝ) * (Δ * U) ≤ ∑ i ∈ huge, (g i : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hgt : Ahi < g i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hge : (Ahi : ℝ) + 1 ≤ (g i : ℝ) := by exact_mod_cast (show Ahi + 1 ≤ g i by omega)
        have hfl : Δ * U < (Ahi : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have h2 : ∑ i ∈ huge, (g i : ℝ) ≤ ∑ i ∈ Finset.range (N - 1), (g i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun _ _ _ => by positivity)
      have h3 : (huge.card : ℝ) * (Δ * U) ≤ H * Δ := by
        have := (h1.trans h2).trans hsum_le_D
        rwa [hD_eq] at this
      rw [le_div_iff₀ hU_pos]
      have hmul : ((huge.card : ℝ) * U) * Δ ≤ H * Δ := by linarith
      exact le_of_mul_le_mul_right hmul hΔ_pos
    have hmid_le : mid.card ≤ ∑ a ∈ Finset.Icc Alo Ahi, (Dgap a).card := by
      have hdecomp : mid.card = ∑ a ∈ Finset.Icc Alo Ahi, (mid.filter (fun i => g i = a)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro hi
            have hi_m := Finset.mem_filter.mp hi
            have hi_l := Finset.mem_filter.mp hi_m.1
            exact ⟨g i, ⟨Nat.le_of_not_lt hi_l.2, hi_m.2⟩, hi, rfl⟩
          · rintro ⟨_, _, hi, _⟩; exact hi
        · intro a _ b _ hab
          simp only [Function.onFun, Finset.disjoint_left]; intro i hia hib
          exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
      rw [hdecomp]
      refine Finset.sum_le_sum fun a _ => ?_
      let toD : ℕ → ℕ := fun i => if hi : i < l.length then l[i] else 0
      refine Finset.card_le_card_of_injOn toD ?_ ?_
      · intro i hi
        have hif := Finset.mem_filter.mp hi
        have hi_lt : i < N - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hif.1).1).1
        have h0_lt : i < l.length := by omega
        have h1_lt : i + 1 < l.length := by omega
        have hlt : l[i]'h0_lt < l[i + 1]'h1_lt := hl_mono i (i + 1) _ _ (by omega)
        have hgi : g i = l[i + 1]'h1_lt - l[i]'h0_lt := by simp [g, h1_lt]
        have hadd : l[i]'h0_lt + a = l[i + 1]'h1_lt := by have := hif.2; omega
        rw [show toD i = l[i]'h0_lt from dif_pos h0_lt]
        show l[i]'h0_lt ∈ Dgap a
        dsimp only [Dgap]; rw [Finset.mem_filter]
        refine ⟨hl_mem i h0_lt, hadd ▸ hl_mem (i + 1) h1_lt, ?_⟩
        intro x hx ⟨hx_gt, hx_lt⟩
        rw [hadd] at hx_lt
        have hx_l : x ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_l
        rcases lt_or_ge j (i + 1) with hj_lt | hj_ge
        · rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hj_lti
          · omega
          · have := hl_mono j i hj h0_lt hj_lti; omega
        · rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
          · omega
          · have := hl_mono (i + 1) j h1_lt hj hj_gt; omega
      · intro i hi j hj hij
        have hi_lt : i < l.length := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
          omega
        have hj_lt : j < l.length := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
          omega
        have h1 : toD i = l[i]'hi_lt := dif_pos hi_lt
        have h2 : toD j = l[j]'hj_lt := dif_pos hj_lt
        rw [h1, h2] at hij
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact absurd hij (hl_mono i j hi_lt hj_lt hlt).ne
        · exact heq
        · exact absurd hij.symm (hl_mono j i hj_lt hi_lt hgt).ne
    have hN_r : (N : ℝ) ≤ 2 + 2 * ((mid.card : ℝ) + (huge.card : ℝ)) := by
      exact_mod_cast (show N ≤ 2 + 2 * (mid.card + huge.card) by omega)
    have hmid_r : (mid.card : ℝ) ≤ ∑ a ∈ Finset.Icc Alo Ahi, ((Dgap a).card : ℝ) := by
      exact_mod_cast hmid_le
    have hHU2 : 2 * H / U = 2 * (H / U) := by ring
    linarith

open Classical in
lemma dyadic_dense_term {m D a : ℕ} {C1 C2 : ℝ}
    {Dgap : Finset ℕ} {Rset : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 1 ≤ D)
    (hm_log2 : 2 ≤ Real.log (m : ℝ))
    (hm_U9 : 100 * (Real.log (m : ℝ)) ^ ((145 : ℝ) / 16) ≤ (m : ℝ) ^ ((1 : ℝ) / 10))
    (hD_lo : (m : ℝ) ^ ((21 : ℝ) / 100) / 2 ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ))
    (hΔ_le_sqrtH : (D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((1 : ℝ) / 10))
    (hΔ_big : 200000 * (m : ℝ) ^ ((1 : ℝ) / 5) < (D : ℝ))
    (ha_ge_mid : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 4) ≤ (a : ℝ))
    (ha_hi : 2 * (a : ℝ) ≤ (D : ℝ))
    (ha_le : (a : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hRset_eq : Rset = Dgap.image (fun (d : ℕ) =>
      ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊))
    (hDgap_spec : ∀ d ∈ Dgap,
      D < d ∧ d ≤ 2 * D ∧
      (∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊) ∧
      (∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊))
    (hpre : (Dgap.card : ℝ) ≤ 100000 * (1 + (((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / (a : ℝ)) ^ ((8 : ℝ) / 3)) * (Rset.card : ℝ))
    (hRset_le : ∀ r ∈ Rset, (r : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) + 1)
    (ha_dn : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ) ≤ (Rset.card : ℝ))
    (hH1_loc : ∀ l1 l2 : ℕ, 1 ≤ l1 → l1 < l2 → (l2 : ℝ) ≤ 5 * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ) →
      ∀ S : Finset ℕ,
        (∀ r ∈ S, ∃ d0 d1 d2 : ℕ,
          D < d0 ∧ d0 ≤ 2 * D ∧ D < d1 ∧ d1 ≤ 2 * D ∧ D < d2 ∧ d2 ≤ 2 * D ∧
          (∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
            ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          |(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))| ≤
            ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (28 : ℕ) +
              Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (12 : ℕ)) →
        (S.card : ℝ) ≤ C1 * ((m : ℝ) ^ ((1 : ℝ) / 5) / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))) *
          (((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (80 : ℕ) / Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) +
            ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (2 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (120 : ℕ)))
    (hH2_loc : ∀ l1 l2 : ℕ, 1 ≤ l1 → l1 < l2 → (l2 : ℝ) ≤ 5 * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ) →
      ∀ S : Finset ℕ,
        (∀ r ∈ S, ∃ d0 d1 d2 : ℕ,
          D < d0 ∧ d0 ≤ 2 * D ∧ D < d1 ∧ d1 ≤ 2 * D ∧ D < d2 ∧ d2 ≤ 2 * D ∧
          (∀ d ∈ ({d0, d0 + a, d1, d1 + a, d2, d2 + a} : Finset ℕ),
            ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d0 : ℝ) ^ (2 : ℕ) * ((d0 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - (r : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d1 : ℝ) ^ (2 : ℕ) * ((d1 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l1 : ℕ) : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d2 : ℝ) ^ (2 : ℕ) * ((d2 : ℝ) + (a : ℝ)) ^ (2 : ℕ)) - ((r + l2 : ℕ) : ℝ)| ≤
            10 / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ∧
          ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (28 : ℕ) +
              Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (12 : ℕ) <
            |(d2 : ℝ) - ((d0 : ℝ) + (l2 : ℝ) * (((d1 : ℝ) - (d0 : ℝ)) / (l1 : ℝ)))|) →
        (S.card : ℝ) ≤ C2 * ((m : ℝ) ^ ((1 : ℝ) / 5) / ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5))) *
          (((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (80 : ℕ) / Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) +
            ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ (2 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / 5) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (120 : ℕ))) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    (Dgap.card : ℝ) ≤
      20000000 * (C1 + C2) * (H / Δ) *
        (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ)) := by
  intro H U Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos (by linarith) _
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_ge_mid
  let raStar : ℕ → ℕ := fun d =>
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊
  set Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
  have hR0_big : 100 * U ^ (5 : ℕ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) := by
    have hR0_eq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) = H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) := by
      rw [(pow_fifth_eq hm1).symm, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; ring
    rw [hR0_eq]
    have ha3 := pow_le_pow_left₀ (by positivity) ha_ge_mid 3
    have h1 : H * (Δ / U ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) / Δ ^ (4 : ℕ) ≤ H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 hH_pos.le) (by positivity)
    have hrew : H * (Δ / U ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) / Δ ^ (4 : ℕ) = H / (Δ * U ^ ((9 : ℝ) / 4)) := by
      rw [div_pow]
      have hU94 : (U ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) = U ^ ((9 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]; norm_num
      rw [hU94]; field_simp [hΔ_pos.ne', (Real.rpow_pos_of_pos hU_pos ((9 : ℝ) / 4)).ne']
    have hlow : 100 * U ^ (5 : ℕ) ≤ H / (Δ * U ^ ((9 : ℝ) / 4)) := by
      rw [le_div_iff₀ (by positivity)]
      have hU_comb : U ^ (5 : ℕ) * U ^ ((9 : ℝ) / 4) = (Real.log (m : ℝ)) ^ ((145 : ℝ) / 16) := by
        dsimp only [U]
        rw [← Real.rpow_natCast, ← Real.rpow_add hU_pos, ← Real.rpow_mul (by linarith)]; norm_num
      have hH_split : H = (m : ℝ) ^ ((1 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 10) := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
      have hmul : 100 * U ^ (5 : ℕ) * (Δ * U ^ ((9 : ℝ) / 4)) =
          (100 * (Real.log (m : ℝ)) ^ ((145 : ℝ) / 16)) * Δ := by rw [← hU_comb]; ring
      rw [hmul, hH_split]; exact mul_le_mul hm_U9 hΔ_le_sqrtH hΔ_pos.le (by positivity)
    linarith
  obtain ⟨l1, l2, hl1, hl12, hl2, hpig⟩ := pigeonhole_triples (one_le_pow₀ hU_ge1)
    hR0_big hRset_le ha_dn
  set RT := Rset.filter (fun r => r + l1 ∈ Rset ∧ r + l2 ∈ Rset)
  let dstar : ℕ → ℕ := fun r =>
    if h : ∃ d ∈ Dgap, raStar d = r then Classical.choose h else D
  have hdstar_spec : ∀ r ∈ Rset,
      D < dstar r ∧ dstar r ≤ 2 * D ∧
      (∃ q : ℕ, m ≤ q * (dstar r) ^ 2 ∧ q * (dstar r) ^ 2 ≤ m + ⌊H⌋₊) ∧
      (∃ q : ℕ, m ≤ q * (dstar r + a) ^ 2 ∧ q * (dstar r + a) ^ 2 ≤ m + ⌊H⌋₊) ∧
      |(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((dstar r : ℝ) ^ (2 : ℕ) * ((dstar r : ℝ) + (a : ℝ)) ^ (2 : ℕ)) -
        (r : ℝ)| ≤ 10 / Δ := by
    intro r hr
    rw [hRset_eq] at hr
    have hex : ∃ d ∈ Dgap, raStar d = r := Finset.mem_image.mp hr
    have hch := Classical.choose_spec hex
    have hdef : dstar r = Classical.choose hex := dif_pos hex
    rw [hdef]
    have hsp := hDgap_spec (Classical.choose hex) hch.1
    have happrox := raStar_approx hD_pos (by linarith : 40 * H < (D : ℝ)) ha_hi
      hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2
    have hrew : 10 * H / (D : ℝ) = 10 / Δ := by dsimp only [Δ]; field_simp [hH_pos.ne', hD_rpos.ne']
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, ?_⟩
    have hreq : (raStar (Classical.choose hex) : ℝ) = (r : ℝ) := by exact_mod_cast hch.2
    rw [← hrew, ← hreq]
    exact happrox
  let pred : ℕ → Prop := fun r =>
    |(dstar (r + l2) : ℝ) - ((dstar r : ℝ) + (l2 : ℝ) * (((dstar (r + l1) : ℝ) - (dstar r : ℝ)) / (l1 : ℝ)))| ≤ Vcut
  set S1 := RT.filter pred
  set S2 := RT.filter (fun r => ¬ pred r)
  have hS1_bound : (S1.card : ℝ) ≤
      C1 * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
    refine hH1_loc l1 l2 hl1 hl12 hl2 S1 ?_
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hrt := Finset.mem_filter.mp hrf.1
    have hs0 := hdstar_spec r hrt.1
    have hs1 := hdstar_spec (r + l1) hrt.2.1
    have hs2 := hdstar_spec (r + l2) hrt.2.2
    refine ⟨dstar r, dstar (r + l1), dstar (r + l2),
      hs0.1, hs0.2.1, hs1.1, hs1.2.1, hs2.1, hs2.2.1, ?_, hs0.2.2.2.2, hs1.2.2.2.2, hs2.2.2.2.2, hrf.2⟩
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0.2.2.1
    · exact hs0.2.2.2.1
    · exact hs1.2.2.1
    · exact hs1.2.2.2.1
    · exact hs2.2.2.1
    · exact hs2.2.2.2.1
  have hS2_bound : (S2.card : ℝ) ≤
      C2 * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
    refine hH2_loc l1 l2 hl1 hl12 hl2 S2 ?_
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hrt := Finset.mem_filter.mp hrf.1
    have hs0 := hdstar_spec r hrt.1
    have hs1 := hdstar_spec (r + l1) hrt.2.1
    have hs2 := hdstar_spec (r + l2) hrt.2.2
    refine ⟨dstar r, dstar (r + l1), dstar (r + l2),
      hs0.1, hs0.2.1, hs1.1, hs1.2.1, hs2.1, hs2.2.1, ?_, hs0.2.2.2.2, hs1.2.2.2.2, hs2.2.2.2.2,
      lt_of_not_ge hrf.2⟩
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0.2.2.1
    · exact hs0.2.2.2.1
    · exact hs1.2.2.1
    · exact hs1.2.2.2.1
    · exact hs2.2.2.1
    · exact hs2.2.2.2.1
  have hrt_card : (RT.card : ℝ) ≤
      (C1 + C2) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ)) := by
    have hpart_rt : S1.card + S2.card = RT.card := by
      have := Finset.sum_filter_add_sum_filter_not RT pred (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
      exact this
    have hr : (RT.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hpart_rt.symm
    linarith
  have hΔa_le : (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) ≤ U ^ (2 : ℕ) := by
    have h1 : Δ / (a : ℝ) ≤ U ^ ((3 : ℝ) / 4) := by
      rw [div_le_iff₀ ha_pos]
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hU_pos ((3 : ℝ) / 4))).mp ha_ge_mid; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 8 / 3)
    rw [← Real.rpow_mul hU_pos.le] at h2; norm_num at h2; exact h2
  have h1plus : 1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) ≤ 2 * U ^ (2 : ℕ) := by
    linarith [one_le_pow₀ hU_ge1 (n := 2)]
  have hstep1 : (Dgap.card : ℝ) ≤ 200000 * U ^ (2 : ℕ) * (Rset.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1plus (Nat.cast_nonneg (α := ℝ) Rset.card)
    linarith
  have hU5_sq : (U ^ (5 : ℕ)) ^ (2 : ℕ) = U ^ (10 : ℕ) := by ring
  rw [hU5_sq] at hpig
  have hstep2 : (Dgap.card : ℝ) ≤ 20000000 * U ^ (12 : ℕ) * (RT.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpig (by positivity : 0 ≤ 200000 * U ^ (2 : ℕ))
    have hrew : 200000 * U ^ (2 : ℕ) * (100 * U ^ (10 : ℕ) * (RT.card : ℝ)) =
        20000000 * U ^ (12 : ℕ) * (RT.card : ℝ) := by ring
    linarith
  have hstep3 := mul_le_mul_of_nonneg_left hrt_card (by positivity : 0 ≤ 20000000 * U ^ (12 : ℕ))
  have hrew : 20000000 * U ^ (12 : ℕ) *
      ((C1 + C2) * (H / Δ) * (U ^ (80 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (120 : ℕ))) =
      20000000 * (C1 + C2) * (H / Δ) *
        (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ)) := by ring
  linarith

lemma dyadic_small_term {m D a : ℕ} {Dgap Rset : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 1 ≤ D)
    (hm_log2 : 2 ≤ Real.log (m : ℝ))
    (ha_lo : (1 : ℝ) / 5 * ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ) / 3) /
        ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 3) ≤ (a : ℝ))
    (ha_lt_r : (a : ℝ) < ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 4))
    (hpre : (Dgap.card : ℝ) ≤ 100000 * (1 + (((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / (a : ℝ)) ^ ((8 : ℝ) / 3)) * (Rset.card : ℝ))
    (hRset_le : ∀ r ∈ Rset, (r : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) + 1) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    (Dgap.card : ℝ) ≤ 50400000 * H / (Δ * U ^ ((1 : ℝ) / 4)) := by
  intro H U Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos (by linarith) _
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  set G0 : ℝ := (1 : ℝ) / 5 * Δ ^ ((4 : ℝ) / 3) / H ^ ((1 : ℝ) / 3)
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
  set R0 := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  have hR0_eq : R0 = H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) := by
    dsimp only [R0]; rw [(pow_fifth_eq hm1).symm, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; ring
  have hR0_ge : (1 : ℝ) / 125 ≤ R0 := by
    rw [hR0_eq]
    have ha3 := pow_le_pow_left₀ (by positivity) ha_lo 3
    have hG03 : G0 ^ (3 : ℕ) = Δ ^ (4 : ℕ) / (125 * H) := by
      dsimp only [G0]; rw [div_pow, mul_pow]
      have hΔ4p : (Δ ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = Δ ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num
      have hH1p : (H ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
      rw [hΔ4p, hH1p]; ring
    rw [le_div_iff₀ (pow_pos hΔ_pos 4)]
    have hmul := mul_le_mul_of_nonneg_left ha3 hH_pos.le
    rw [hG03] at hmul
    have hrew : H * (Δ ^ (4 : ℕ) / (125 * H)) = (1 : ℝ) / 125 * Δ ^ (4 : ℕ) := by field_simp [hH_pos.ne']
    linarith
  have hRcard : (Rset.card : ℝ) ≤ 252 * R0 := by
    have hsub : Rset ⊆ Finset.range (⌊R0 + 1⌋₊ + 1) := by
      intro r hr; rw [Finset.mem_range]
      have : r ≤ ⌊R0 + 1⌋₊ := Nat.le_floor (hRset_le r hr); omega
    have hc : (Rset.card : ℝ) ≤ (⌊R0 + 1⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
    linarith [Nat.floor_le (by positivity : 0 ≤ R0 + 1)]
  have hΔa_ge1 : 1 ≤ Δ / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos, one_mul]
    exact le_trans ha_lt_r.le (div_le_self hΔ_pos.le (Real.one_le_rpow hU_ge1 (by norm_num)))
  have h1plus : 1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) ≤ 2 * (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) := by
    linarith [Real.one_le_rpow hΔa_ge1 (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  have hprod_eq : (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) * R0 = H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) := by
    rw [hR0_eq, Real.div_rpow hΔ_pos.le ha_pos.le]
    have hΔr : Δ ^ ((8 : ℝ) / 3) / Δ ^ (4 : ℕ) = (Δ ^ ((4 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hΔ_pos, ← Real.rpow_neg hΔ_pos.le]; norm_num
    have har : (a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3) = (a : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub ha_pos]; norm_num
    calc
      Δ ^ ((8 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) * (H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ))
          = H * ((a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3)) * (Δ ^ ((8 : ℝ) / 3) / Δ ^ (4 : ℕ)) := by
            field_simp [hΔ_pos.ne', ha_pos.ne']
      _ = H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) := by rw [har, hΔr, ← div_eq_mul_inv]
  have ha13_le : (a : ℝ) ^ ((1 : ℝ) / 3) ≤ Δ ^ ((1 : ℝ) / 3) / U ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow ha_pos.le ha_lt_r.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.div_rpow hΔ_pos.le (by positivity), ← Real.rpow_mul hU_pos.le] at h1
    norm_num at h1; exact h1
  have hfrac_le : H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) ≤ H / (Δ * U ^ ((1 : ℝ) / 4)) := by
    have h1 : H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) ≤
        H * (Δ ^ ((1 : ℝ) / 3) / U ^ ((1 : ℝ) / 4)) / Δ ^ ((4 : ℝ) / 3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha13_le hH_pos.le) (by positivity)
    have hrew : H * (Δ ^ ((1 : ℝ) / 3) / U ^ ((1 : ℝ) / 4)) / Δ ^ ((4 : ℝ) / 3) =
        H / (Δ * U ^ ((1 : ℝ) / 4)) := by
      have hΔ_div : Δ ^ ((4 : ℝ) / 3) = Δ * Δ ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hΔ_pos, Real.rpow_one]
      rw [hΔ_div]
      field_simp [hΔ_pos.ne', (Real.rpow_pos_of_pos hΔ_pos ((1 : ℝ) / 3)).ne',
        (Real.rpow_pos_of_pos hU_pos ((1 : ℝ) / 4)).ne']
    linarith
  have hstep1 : 100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3)) * (Rset.card : ℝ) ≤
      50400000 * ((Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) * R0) := by
    have := mul_le_mul h1plus hRcard (Nat.cast_nonneg _) (by positivity)
    linarith
  rw [hprod_eq] at hstep1
  have h504 : 50400000 * (H / (Δ * U ^ ((1 : ℝ) / 4))) = 50400000 * H / (Δ * U ^ ((1 : ℝ) / 4)) := by ring
  linarith

lemma dyadic_sparse_term {m D a : ℕ} {Dgap Rset : Finset ℕ}
    (hm1 : 1 ≤ m) (hD_pos : 1 ≤ D)
    (hm_log2 : 2 ≤ Real.log (m : ℝ))
    (ha_pos : (0 : ℝ) < (a : ℝ))
    (ha_le : (a : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4))
    (hpre : (Dgap.card : ℝ) ≤ 100000 * (1 + (((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / (a : ℝ)) ^ ((8 : ℝ) / 3)) * (Rset.card : ℝ))
    (ha_sp : (Rset.card : ℝ) < ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (5 : ℕ)) :
    let H : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
    let U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)
    let Δ : ℝ := (D : ℝ) / H
    (Dgap.card : ℝ) ≤ 200000 * H / (Δ * U ^ (2 : ℕ)) := by
  intro H U Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos (by linarith) _
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hΔ_pos : 0 < Δ := div_pos hD_rpos hH_pos
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  set R0 := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)
  have hR0_eq : R0 = H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) := by
    dsimp only [R0]; rw [(pow_fifth_eq hm1).symm, hD_eq, mul_pow]; field_simp [hH_pos.ne', hΔ_pos.ne']; ring
  have hstep : (Dgap.card : ℝ) ≤
      100000 * (R0 / U ^ (5 : ℕ) + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) * (R0 / U ^ (5 : ℕ))) := by
    have := mul_le_mul_of_nonneg_left ha_sp.le (by positivity : 0 ≤ 100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3)))
    linarith
  have ht1 : R0 / U ^ (5 : ℕ) ≤ H / (Δ * U ^ (2 : ℕ)) := by
    rw [hR0_eq]
    have ha3 := pow_le_pow_left₀ ha_pos.le ha_le 3
    have h1 : H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ) / U ^ (5 : ℕ) ≤
        H * (Δ * U) ^ (3 : ℕ) / Δ ^ (4 : ℕ) / U ^ (5 : ℕ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 hH_pos.le)
        (by positivity)) (by positivity)
    have hrew : H * (Δ * U) ^ (3 : ℕ) / Δ ^ (4 : ℕ) / U ^ (5 : ℕ) = H / (Δ * U ^ (2 : ℕ)) := by
      rw [mul_pow]; field_simp [hΔ_pos.ne', hU_pos.ne']
    linarith
  have ht2 : (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) * (R0 / U ^ (5 : ℕ)) ≤ H / (Δ * U ^ (2 : ℕ)) := by
    have hprod_eq : (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3) * R0 = H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) := by
      rw [hR0_eq, Real.div_rpow hΔ_pos.le ha_pos.le]
      have hΔr : Δ ^ ((8 : ℝ) / 3) / Δ ^ (4 : ℕ) = (Δ ^ ((4 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hΔ_pos, ← Real.rpow_neg hΔ_pos.le]; norm_num
      have har : (a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3) = (a : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub ha_pos]; norm_num
      calc
        Δ ^ ((8 : ℝ) / 3) / (a : ℝ) ^ ((8 : ℝ) / 3) * (H * (a : ℝ) ^ (3 : ℕ) / Δ ^ (4 : ℕ))
            = H * ((a : ℝ) ^ (3 : ℕ) / (a : ℝ) ^ ((8 : ℝ) / 3)) * (Δ ^ ((8 : ℝ) / 3) / Δ ^ (4 : ℕ)) := by
              field_simp [hΔ_pos.ne', ha_pos.ne']
        _ = H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) := by rw [har, hΔr, ← div_eq_mul_inv]
    rw [mul_div_assoc', hprod_eq]
    have ha13 : (a : ℝ) ^ ((1 : ℝ) / 3) ≤ Δ ^ ((1 : ℝ) / 3) * U ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [Real.mul_rpow hΔ_pos.le hU_pos.le] at this
    have hU13 : U ^ ((1 : ℝ) / 3) ≤ U ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
    have h1 : H * (a : ℝ) ^ ((1 : ℝ) / 3) / Δ ^ ((4 : ℝ) / 3) / U ^ (5 : ℕ) ≤
        H * (Δ ^ ((1 : ℝ) / 3) * U ^ (3 : ℕ)) / Δ ^ ((4 : ℝ) / 3) / U ^ (5 : ℕ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha13.trans (mul_le_mul_of_nonneg_left hU13 (by positivity))) hH_pos.le)
        (by positivity)) (by positivity)
    have hrew : H * (Δ ^ ((1 : ℝ) / 3) * U ^ (3 : ℕ)) / Δ ^ ((4 : ℝ) / 3) / U ^ (5 : ℕ) =
        H / (Δ * U ^ (2 : ℕ)) := by
      have hΔ_div : Δ ^ ((4 : ℝ) / 3) = Δ * Δ ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hΔ_pos, Real.rpow_one]
      rw [hΔ_div]; field_simp [hΔ_pos.ne', hU_pos.ne', (Real.rpow_pos_of_pos hΔ_pos ((1 : ℝ) / 3)).ne']
    linarith
  have h200 : 200000 * H / (Δ * U ^ (2 : ℕ)) = 200000 * (H / (Δ * U ^ (2 : ℕ))) := by ring
  linarith

open Classical in
lemma dyadic_block_bound (h1 : H1) (h2 : H2) :
    ∃ M1 : ℕ, ∃ Ctot : ℝ, 0 < Ctot ∧
      ∀ m D : ℕ, M1 ≤ m →
        (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) / 2 ≤ (D : ℝ) →
        (D : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ) →
        (((Finset.Ioc D (2 * D)).filter (fun d =>
            ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊)).card : ℝ) ≤
          Ctot * (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) *
            (1 / (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ)) +
              ((Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))) ^ (93 : ℕ) /
                Real.sqrt ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) +
              ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))) ^ (2 : ℕ) / (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) *
                ((Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))) ^ (133 : ℕ)) := by
  rcases h1 with ⟨M1, C1, hC1_pos, hH1⟩
  rcases h2 with ⟨M2, C2, hC2_pos, hH2⟩
  have ht_H_gt : Tendsto (fun m : ℕ => (m : ℝ) ^ ((1 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have ht_U_div_m := tendsto_log_rpow_div_rpow ((5 : ℝ) / 4) ((1 : ℝ) / 5) (by norm_num)
  have ht_U9_div_m := tendsto_log_rpow_div_rpow ((145 : ℝ) / 16) ((1 : ℝ) / 10) (by norm_num)
  have ht_m_20 : Tendsto (fun m : ℕ => (m : ℝ) ^ ((1 : ℝ) / 50)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp tendsto_natCast_atTop_atTop
  have ht_log_big : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ m : ℕ in atTop,
      max (max M1 M2) 100 ≤ m ∧
      (400000 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 100) ∧
      2 * (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) ∧
      100 * (Real.log (m : ℝ)) ^ ((145 : ℝ) / 16) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) ∧
      (128 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) ∧
      (4 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 50) ∧
      (2 : ℝ) ≤ Real.log (m : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (max (max M1 M2) 100),
       ht_H_gt.eventually_gt_atTop 400000,
       (ht_U_div_m.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
       (ht_U9_div_m.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))),
       ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 128,
       ht_m_20.eventually_ge_atTop 4,
       ht_log_big.eventually_ge_atTop 2]
      with m hm1 hm2 hm3 hm4 hm5 hm6 hm7
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine ⟨hm1, hm2, ?_, ?_, hm5, hm6, hm7⟩
    · have h3 : (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) / (m : ℝ) ^ ((1 : ℝ) / 5) < (1 : ℝ) / 2 := hm3
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at h3; linarith
    · have h4 : (Real.log (m : ℝ)) ^ ((145 : ℝ) / 16) / (m : ℝ) ^ ((1 : ℝ) / 10) < (1 : ℝ) / 100 := hm4
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)] at h4; linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hev
  refine ⟨M0, 200000000 + 200000000 * (C1 + C2), by positivity, ?_⟩
  intro m D hm hD_lo hD_hi
  obtain ⟨hm_ge, hm_100, hm_U, hm_U9, hm_128, hm_50, hm_log2⟩ := hM0 m hm
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
  set U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))
  set Δ : ℝ := (D : ℝ) / H
  set Vcut : ℝ := Δ ^ (3 : ℕ) / H * U ^ (28 : ℕ) + Real.sqrt Δ * U ^ (12 : ℕ)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hU_pos : 0 < U := Real.rpow_pos_of_pos (by linarith) _
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hΔ_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ Δ := by
    dsimp only [Δ, H]
    rw [le_div_iff₀ hH_pos]
    have : (m : ℝ) ^ ((1 : ℝ) / 100) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((21 : ℝ) / 100) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    linarith
  have hΔ_hi : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
    dsimp only [Δ, H]
    rw [div_le_iff₀ hH_pos]
    have hmul : (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 5) =
        (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
      have : (m : ℝ) ^ ((1 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((3 : ℝ) / 10) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [div_mul_eq_mul_div, this]
    linarith
  have hΔ_le_sqrtH : Δ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) :=
    hΔ_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
  have hΔ_big_val : 200000 < Δ := by linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by rw [hD_eq]; positivity
  have hD_pos : 1 ≤ D :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hD_rpos; exact lt_irrefl 0 hD_rpos
  have hΔ_big : 200000 * H < (D : ℝ) := by
    rw [hD_eq]; have := mul_lt_mul_of_pos_left hΔ_big_val hH_pos; linarith
  have hΔ4 : 4 * H < (D : ℝ) := by linarith
  have hD2 : 128 * H * (D : ℝ) ^ (2 : ℕ) < 3 * (m : ℝ) := by
    have hD_le : (D : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) :=
      hD_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
    have hD_sq : (D : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((3 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ hD_rpos.le hD_le 2
      have h2 : ((m : ℝ) ^ ((3 : ℝ) / 10)) ^ (2 : ℕ) = (m : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      linarith
    have hHD2 : H * (D : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ ((4 : ℝ) / 5) := by
      have h1 := mul_le_mul_of_nonneg_left hD_sq hH_pos.le
      have h2 : H * (m : ℝ) ^ ((3 : ℝ) / 5) = (m : ℝ) ^ ((4 : ℝ) / 5) := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
      linarith
    have hm_split : (m : ℝ) = (m : ℝ) ^ ((4 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hm45_pos : 0 < (m : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hm_pos _
    have h128_lt : 128 * (m : ℝ) ^ ((4 : ℝ) / 5) < 3 * ((m : ℝ) ^ ((4 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 5)) := by
      have := mul_lt_mul_of_pos_left (show (128 : ℝ) < 3 * (m : ℝ) ^ ((1 : ℝ) / 5) by linarith) hm45_pos
      linarith
    linarith
  have hD_half : Δ ^ ((5 : ℝ) / 3) ≤ (D : ℝ) / 2 := by
    rw [hD_eq]
    have hsplit : Δ ^ ((5 : ℝ) / 3) = Δ * Δ ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hΔ_pos, Real.rpow_one]
    rw [hsplit]
    have hΔ23 : Δ ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 15) := by
      have h1 := Real.rpow_le_rpow hΔ_pos.le hΔ_le_sqrtH (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have h2 : ((m : ℝ) ^ ((1 : ℝ) / 10)) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [← Real.rpow_mul hm_pos.le]; norm_num
      linarith
    have hm15 : 2 * (m : ℝ) ^ ((1 : ℝ) / 15) ≤ H := by
      dsimp only [H]
      have hm15_split : (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((1 : ℝ) / 15) * (m : ℝ) ^ ((2 : ℝ) / 15) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hm215 : (2 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 15) := by
        have h1 : (m : ℝ) ^ ((1 : ℝ) / 50) ≤ (m : ℝ) ^ ((2 : ℝ) / 15) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
        linarith
      rw [hm15_split]
      have := mul_le_mul_of_nonneg_left hm215 (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 15)).le
      linarith
    have hΔ23_le_H : Δ ^ ((2 : ℝ) / 3) ≤ H / 2 := by linarith
    have := mul_le_mul_of_nonneg_left hΔ23_le_H hΔ_pos.le
    linarith
  set Dset : Finset ℕ := (Finset.Ioc D (2 * D)).filter (fun d =>
    ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊H⌋₊)
  let Dgap : ℕ → Finset ℕ := fun a =>
    Dset.filter (fun d => d + a ∈ Dset ∧ ∀ x ∈ Dset, ¬ (d < x ∧ x < d + a))
  let raStar : ℕ → ℕ → ℕ := fun a d =>
    ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2⌋₊
  let Rset : ℕ → Finset ℕ := fun a => (Dgap a).image (raStar a)
  set G0 : ℝ := (1 : ℝ) / 5 * Δ ^ ((4 : ℝ) / 3) / H ^ ((1 : ℝ) / 3)
  set Alo : ℕ := ⌈G0⌉₊
  set Ahi : ℕ := ⌊Δ * U⌋₊
  have hmain_gap : (Dset.card : ℝ) ≤ 2 + 2 * H / U +
      2 * ∑ a ∈ Finset.Icc Alo Ahi, ((Dgap a).card : ℝ) :=
    Dset_card_le_sum_Dgap hm3 hD_pos hΔ4 hD2
  -- Helper: preimage bound for each a ∈ Icc Alo Ahi
  set S_all := Finset.Icc Alo Ahi
  have ha_bounds : ∀ a ∈ S_all, G0 ≤ (a : ℝ) ∧ 2 * (a : ℝ) ≤ (D : ℝ) ∧ (a : ℝ) ≤ Δ * U := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha1 : G0 ≤ (a : ℝ) := (Nat.le_ceil G0).trans (by exact_mod_cast ha.1)
    have ha2 : (a : ℝ) ≤ Δ * U := (by exact_mod_cast ha.2 : (a : ℝ) ≤ (Ahi : ℝ)).trans (Nat.floor_le (by positivity))
    have ha3 : 2 * (a : ℝ) ≤ (D : ℝ) := by
      rw [hD_eq]
      have := mul_le_mul_of_nonneg_left (show 2 * U ≤ H from hm_U) hΔ_pos.le
      linarith
    exact ⟨ha1, ha3, ha2⟩
  have hpre_bound : ∀ a ∈ S_all,
      ((Dgap a).card : ℝ) ≤ 100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3)) * ((Rset a).card : ℝ) := by
    intro a ha
    obtain ⟨ha_lo, ha_hi, _⟩ := ha_bounds a ha
    have hsum : ((Dgap a).card : ℝ) =
        ∑ r ∈ Rset a, (((Dgap a).filter (fun d => raStar a d = r)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (raStar a) (Dgap a)
    rw [hsum]
    have hfib : ∀ r ∈ Rset a, (((Dgap a).filter (fun d => raStar a d = r)).card : ℝ) ≤
        100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3)) := by
      intro r _
      refine fiber_card_bound hm1 hD_pos hΔ_big ha_lo ha_hi hD_half ?_ ?_ ?_
      · intro d hd
        have hd_gap := (Finset.mem_filter.mp hd).1
        have hd0 := Finset.mem_filter.mp (Finset.mem_filter.mp hd_gap).1
        have hd1 := Finset.mem_filter.mp (Finset.mem_filter.mp hd_gap).2.1
        exact ⟨(Finset.mem_Ioc.mp hd0.1).1, (Finset.mem_Ioc.mp hd0.1).2, hd0.2, hd1.2⟩
      · intro d1 hd1 d2 hd2 hlt
        have hd1_g := Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1
        have hd2_g := Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1
        have hno := hd1_g.2.2 d2 hd2_g.1
        omega
      · intro d1 hd1 d2 hd2
        exact (Finset.mem_filter.mp hd1).2.trans (Finset.mem_filter.mp hd2).2.symm
    calc
      ∑ r ∈ Rset a, (((Dgap a).filter (fun d => raStar a d = r)).card : ℝ)
          ≤ ∑ _r ∈ Rset a, (100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3))) := Finset.sum_le_sum hfib
      _ = 100000 * (1 + (Δ / (a : ℝ)) ^ ((8 : ℝ) / 3)) * ((Rset a).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hRset_le : ∀ a r, r ∈ Rset a → (r : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) + 1 := by
    intro a r hr
    rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
    have hd_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have hd_ge : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
    have hRa_le : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) ≤
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ) := by
      have hden : (D : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ) := by
        have h1 : (D : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hD_rpos.le hd_ge 2
        have h2 : (D : ℝ) ^ (2 : ℕ) ≤ ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ hD_rpos.le (by linarith [Nat.cast_nonneg (α := ℝ) a]) 2
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hfl : (raStar a d : ℝ) ≤
        (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / ((d : ℝ) ^ (2 : ℕ) * ((d : ℝ) + (a : ℝ)) ^ (2 : ℕ)) + (1 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    linarith
  -- Split S_all into S_small (a < Amid), S_sparse, S_dense
  set Amid : ℕ := ⌈Δ / U ^ ((3 : ℝ) / 4)⌉₊
  set S_small := S_all.filter (fun a => a < Amid)
  set S_main := S_all.filter (fun a => Amid ≤ a)
  have hsplit1 : ∑ a ∈ S_all, ((Dgap a).card : ℝ) =
      (∑ a ∈ S_small, ((Dgap a).card : ℝ)) + (∑ a ∈ S_main, ((Dgap a).card : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun a => a < Amid)]
    congr 1; refine Finset.sum_congr (by ext a; simp [S_main]) (fun _ _ => rfl)
  -- Part 1: S_small
  have hpart1 : ∑ a ∈ S_small, ((Dgap a).card : ℝ) ≤ 50400000 * (H / U) := by
    have hterm : ∀ a ∈ S_small, ((Dgap a).card : ℝ) ≤ 50400000 * H / (Δ * U ^ ((1 : ℝ) / 4)) := by
      intro a ha
      have ha_all := (Finset.mem_filter.mp ha).1
      have ha_lt_r : (a : ℝ) < Δ / U ^ ((3 : ℝ) / 4) := Nat.lt_ceil.mp (Finset.mem_filter.mp ha).2
      exact dyadic_small_term hm1 hD_pos hm_log2 (ha_bounds a ha_all).1 ha_lt_r (hpre_bound a ha_all) (hRset_le a)
    have hS_small_card : (S_small.card : ℝ) ≤ Δ / U ^ ((3 : ℝ) / 4) := by
      have hsub : S_small ⊆ Finset.Ico 1 Amid := by
        intro a ha
        have h1 := (Finset.mem_filter.mp ha).1
        have ha_lo := (ha_bounds a h1).1
        have ha_pos : 0 < a :=
          Nat.pos_of_ne_zero fun h0 => by
            rw [h0, Nat.cast_zero] at ha_lo
            have : 0 < G0 := by positivity
            linarith
        rw [Finset.mem_Ico]; exact ⟨ha_pos, (Finset.mem_filter.mp ha).2⟩
      have hc_r : (S_small.card : ℝ) ≤ ((Amid - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
      by_cases hA1 : 1 ≤ Amid
      · have hsub_r : ((Amid - 1 : ℕ) : ℝ) = (Amid : ℝ) - 1 := by rw [Nat.cast_sub hA1, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Δ / U ^ ((3 : ℝ) / 4))]
      · have : Amid - 1 = 0 := by omega
        rw [this, Nat.cast_zero] at hc_r; exact hc_r.trans (by positivity)
    calc
      ∑ a ∈ S_small, ((Dgap a).card : ℝ)
          ≤ ∑ _a ∈ S_small, (50400000 * H / (Δ * U ^ ((1 : ℝ) / 4))) := Finset.sum_le_sum hterm
      _ = (S_small.card : ℝ) * (50400000 * H / (Δ * U ^ ((1 : ℝ) / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ / U ^ ((3 : ℝ) / 4)) * (50400000 * H / (Δ * U ^ ((1 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_right hS_small_card (by positivity)
      _ = 50400000 * (H / U) := by
            have hU_split : U ^ ((3 : ℝ) / 4) * U ^ ((1 : ℝ) / 4) = U := by
              rw [← Real.rpow_add hU_pos]; norm_num
            field_simp [hΔ_pos.ne', hU_pos.ne',
              (Real.rpow_pos_of_pos hU_pos ((3 : ℝ) / 4)).ne',
              (Real.rpow_pos_of_pos hU_pos ((1 : ℝ) / 4)).ne']
            exact hU_split.symm
  -- Split S_main into sparse and dense
  set S_sparse := S_main.filter (fun a =>
    ((Rset a).card : ℝ) < ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / U ^ (5 : ℕ))
  set S_dense := S_main.filter (fun a =>
    ¬ (((Rset a).card : ℝ) < ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / U ^ (5 : ℕ)))
  have hsplit2 : ∑ a ∈ S_main, ((Dgap a).card : ℝ) =
      (∑ a ∈ S_sparse, ((Dgap a).card : ℝ)) + (∑ a ∈ S_dense, ((Dgap a).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S_main _ (fun a => ((Dgap a).card : ℝ))).symm
  have hS_main_card : (S_main.card : ℝ) ≤ Δ * U := by
    have hsub : S_main ⊆ Finset.Icc 1 Ahi := by
      intro a ha
      have ha_all := (Finset.mem_filter.mp ha).1
      have ha_lo := (ha_bounds a ha_all).1
      have ha_pos : 0 < a :=
        Nat.pos_of_ne_zero fun h0 => by
          rw [h0, Nat.cast_zero] at ha_lo
          have : 0 < G0 := by positivity
          linarith
      rw [Finset.mem_Icc]; exact ⟨ha_pos, (Finset.mem_Icc.mp ha_all).2⟩
    have hc : S_main.card ≤ Ahi := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast hc : (S_main.card : ℝ) ≤ (Ahi : ℝ)).trans (Nat.floor_le (by positivity))
  -- Part 2: S_sparse
  have hpart2 : ∑ a ∈ S_sparse, ((Dgap a).card : ℝ) ≤ 200000 * (H / U) := by
    have hterm : ∀ a ∈ S_sparse, ((Dgap a).card : ℝ) ≤ 200000 * H / (Δ * U ^ (2 : ℕ)) := by
      intro a ha
      have ha_main := (Finset.mem_filter.mp ha).1
      have ha_sp := (Finset.mem_filter.mp ha).2
      have ha_all := (Finset.mem_filter.mp ha_main).1
      obtain ⟨ha_lo, _, ha_le⟩ := ha_bounds a ha_all
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_lo
      exact dyadic_sparse_term hm1 hD_pos hm_log2 ha_pos ha_le (hpre_bound a ha_all) ha_sp
    have hsp_card : (S_sparse.card : ℝ) ≤ Δ * U :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) : (S_sparse.card : ℝ) ≤ (S_main.card : ℝ)).trans hS_main_card
    calc
      ∑ a ∈ S_sparse, ((Dgap a).card : ℝ)
          ≤ ∑ _a ∈ S_sparse, (200000 * H / (Δ * U ^ (2 : ℕ))) := Finset.sum_le_sum hterm
      _ = (S_sparse.card : ℝ) * (200000 * H / (Δ * U ^ (2 : ℕ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ * U) * (200000 * H / (Δ * U ^ (2 : ℕ))) := mul_le_mul_of_nonneg_right hsp_card (by positivity)
      _ = 200000 * (H / U) := by field_simp [hΔ_pos.ne', hU_pos.ne']
  -- Part 3: S_dense via dyadic_dense_term
  have hpart3 : ∑ a ∈ S_dense, ((Dgap a).card : ℝ) ≤
      20000000 * (C1 + C2) * H * (U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ)) := by
    have hterm : ∀ a ∈ S_dense,
        ((Dgap a).card : ℝ) ≤
          20000000 * (C1 + C2) * (H / Δ) *
            (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ)) := by
      intro a ha
      have ha_main := (Finset.mem_filter.mp ha).1
      have ha_dn : ((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (D : ℝ) ^ (4 : ℕ)) / U ^ (5 : ℕ) ≤
          ((Rset a).card : ℝ) := not_lt.mp (Finset.mem_filter.mp ha).2
      have ha_all := (Finset.mem_filter.mp ha_main).1
      have ha_mid : Amid ≤ a := (Finset.mem_filter.mp ha_main).2
      obtain ⟨_, ha_hi, ha_le⟩ := ha_bounds a ha_all
      have ha_ge_mid : Δ / U ^ ((3 : ℝ) / 4) ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha_mid)
      refine dyadic_dense_term hm1 hD_pos hm_log2 hm_U9 hD_lo hD_hi hΔ_le_sqrtH hΔ_big
        ha_ge_mid ha_hi ha_le rfl ?_ (hpre_bound a ha_all) (hRset_le a) ha_dn
        (fun l1 l2 hl1 hl12 hl2 S hS => hH1 m D a l1 l2 (by omega) hD_lo hD_hi ha_ge_mid ha_le hl1 hl12 hl2 S hS)
        (fun l1 l2 hl1 hl12 hl2 S hS => hH2 m D a l1 l2 (by omega) hD_lo hD_hi ha_ge_mid ha_le hl1 hl12 hl2 S hS)
      intro d hd
      have hd0 := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
      have hd1 := Finset.mem_filter.mp (Finset.mem_filter.mp hd).2.1
      exact ⟨(Finset.mem_Ioc.mp hd0.1).1, (Finset.mem_Ioc.mp hd0.1).2, hd0.2, hd1.2⟩
    have hdn_card : (S_dense.card : ℝ) ≤ Δ * U :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) : (S_dense.card : ℝ) ≤ (S_main.card : ℝ)).trans hS_main_card
    calc
      ∑ a ∈ S_dense, ((Dgap a).card : ℝ)
          ≤ ∑ _a ∈ S_dense, (20000000 * (C1 + C2) * (H / Δ) *
              (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ))) := Finset.sum_le_sum hterm
      _ = (S_dense.card : ℝ) * (20000000 * (C1 + C2) * (H / Δ) *
            (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ * U) * (20000000 * (C1 + C2) * (H / Δ) *
            (U ^ (92 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (132 : ℕ))) :=
            mul_le_mul_of_nonneg_right hdn_card (by positivity)
      _ = 20000000 * (C1 + C2) * H *
            (U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ)) := by
            field_simp [hΔ_pos.ne', hH_pos.ne']
  -- Combine all parts
  have h2_le : (2 : ℝ) ≤ 2 * (H / U) := by
    have : 2 * U ≤ H := hm_U
    rw [le_mul_iff_one_le_right (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hU_pos]; linarith
  have htot_sum : (Dset.card : ℝ) ≤
      (2 + 2 + 2 * 50400000 + 2 * 200000) * (H / U) +
        (2 * 20000000 * (C1 + C2)) * H *
          (U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ)) := by
    have hHU2 : 2 * H / U = 2 * (H / U) := by ring
    rw [hsplit1, hsplit2] at hmain_gap; linarith
  have hnn1 : 0 ≤ H * (1 / U) := by positivity
  have hnn2 : 0 ≤ H * (U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ)) := by positivity
  have hHU : H / U = H * (1 / U) := by ring
  rw [hHU] at htot_sum
  have hexp : (200000000 + 200000000 * (C1 + C2)) * H *
      (1 / U + U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ)) =
      (200000000 + 200000000 * (C1 + C2)) * (H * (1 / U)) +
      (200000000 + 200000000 * (C1 + C2)) * (H * (U ^ (93 : ℕ) / Real.sqrt Δ + Δ ^ (2 : ℕ) / H * U ^ (133 : ℕ))) := by
    ring
  rw [hexp]
  have hc1 : (2 + 2 + 2 * 50400000 + 2 * 200000 : ℝ) ≤ 200000000 + 200000000 * (C1 + C2) := by linarith
  have hc2 : 2 * 20000000 * (C1 + C2) ≤ 200000000 + 200000000 * (C1 + C2) := by linarith
  have ht1 := mul_le_mul_of_nonneg_right hc1 hnn1
  have ht2 := mul_le_mul_of_nonneg_right hc2 hnn2
  linarith

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨M1, Ctot, hCtot_pos, hblk⟩ := dyadic_block_bound h1 h2
  have ht1 : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) atTop (𝓝 0) := by
    have hrew : (fun m : ℕ => Real.log (m : ℝ) / (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) =ᶠ[atTop]
        (fun m : ℕ => (Real.log (m : ℝ)) ^ (-((1 : ℝ) / 4))) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
      have hL_pos : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one (log_gt_one_of_three_le hm)
      have h1 : Real.log (m : ℝ) / (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) =
          (Real.log (m : ℝ)) ^ (1 : ℝ) / (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hL_pos]; norm_num
    refine Tendsto.congr' hrew.symm ?_
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto (fun m : ℕ =>
      Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (93 : ℕ) /
        Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2)) atTop (𝓝 0) := by
    have hbase := tendsto_log_rpow_div_rpow ((469 : ℝ) / 4) ((1 : ℝ) / 200) (by norm_num)
    have hmul := hbase.const_mul (Real.sqrt 2)
    simp only [mul_zero] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hL_pos : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one (log_gt_one_of_three_le hm)
    have hnum : Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (93 : ℕ) =
        (Real.log (m : ℝ)) ^ ((469 : ℝ) / 4) := by
      have hp : ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (93 : ℕ) = (Real.log (m : ℝ)) ^ ((465 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      rw [hp, show Real.log (m : ℝ) * (Real.log (m : ℝ)) ^ ((465 : ℝ) / 4) =
          (Real.log (m : ℝ)) ^ (1 : ℝ) * (Real.log (m : ℝ)) ^ ((465 : ℝ) / 4) by rw [Real.rpow_one],
        ← Real.rpow_add hL_pos]; norm_num
    have hden : Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) = (m : ℝ) ^ ((1 : ℝ) / 200) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; norm_num
    rw [hnum, hden]
    field_simp [(Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 200)).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have ht3 : Tendsto (fun m : ℕ =>
      Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (133 : ℕ) /
        (Real.log (m : ℝ)) ^ (260 : ℕ)) atTop (𝓝 0) := by
    have hrew : (fun m : ℕ =>
        Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (133 : ℕ) /
          (Real.log (m : ℝ)) ^ (260 : ℕ)) =ᶠ[atTop]
        (fun m : ℕ => (Real.log (m : ℝ)) ^ (-((371 : ℝ) / 4))) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
      have hL_pos : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one (log_gt_one_of_three_le hm)
      have hp1 : ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (133 : ℕ) = (Real.log (m : ℝ)) ^ ((665 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hp2 : (Real.log (m : ℝ)) ^ (260 : ℕ) = (Real.log (m : ℝ)) ^ (260 : ℝ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [hp1, hp2, show Real.log (m : ℝ) * (Real.log (m : ℝ)) ^ ((665 : ℝ) / 4) =
          (Real.log (m : ℝ)) ^ (1 : ℝ) * (Real.log (m : ℝ)) ^ ((665 : ℝ) / 4) by rw [Real.rpow_one],
        ← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]; norm_num
    refine Tendsto.congr' hrew.symm ?_
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 371 / 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound_t0 : Tendsto (fun m : ℕ =>
      4 * Ctot * (Real.log (m : ℝ) / (Real.log (m : ℝ)) ^ ((5 : ℝ) / 4) +
        Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (93 : ℕ) /
          Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
        Real.log (m : ℝ) * ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 4)) ^ (133 : ℕ) /
          (Real.log (m : ℝ)) ^ (260 : ℕ))) atTop (𝓝 0) := by
    have hsum := (ht1.add ht2).add ht3
    simpa using hsum.const_mul (4 * Ctot)
  refine squeeze_zero' ?_ ?_ hbound_t0
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (max M1 1000)] with m hm
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set H : ℝ := (m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))
    set U : ℝ := (Real.log (m : ℝ)) ^ ((5 : ℝ) / (4 : ℝ))
    have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
    have hL_ge : 3 ≤ Real.log (m : ℝ) := by
      have he3 : Real.exp 3 < (m : ℝ) := by
        have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have hpow := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
        have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000 ≤ m)
        norm_num at hpow; linarith
      have hlog3 := Real.log_lt_log (Real.exp_pos 3) he3
      rw [Real.log_exp] at hlog3; linarith
    set Plo : ℕ := ⌊(m : ℝ) ^ ((21 : ℝ) / 100)⌋₊
    set Phi : ℕ := ⌊(m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ)⌋₊
    have hPlo_ge : (m : ℝ) ^ ((21 : ℝ) / 100) / 2 ≤ (Plo : ℝ) := by
      have hgt := Nat.lt_floor_add_one ((m : ℝ) ^ ((21 : ℝ) / 100))
      have hm21 : (2 : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / 100) := by
        have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) := by
          calc
            (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
            _ ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
        have h1 : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) := by
          have := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; exact this
        have h2 : (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((21 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
        linarith
      linarith
    have hPlo_pos : 1 ≤ Plo := by
      by_contra h0
      have hPlo0 : Plo = 0 := by omega
      rw [hPlo0, Nat.cast_zero] at hPlo_ge
      have : (0 : ℝ) < (m : ℝ) ^ ((21 : ℝ) / 100) / 2 := by positivity
      linarith
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        (m : ℝ) ^ ((21 : ℝ) / (100 : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / (10 : ℝ)) / (Real.log (m : ℝ)) ^ (130 : ℕ)}
    set J : ℕ := Nat.log 2 m + 1
    set Dj : ℕ → ℕ := fun j => 2 ^ j * Plo
    set validJ : Finset ℕ := (Finset.range J).filter (fun j => Dj j ≤ Phi)
    let Dblk : ℕ → Finset ℕ := fun D => (Finset.Ioc D (2 * D)).filter (fun d =>
      ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊H⌋₊)
    set Ufin : Finset ℕ := validJ.biUnion (fun j => Dblk (Dj j))
    let f : ℕ → ℕ := fun n => if hn : n ∈ S then Classical.choose hn.2.2 else 0
    have hmaps : Set.MapsTo f S (Ufin : Set ℕ) := by
      intro n hn
      have hf : f n = Classical.choose hn.2.2 := dif_pos hn
      have hspec := Classical.choose_spec hn.2.2
      set p := Classical.choose hn.2.2
      rw [hf]; show p ∈ Ufin; rw [Finset.mem_biUnion]
      have hp_gt_Plo : Plo < p := (Nat.floor_lt' (by
        intro hp0
        have hp_lt := hspec.2.2.1
        rw [hp0, Nat.cast_zero] at hp_lt
        have : (0 : ℝ) < (m : ℝ) ^ ((21 : ℝ) / 100) := by positivity
        linarith)).mpr hspec.2.2.1
      have hp_le_Phi : p ≤ Phi := Nat.le_floor hspec.2.2.2
      have hp_le_m : p ≤ m := by
        have h1 : (p : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) :=
          hspec.2.2.2.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
        have h2 : (m : ℝ) ^ ((3 : ℝ) / 10) ≤ (m : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (m : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
        exact_mod_cast h1.trans h2
      set j := Nat.log 2 ((p - 1) / Plo)
      have hq_pos : 1 ≤ (p - 1) / Plo := Nat.div_pos (by omega) hPlo_pos
      have h2j_le : 2 ^ j ≤ (p - 1) / Plo := Nat.pow_log_le_self 2 (by omega)
      have h2j1_gt : (p - 1) / Plo < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hDj_lt_p : Dj j < p := by
        have hmul := Nat.mul_le_mul_right Plo h2j_le
        have hdiv := Nat.div_mul_le_self (p - 1) Plo
        dsimp only [Dj]; omega
      have hp_le_2Dj : p ≤ 2 * Dj j := by
        have hmul := Nat.mul_le_mul_right Plo (show (p - 1) / Plo + 1 ≤ 2 ^ (j + 1) from h2j1_gt)
        have hdiv : p - 1 < ((p - 1) / Plo + 1) * Plo := by
          have := Nat.div_add_mod (p - 1) Plo; have := Nat.mod_lt (p - 1) hPlo_pos; nlinarith
        have h2j : 2 ^ (j + 1) * Plo = 2 * Dj j := by dsimp only [Dj]; rw [pow_succ]; ring
        omega
      have hj_lt : j < J := by
        have h2 : j ≤ Nat.log 2 m := Nat.log_mono_right ((Nat.div_le_self _ _).trans (by omega))
        dsimp only [J]; omega
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by omega⟩, ?_⟩
      dsimp only [Dblk]; rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hDj_lt_p, hp_le_2Dj⟩, n / p ^ 2, ?_, ?_⟩
      · have heq : n / p ^ 2 * p ^ 2 = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hspec.2.1
        rw [heq]; exact hn.1
      · have heq : n / p ^ 2 * p ^ 2 = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hspec.2.1
        rw [heq]; exact hn.2.1
    have hinj : Set.InjOn f S := by
      intro n1 hn1 n2 hn2 heq
      have hf1 : f n1 = Classical.choose hn1.2.2 := dif_pos hn1
      have hf2 : f n2 = Classical.choose hn2.2.2 := dif_pos hn2
      set p := Classical.choose hn1.2.2
      have hp1 := Classical.choose_spec hn1.2.2
      have hp2 := Classical.choose_spec hn2.2.2
      have hp_eq : Classical.choose hn2.2.2 = p := by rw [← hf2, ← heq, hf1]
      have hdvd1 : p ^ 2 ∣ n1 := hp1.2.1
      have hdvd2 : p ^ 2 ∣ n2 := hp_eq ▸ hp2.2.1
      have hp2_gt : ⌊(m : ℝ) ^ ((1 : ℝ) / (5 : ℝ))⌋₊ < p ^ 2 := by
        have hsq : (m : ℝ) ^ ((21 : ℝ) / 50) < (p : ℝ) ^ (2 : ℕ) := by
          have h1 := pow_lt_pow_left₀ hp1.2.2.1 (by positivity) (by norm_num : 2 ≠ 0)
          have h2 : ((m : ℝ) ^ ((21 : ℝ) / 100)) ^ (2 : ℕ) = (m : ℝ) ^ ((21 : ℝ) / 50) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
          linarith
        have hmono : (m : ℝ) ^ ((1 : ℝ) / 5) ≤ (m : ℝ) ^ ((21 : ℝ) / 50) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5))
        have hlt_r : (⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hlt_r
      rcases le_total n1 n2 with hle | hle
      · have hzero := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdvd2 hdvd1)
          (by have := hn1.1; have := hn2.2.1; omega)
        omega
      · have hzero := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdvd1 hdvd2)
          (by have := hn2.1; have := hn1.2.1; omega)
        omega
    have hS_le : S.ncard ≤ Ufin.card := by
      have h1 := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet Ufin)
      rwa [Set.ncard_coe_finset] at h1
    have hUfin_le : (Ufin.card : ℝ) ≤ ∑ j ∈ validJ, ((Dblk (Dj j)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm_j : ∀ j ∈ validJ, ((Dblk (Dj j)).card : ℝ) ≤
        Ctot * H * (1 / U + U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
          U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ)) := by
      intro j hj
      have hj_le_Phi : Dj j ≤ Phi := (Finset.mem_filter.mp hj).2
      have hDj_lo : (m : ℝ) ^ ((21 : ℝ) / 100) / 2 ≤ (Dj j : ℝ) :=
        hPlo_ge.trans (by exact_mod_cast Nat.le_mul_of_pos_left Plo (by positivity))
      have hDj_hi : (Dj j : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) :=
        (by exact_mod_cast hj_le_Phi : (Dj j : ℝ) ≤ (Phi : ℝ)).trans (Nat.floor_le (by positivity))
      have hb := hblk m (Dj j) (by omega) hDj_lo hDj_hi
      set Δj := (Dj j : ℝ) / H
      have hΔj_lo : (m : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ Δj := by
        dsimp only [Δj, H]; rw [le_div_iff₀ hH_pos]
        have : (m : ℝ) ^ ((1 : ℝ) / 100) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((21 : ℝ) / 100) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        linarith
      have hΔj_hi : Δj ≤ (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
        dsimp only [Δj, H]; rw [div_le_iff₀ hH_pos]
        have hmul : (m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 5) =
            (m : ℝ) ^ ((3 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ) := by
          have : (m : ℝ) ^ ((1 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 5) = (m : ℝ) ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_add hm_pos]; norm_num
          rw [div_mul_eq_mul_div, this]
        linarith
      have hsq_le : U ^ (93 : ℕ) / Real.sqrt Δj ≤ U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt hΔj_lo)
      have hΔ2_le : Δj ^ (2 : ℕ) / H ≤ 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hΔj_hi 2
        have hrhs_pow : ((m : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (m : ℝ)) ^ (130 : ℕ)) ^ (2 : ℕ) =
            H / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
          rw [div_pow]
          have hnum : ((m : ℝ) ^ ((1 : ℝ) / 10)) ^ (2 : ℕ) = H := by
            dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
          have hden : ((Real.log (m : ℝ)) ^ (130 : ℕ)) ^ (2 : ℕ) = (Real.log (m : ℝ)) ^ (260 : ℕ) := by
            rw [← pow_mul]
          rw [hnum, hden]
        rw [hrhs_pow] at h1
        have h2 := div_le_div_of_nonneg_right h1 hH_pos.le
        have hrew : H / (Real.log (m : ℝ)) ^ (260 : ℕ) / H = 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
          field_simp [hH_pos.ne']
        linarith
      have h3_le : Δj ^ (2 : ℕ) / H * U ^ (133 : ℕ) ≤ U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hΔ2_le (by positivity : 0 ≤ U ^ (133 : ℕ))
        linarith [show 1 / (Real.log (m : ℝ)) ^ (260 : ℕ) * U ^ (133 : ℕ) =
          U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ) by ring]
      have hsum_le : 1 / U + U ^ (93 : ℕ) / Real.sqrt Δj + Δj ^ (2 : ℕ) / H * U ^ (133 : ℕ) ≤
          1 / U + U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
            U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ) := by linarith
      exact hb.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have hJ_le : (validJ.card : ℝ) ≤ 4 * Real.log (m : ℝ) := by
      have hc : validJ.card ≤ J := (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (Finset.card_range _).le
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog_le
      have hlog2_lo : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul := mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m))
      have hJ_r : (J : ℝ) = (Nat.log 2 m : ℝ) + 1 := by dsimp only [J]; push_cast; ring
      have hc_r : (validJ.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast hc
      linarith
    have hS_bound : (S.ncard : ℝ) ≤
        4 * Real.log (m : ℝ) * (Ctot * H *
          (1 / U + U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
            U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ))) := by
      have h1 : (S.ncard : ℝ) ≤ (Ufin.card : ℝ) := by exact_mod_cast hS_le
      have h2 := hUfin_le.trans (Finset.sum_le_sum hterm_j)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hJ_le (by positivity : 0 ≤ Ctot * H *
        (1 / U + U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
          U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ)))
      linarith
    have hdiv := div_le_div_of_nonneg_right hS_bound hH_pos.le
    have hrew : 4 * Real.log (m : ℝ) * (Ctot * H *
        (1 / U + U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
          U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ))) / H =
        4 * Ctot * (Real.log (m : ℝ) / U +
          Real.log (m : ℝ) * U ^ (93 : ℕ) / Real.sqrt ((m : ℝ) ^ ((1 : ℝ) / 100) / 2) +
          Real.log (m : ℝ) * U ^ (133 : ℕ) / (Real.log (m : ℝ)) ^ (260 : ℕ)) := by
      field_simp [hH_pos.ne']
    linarith

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H2_R1
