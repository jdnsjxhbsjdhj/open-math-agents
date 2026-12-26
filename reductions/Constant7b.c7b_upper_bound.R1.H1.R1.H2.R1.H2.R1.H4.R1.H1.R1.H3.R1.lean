import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1
-- Credit: @bigdegenenergy
-- Reduces the inhomogeneous primitive linear independence measure for (1, pi, omega) to:
-- (H1) Explicit sharp numerical bounds 131/100 <= omega <= 132/100 and the Chowla-Selberg
--      identity pi * omega^2 = Gamma(1/4)^4 / 32 for the half-lemniscate integral omega, and
-- (H2) Effective lower bound for the normalized complex period linear form
--      (2*c) + (-a*I)*(2*pi*I) + b*(2*omega) on G = G_a x G_m x E in terms of the two-period
--      height B = max(a, |b|) in the genuinely close regime 1/2 <= |a*pi + b*omega| and
--      |a*pi + b*omega + c| < 1/2.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Real Complex

/-- Pillar H1: Sharp explicit brackets `131/100 <= omega <= 132/100` and the Chowla-Selberg
identity `pi * omega^2 = Gamma(1/4)^4 / 32` for the half-lemniscate constant `omega`. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  (131 / 100 : ℝ) ≤ ω ∧ ω ≤ (132 / 100 : ℝ) ∧
    Real.pi * ω ^ 2 = (Real.Gamma (1 / 4)) ^ 4 / 32

/-- Pillar H2: Effective lower bound for the normalized complex period linear form
`(2*c) + (-a*I)*(2*pi*I) + b*(2*omega)` in terms of the two-period height `B = max(a, |b|)`
in the genuinely close inhomogeneous regime `1/2 <= |a*pi + b*omega|` and
`|a*pi + b*omega + c| < 1/2`. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ B₀ : ℕ, ∀ (a b c : ℤ),
    0 < a →
    b ≠ 0 →
    c ≠ 0 →
    Int.gcd a (Int.gcd b c) = 1 →
    (1 / 2 : ℝ) ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω| →
    |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| < (1 / 2 : ℝ) →
    B₀ ≤ max a.natAbs b.natAbs →
    c.natAbs ≤ 5 * max a.natAbs b.natAbs + 1 →
    Real.exp (-(89 * (10 : ℝ) ^ 8) * Real.log (max a.natAbs b.natAbs : ℝ)) ≤
      ‖((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
        (b : ℂ) * (2 * (ω : ℂ))‖

private lemma complex_period_form_norm (a b c : ℤ) (ω : ℝ) :
    ‖((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
        (b : ℂ) * (2 * (ω : ℂ))‖ =
      2 * |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| := by
  have heq :
      ((2 * c : ℤ) : ℂ) + (-(a : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) +
        (b : ℂ) * (2 * (ω : ℂ)) =
        (((2 * ((a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ))) : ℝ) : ℂ) := by
    push_cast
    have hi : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    calc (2 : ℂ) * (c : ℂ) + -(a : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) +
            (b : ℂ) * (2 * (ω : ℂ))
        = (2 : ℂ) * (c : ℂ) - 2 * (a : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) +
            2 * (b : ℂ) * (ω : ℂ) := by ring
      _ = (2 : ℂ) * (c : ℂ) - 2 * (a : ℂ) * (Real.pi : ℂ) * (-1) +
            2 * (b : ℂ) * (ω : ℂ) := by rw [hi]
      _ = 2 * ((a : ℂ) * (Real.pi : ℂ) + (b : ℂ) * (ω : ℂ) + (c : ℂ)) := by ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma int_abs_cast_eq (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem main : H1 → H2 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with ⟨hω_lo, hω_hi, _⟩
  rcases h2 with ⟨B₀, hH2⟩
  refine ⟨max (6 * B₀ + 6) 10, ?_⟩
  intro a b c ha hb hc hgcd hlt1 hM_ge
  set M : ℕ := max a.natAbs (max b.natAbs c.natAbs)
  have hM_ge10 : 10 ≤ M := le_trans (le_max_right _ _) hM_ge
  have hM_ge6B : 6 * B₀ + 6 ≤ M := le_trans (le_max_left _ _) hM_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
  -- Case 1: |a*pi + b*omega + c| >= 1/2 is immediate since M >= 10
  by_cases hhalf : (1 / 2 : ℝ) ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)|
  · have hpow_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) := by
      have h1 : (2 : ℝ) ^ (9 * 10 ^ 9 : ℕ) ≤ (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hM_ge2 _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (9 * 10 ^ 9 : ℕ) := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 9 * 10 ^ 9))
      linarith
    have hinv : (1 : ℝ) / (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpow_ge2
    exact le_trans hinv hhalf
  · push Not at hhalf
    -- Case 2: |a*pi + b*omega| < 1/2 is impossible with |c| >= 1 and |a*pi + b*omega + c| < 1/2
    have hlin_ge : (1 / 2 : ℝ) ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω| := by
      by_contra hlt_half
      push Not at hlt_half
      have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
        rw [int_abs_cast_eq]
        have : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
        exact_mod_cast this
      have htri : |(c : ℝ)| ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| +
          |(a : ℝ) * Real.pi + (b : ℝ) * ω| := by
        have h1 := abs_sub_le (c : ℝ) (-((a : ℝ) * Real.pi + (b : ℝ) * ω)) 0
        rw [sub_zero, sub_zero, sub_neg_eq_add, abs_neg, add_comm (c : ℝ)] at h1
        linarith
      linarith
    -- Bound c.natAbs in terms of B = max a.natAbs b.natAbs
    set B : ℕ := max a.natAbs b.natAbs
    have hB_pos_nat : 1 ≤ B := by
      have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (by omega)
      exact le_trans ha1 (le_max_left _ _)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hB_le_M_nat : B ≤ M := by
      dsimp [B, M]
      exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hB_le_M : (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hB_le_M_nat
    have hc_le_5B : c.natAbs ≤ 5 * B + 1 := by
      have htri : |(c : ℝ)| ≤ |(a : ℝ) * Real.pi + (b : ℝ) * ω + (c : ℝ)| +
          |(a : ℝ) * Real.pi + (b : ℝ) * ω| := by
        have h1 := abs_sub_le (c : ℝ) (-((a : ℝ) * Real.pi + (b : ℝ) * ω)) 0
        rw [sub_zero, sub_zero, sub_neg_eq_add, abs_neg, add_comm (c : ℝ)] at h1
        linarith
      have hω_pos : 0 < ω := by dsimp [ω]; linarith
      have hsum : |(a : ℝ) * Real.pi + (b : ℝ) * ω| ≤ |(a : ℝ)| * Real.pi + |(b : ℝ)| * ω := by
        calc |(a : ℝ) * Real.pi + (b : ℝ) * ω|
            ≤ |(a : ℝ) * Real.pi| + |(b : ℝ) * ω| := abs_add_le _ _
          _ = |(a : ℝ)| * |Real.pi| + |(b : ℝ)| * |ω| := by rw [abs_mul, abs_mul]
          _ = |(a : ℝ)| * Real.pi + |(b : ℝ)| * ω := by
              rw [abs_of_pos Real.pi_pos, abs_of_pos hω_pos]
      have hpi_le : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have haB : |(a : ℝ)| ≤ (B : ℝ) := by
        rw [int_abs_cast_eq]
        exact_mod_cast le_max_left a.natAbs b.natAbs
      have hbB : |(b : ℝ)| ≤ (B : ℝ) := by
        rw [int_abs_cast_eq]
        exact_mod_cast le_max_right a.natAbs b.natAbs
      have hreal : (c.natAbs : ℝ) ≤ 5 * (B : ℝ) + 1 := by
        rw [← int_abs_cast_eq]
        nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ), Real.pi_pos]
      exact_mod_cast hreal
    have hM_le_6B : M ≤ 6 * B := by
      dsimp [M]
      have h1 : a.natAbs ≤ B := le_max_left _ _
      have h2 : b.natAbs ≤ B := le_max_right _ _
      omega
    have hB_ge_B0 : B₀ ≤ B := by omega
    have hres := hH2 a b c ha hb hc hgcd hlin_ge hhalf hB_ge_B0 hc_le_5B
    rw [complex_period_form_norm] at hres
    have hB_cast : (max (a.natAbs : ℝ) (b.natAbs : ℝ)) = (B : ℝ) := by
      dsimp [B]; push_cast; rfl
    rw [hB_cast] at hres
    -- Compare (1 / M^(9*10^9)) <= (1/2) * exp(-(89*10^8) * log B)
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hB_pos hB_le_M
    have hlogM_ge : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM_ge2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcmp : -(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ) + Real.log 2 ≤
        -(89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ) := by
      have h1 : Real.log 2 ≤ (10 : ℝ) ^ 8 * Real.log (M : ℝ) := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        nlinarith
      nlinarith
    have hexp_cmp : 2 * Real.exp (-(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ)) ≤
        Real.exp (-(89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) := by
      calc 2 * Real.exp (-(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ))
          = Real.exp (Real.log 2) * Real.exp (-(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ)) := by
              rw [Real.exp_log (by norm_num)]
        _ = Real.exp (-(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ) + Real.log 2) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) := Real.exp_le_exp.mpr hcmp
    have hM_pow : Real.exp (-(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ)) =
        (1 : ℝ) / (M : ℝ) ^ (9 * 10 ^ 9 : ℕ) := by
      rw [show -(9 * (10 : ℝ) ^ 9) * Real.log (M : ℝ) =
          -(((9 * 10 ^ 9 : ℕ) : ℝ) * Real.log (M : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hM_pos, one_div]
    rw [hM_pow] at hexp_cmp
    linarith

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
