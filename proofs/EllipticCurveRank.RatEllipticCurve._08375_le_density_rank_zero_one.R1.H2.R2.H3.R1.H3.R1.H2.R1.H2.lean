import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

-- Credit: @bigdegenenergy

/-!
Exact Archimedean real volume integral of the positive-discriminant height locus
`{(A, B) : 4|A|^3 <= H, 27 B^2 <= H, 4 A^3 + 27 B^2 < 0}`:
proves `R1.H2`, showing that the 2D volume integral equals
`(1/5) * 2^(4/3) * 3^(-3/2) * H^(5/6)` for every `H >= 1`.
-/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2

lemma pos_disc_volume_integral (H : ℕ) (hH : 1 ≤ H) :
    (∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
      2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) =
      (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) * (H : ℝ) ^ (5 / 6 : ℝ) := by
  let L : ℝ := ((H : ℝ) / 4) ^ (1 / 3 : ℝ)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hLpos : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  have hneg :
      (∫ A in (-L)..(0 : ℝ), 2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) =
        ∫ t in (0 : ℝ)..L, 2 * ((4 * t ^ 3) / 27) ^ (1 / 2 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -L) (b := (0 : ℝ))
      (f := fun t : ℝ => 2 * ((4 * t ^ 3) / 27) ^ (1 / 2 : ℝ))
    simp only [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun A _ => ?_
    congr 2
    ring
  have hcongr :
      (∫ t in (0 : ℝ)..L, 2 * ((4 * t ^ 3) / 27) ^ (1 / 2 : ℝ)) =
        ∫ t in (0 : ℝ)..L, (2 * (4 / 27 : ℝ) ^ (1 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le hLpos.le] at ht
      exact ht.1
    have hpow : ((4 * t ^ 3) / 27) ^ (1 / 2 : ℝ) =
        (4 / 27 : ℝ) ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
      rw [show (4 * t ^ 3) / 27 = (4 / 27 : ℝ) * t ^ (3 : ℕ) by ring,
        Real.mul_rpow (by norm_num) (pow_nonneg ht0 3),
        ← Real.rpow_natCast, ← Real.rpow_mul ht0]
      norm_num
    rw [hpow, mul_assoc]
  have hrpow_int :
      (∫ t in (0 : ℝ)..L, t ^ (3 / 2 : ℝ)) = L ^ (5 / 2 : ℝ) / (5 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
    have h0 : (0 : ℝ) ^ ((3 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, sub_zero]
    norm_num
  have hLpow : L ^ (5 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.div_rpow hHpos.le (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : (4 : ℝ) ^ (5 / 6 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
  have h427 : (4 / 27 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h27 : (27 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4, h27, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h2pow : (2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  rw [hneg, hcongr, intervalIntegral.integral_const_mul, hrpow_int, hLpow, h427]
  calc (2 * ((2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ))) *
        ((H : ℝ) ^ (5 / 6 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) / (5 / 2 : ℝ))
      = (1 / 5 : ℝ) * ((8 / (2 : ℝ) ^ (5 / 3 : ℝ)) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by ring
    _ = (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by rw [← h23, h2pow]

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2.pos_disc_volume_integral
