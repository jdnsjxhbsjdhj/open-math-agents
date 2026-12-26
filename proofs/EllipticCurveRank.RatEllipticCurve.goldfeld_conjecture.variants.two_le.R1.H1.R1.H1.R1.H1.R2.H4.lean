import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the smooth-number density-zero bound for `(Nat.log 2 H / 4)`-smooth integers. -/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H4

open Filter
open scoped Topology

lemma smooth_card_pow_four_le {H : ℕ} (hH : 1 ≤ H) :
    (Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card ^ 4 ≤ H ^ 3 := by
  set k : ℕ := Nat.log 2 H / 4
  have hc1 : (Nat.smoothNumbersUpTo H k).card ≤ 2 ^ k.primesBelow.card * H.sqrt :=
    Nat.smoothNumbersUpTo_card_le H k
  have hkp : k.primesBelow.card ≤ k := by
    have hsub : k.primesBelow ⊆ Finset.range k := fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_of_mem_primesBelow hp)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hc2 : (Nat.smoothNumbersUpTo H k).card ≤ 2 ^ k * H.sqrt :=
    hc1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hkp))
  have h4k : 4 * k ≤ Nat.log 2 H := by omega
  have h2k4 : (2 ^ k) ^ 4 ≤ H := by
    rw [← pow_mul, mul_comm k 4]
    exact Nat.pow_le_of_le_log (by omega) h4k
  have hsq2 : H.sqrt ^ 2 ≤ H := by
    simpa [sq] using Nat.sqrt_le H
  calc
    (Nat.smoothNumbersUpTo H k).card ^ 4
        ≤ (2 ^ k * H.sqrt) ^ 4 := Nat.pow_le_pow_left hc2 4
    _ = (2 ^ k) ^ 4 * (H.sqrt ^ 2) ^ 2 := by ring
    _ ≤ H * H ^ 2 := Nat.mul_le_mul h2k4 (Nat.pow_le_pow_left hsq2 2)
    _ = H ^ 3 := by ring

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H4

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2.H4 := by
  open Filter in
  open scoped Topology in
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2.H4
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun H ↦ lt_of_lt_of_le ha (by positivity)
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / a ^ 4)
    filter_upwards [eventually_ge_atTop (max N 1)] with H hH
    have hH1 : 1 ≤ H := le_trans (le_max_right N 1) hH
    have hHN : N ≤ H := le_trans (le_max_left N 1) hH
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hpow4 : (((Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card : ℝ) / H) ^ 4 < a ^ 4 := by
      have hc4 : ((Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card : ℝ) ^ 4 ≤ (H : ℝ) ^ 3 := by
        exact_mod_cast
          OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H4.smooth_card_pow_four_le
            hH1
      have h1 : (((Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card : ℝ) / H) ^ 4 ≤ 1 / (H : ℝ) := by
        rw [div_pow]
        calc
          ((Nat.smoothNumbersUpTo H (Nat.log 2 H / 4)).card : ℝ) ^ 4 / (H : ℝ) ^ 4
              ≤ (H : ℝ) ^ 3 / (H : ℝ) ^ 4 :=
                div_le_div_of_nonneg_right hc4 (by positivity)
          _ = 1 / (H : ℝ) := by field_simp [hHpos.ne']
      have h2 : 1 / (H : ℝ) < a ^ 4 := by
        have hlt : 1 / a ^ 4 < (H : ℝ) := hN.trans_le (by exact_mod_cast hHN)
        rw [div_lt_iff₀ hHpos]
        have := (div_lt_iff₀ (show (0 : ℝ) < a ^ 4 by positivity)).mp hlt
        linarith
      exact h1.trans_lt h2
    exact lt_of_pow_lt_pow_left₀ 4 ha.le hpow4
