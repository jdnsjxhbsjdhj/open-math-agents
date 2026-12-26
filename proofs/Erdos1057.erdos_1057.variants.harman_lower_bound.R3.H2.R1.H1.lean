import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1_H1

theorem step (N n t : ℕ) (hnt : n ≤ t) (htN : t ≤ N) (ht : 0 < t) :
    ∀ s : ℕ, n + s ≤ t →
      (((N : ℝ) - t) / t) ^ s * (N.choose n : ℝ) ≤ (N.choose (n + s) : ℝ) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : (0 : ℝ) ≤ ((N : ℝ) - t) / t := by
    apply div_nonneg _ htR.le
    have : (t : ℝ) ≤ N := by exact_mod_cast htN
    linarith
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have prev := ih (by omega)
    have key : (N.choose (n + s + 1) : ℝ) * ((n + s + 1 : ℕ) : ℝ) =
        (N.choose (n + s) : ℝ) * ((N - (n + s) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N (n + s)
    have hpos : (0 : ℝ) < ((n + s + 1 : ℕ) : ℝ) := by positivity
    have hsub : ((N - (n + s) : ℕ) : ℝ) = (N : ℝ) - ((n + s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hle1 : ((n + s + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast hs
    have hle2 : (N : ℝ) - t ≤ (N : ℝ) - ((n + s : ℕ) : ℝ) := by
      have : ((n + s : ℕ) : ℝ) ≤ t := by exact_mod_cast (show n + s ≤ t by omega)
      linarith
    have hNt : (0 : ℝ) ≤ (N : ℝ) - t := by
      have : (t : ℝ) ≤ N := by exact_mod_cast htN
      linarith
    -- r ≤ (N - (n+s)) / (n+s+1)
    have hrle : ((N : ℝ) - t) / t * ((n + s + 1 : ℕ) : ℝ) ≤ (N : ℝ) - ((n + s : ℕ) : ℝ) := by
      calc ((N : ℝ) - t) / t * ((n + s + 1 : ℕ) : ℝ) ≤ ((N : ℝ) - t) / t * t :=
            mul_le_mul_of_nonneg_left hle1 hr
        _ = (N : ℝ) - t := by field_simp
        _ ≤ _ := hle2
    have hcn : (0 : ℝ) ≤ (N.choose (n + s) : ℝ) := by positivity
    rw [show n + (s + 1) = n + s + 1 by omega]
    rw [← mul_le_mul_iff_of_pos_right hpos, key, hsub, pow_succ]
    calc (((N : ℝ) - t) / t) ^ s * (((N : ℝ) - t) / t) * (N.choose n : ℝ) * ((n + s + 1 : ℕ) : ℝ)
        = ((((N : ℝ) - t) / t) ^ s * (N.choose n : ℝ)) *
            (((N : ℝ) - t) / t * ((n + s + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (N.choose (n + s) : ℝ) * ((N : ℝ) - ((n + s : ℕ) : ℝ)) := by
        apply mul_le_mul prev hrle (by positivity) hcn

end OMA.P_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1.H1 := by
  intro N n t hnt htN ht
  have h := OMA.P_Erdos1057_erdos_1057_variants_harman_lower_bound_R3_H2_R1_H1.step
    N n t hnt htN ht (t - n) (by omega)
  rwa [show n + (t - n) = t by omega] at h
