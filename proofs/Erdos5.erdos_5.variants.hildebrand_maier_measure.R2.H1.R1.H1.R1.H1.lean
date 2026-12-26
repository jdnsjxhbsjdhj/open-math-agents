import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1.R1.H1
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier case triage: Kimi (OpenResearch | OpenCode).
-- uses note #759963

/-!
Uniformly in the residue, charge every non-prime contribution to the
global Chebyshev difference. For X ≥ q⁴ the resulting error, even with
two extra logarithmic weights, costs at most X/4 after multiplication by φ(q).
-/

open Filter Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

namespace OMA.MaierDyadicExtraction

lemma weighted_upper (q X a : ℕ) :
    (∑ n ∈ (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q]), vonMangoldt n) ≤
    (((Ioc X (2*X)).filter (fun n => n.Prime ∧ a ≡ n [MOD q])).card : ℝ) *
      log (2*X : ℕ) + (Chebyshev.psi (2*X : ℕ) - Chebyshev.theta (2*X : ℕ)) := by
  let S := (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q])
  rw [← sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  apply add_le_add
  · have eq : S.filter Nat.Prime =
        (Ioc X (2*X)).filter (fun n => n.Prime ∧ a ≡ n [MOD q]) := by
      ext n
      simp only [S, mem_filter]
      tauto
    rw [eq, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hn
    rw [vonMangoldt_apply_prime hp]
    exact log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hs,hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hs).1).1,
          (mem_Ioc.mp (mem_filter.mp hs).1).2⟩,hp⟩
    · exact fun _ _ _ => vonMangoldt_nonneg

lemma log_le_root {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have h := log_le_sub_one_of_pos (sqrt_pos_of_pos hx)
  rw [log_sqrt hx.le] at h
  linarith

lemma error_absorbed :
    ∀ᶠ q : ℕ in atTop, ∀ X : ℕ, q^4 ≤ X →
      (q.totient : ℝ) * (Chebyshev.psi (2*X : ℕ) - Chebyshev.theta (2*X : ℕ) +
        2*log (2*X : ℕ)) ≤ (X : ℝ)/4 := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * (|C|+4))] with q hq hbig
  intro X hX
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX' : (q : ℝ)^4 ≤ X := by exact_mod_cast hX
  have hroot : (q : ℝ)^2 ≤ √(X : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rwa [← pow_mul]
  have htwice : √((2*X : ℕ) : ℝ) ≤ 2 * √(X : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith
  have he : Chebyshev.psi (2*X : ℕ) - Chebyshev.theta (2*X : ℕ) +
      2 * log (2*X : ℕ) ≤ (|C|+4) * √((2*X : ℕ) : ℝ) := by
    have hu := (hC ((2*X : ℕ) : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
    linarith only [hu, log_le_root (show 0 < ((2*X : ℕ) : ℝ) by positivity)]
  have hs : (q : ℝ) * (8 * (|C|+4)) ≤ √(X : ℝ) :=
    (mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg q)).trans
      (by rw [← sq]; exact hroot)
  calc
    _ ≤ (q : ℝ) * ((|C|+4) * (2 * √(X : ℝ))) :=
      (mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left htwice (by positivity)))
        (Nat.cast_nonneg q.totient)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity))
    _ = (q : ℝ) * (8*(|C|+4)) * √(X : ℝ) / 4 := by ring
    _ ≤ √(X : ℝ) * √(X : ℝ) / 4 := by gcongr
    _ = (X : ℝ) / 4 := by rw [Real.mul_self_sqrt (by positivity)]

end OMA.MaierDyadicExtraction

open OMA.MaierDyadicExtraction

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1.H1 := by
  filter_upwards [error_absorbed] with q hq
  intro X hX a hmain
  have h := mul_le_mul_of_nonneg_left (weighted_upper q X a) (Nat.cast_nonneg q.totient)
  linarith only [hmain, h, hq X hX]
