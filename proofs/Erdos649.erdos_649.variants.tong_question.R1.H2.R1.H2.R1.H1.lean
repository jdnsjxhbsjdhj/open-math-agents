import OMAReductions.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

open Real

theorem OMA.solution : OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1_H2_R1.H1 := by
  intro q
  let C : ℕ := 2 * 2^(q+1) + 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (((C : ℝ) + 1) * (q + 4) / log 2)
  refine ⟨max N 2, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := by omega
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  let n := t^(q+3)
  have hn : t ≤ n := Nat.le_self_pow (by omega) _
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnext : n + 1 ≤ t^(q+4) := by
    rw [pow_succ]
    change n + 1 ≤ n * t
    nlinarith
  have hL : log ((n : ℝ) + 1) ≤ ((q : ℝ) + 4) * t := by
    calc
      _ ≤ log ((t : ℝ)^(q+4)) := log_le_log (by positivity) (by exact_mod_cast hnext)
      _ ≤ _ := by
        rw [log_pow]
        push_cast
        have hl := log_le_sub_one_of_pos (show (0 : ℝ) < t by linarith)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmain : C * t^(q+1) < n.primeCounting := by
    have hC := (div_lt_iff₀ hlog).mp (hN.trans_le
      (show (N : ℝ) ≤ t by exact_mod_cast (show N ≤ t by omega)))
    have hpow : (1 : ℝ) ≤ (t : ℝ)^(q+1) := one_le_pow₀ (by linarith)
    suffices ((C * t^(q+1) : ℕ) : ℝ) < (n.primeCounting : ℝ) by exact_mod_cast this
    apply lt_of_lt_of_le _ (Chebyshev.pi_ge n)
    rw [lt_div_iff₀ (log_pos hnR), lt_sub_iff_add_lt]
    push_cast
    have hsmall := (log_le_log (by linarith : (0 : ℝ) < n)
      (show (n : ℝ) ≤ n + 1 by linarith)).trans hL
    calc
      _ ≤ (C : ℝ) * t^(q+1) * (((q : ℝ) + 4) * t) +
          (t : ℝ)^(q+1) * (((q : ℝ) + 4) * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (hL.trans (le_mul_of_one_le_left (by positivity) hpow))
      _ = ((C : ℝ) + 1) * (q + 4) * ((t : ℝ)^(q+1) * t) := by ring
      _ < (t : ℝ) * log 2 * ((t : ℝ)^(q+1) * t) :=
        mul_lt_mul_of_pos_right hC (by positivity)
      _ = (n : ℝ) * log 2 := by unfold n; push_cast; ring
  refine ⟨n.primesLE \ Finset.range (t+1), ?_, ?_⟩
  · have hcard := Finset.le_card_sdiff (Finset.range (t+1)) n.primesLE
    rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hcard
    have ha := Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) (q+1)
    rw [mul_pow] at ha
    have hb : t ≤ t^(q+1) := Nat.le_self_pow (by omega) _
    unfold C at hmain
    rw [add_mul, mul_assoc] at hmain
    omega
  · intro p hp
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hp
    exact ⟨Nat.prime_of_mem_primesLE h, Nat.le_of_not_lt (mt Finset.mem_range.mpr h'),
      Nat.le_of_mem_primesLE h⟩
