import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3
-- adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1.R3.H2.lean by @bdolan02

/-!
Finite initial segment of the conditional bound in SSmurf's reduction of
Erdős problem 142. Divide by the positive weight at N ≥ 2. The sum of the
finitely many earlier ratios bounds each one individually.
-/

open Erdos142 Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC _ _ he
  obtain ⟨L, hL⟩ := eventually_atTop.1 he
  let w (n : ℕ) : ℝ := n * exp (-c * log (n : ℝ) ^ ε)
  let q (n : ℕ) : ℝ := (r k n : ℝ) / w n
  let S : ℝ := ∑ n ∈ Finset.range L, q n
  have hw0 (n : ℕ) : 0 ≤ w n := by positivity
  have hq0 (n : ℕ) : 0 ≤ q n :=
    div_nonneg (Nat.cast_nonneg _) (hw0 n)
  refine ⟨max C S, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro n hn
  rw [mul_assoc]
  change (r k n : ℝ) ≤ max C S * w n
  by_cases h : L ≤ n
  · have h' : (r k n : ℝ) ≤ C * w n := by
      simpa [w, mul_assoc] using hL n h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 n))
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hw : 0 < w n := mul_pos hn0 (exp_pos _)
    have h' : q n ≤ S :=
      Finset.single_le_sum (fun i _ => hq0 i) (Finset.mem_range.mpr (by omega))
    exact (div_le_iff₀ hw).mp (h'.trans (le_max_right _ _))
