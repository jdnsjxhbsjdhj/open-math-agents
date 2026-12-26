import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H2.R1.H2.R2.H1.R1.H3: put b_p = 1/(p-1) >= 0. Then
-- 1 + 1/p <= 1 + b_p, and by induction prod (1 + b_p) * (1 - sum b_p) <= 1 (one step:
-- (1 + b)(1 - b - B) = (1 - B) - b(b + B)). With sum b_p <= 1/3 the product is at most 3/2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H3 := by
  show ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 3 →
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ 3 / 2
  intro S hS hsum
  have key : ∀ T : Finset ℕ, (∀ p ∈ T, 2 ≤ p) →
      (∏ p ∈ T, (1 + 1 / ((p : ℚ) - 1))) * (1 - ∑ p ∈ T, 1 / ((p : ℚ) - 1)) ≤ 1 ∧
        0 ≤ ∏ p ∈ T, (1 + 1 / ((p : ℚ) - 1)) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      simp
    · intro a T ha ih hT
      have ha2 : (2 : ℚ) ≤ a := by exact_mod_cast hT a (Finset.mem_insert_self a T)
      have hb : 0 ≤ 1 / ((a : ℚ) - 1) := div_nonneg zero_le_one (by linarith)
      obtain ⟨h1, h2⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
      have hB : 0 ≤ ∑ p ∈ T, 1 / ((p : ℚ) - 1) := Finset.sum_nonneg fun p hp => by
        have : (2 : ℚ) ≤ p := by exact_mod_cast hT p (Finset.mem_insert_of_mem hp)
        exact div_nonneg zero_le_one (by linarith)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      constructor
      · nlinarith [mul_nonneg h2 (mul_nonneg hb (add_nonneg hb hB))]
      · exact mul_nonneg (by linarith) h2
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 1 / ((p : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have : (2 : ℚ) ≤ p := by exact_mod_cast hS p hp
      have : 0 ≤ 1 / (p : ℚ) := div_nonneg zero_le_one (by linarith)
      linarith
    · intro p hp
      have : (2 : ℚ) ≤ p := by exact_mod_cast hS p hp
      have : 1 / (p : ℚ) ≤ 1 / ((p : ℚ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
  obtain ⟨k1, k2⟩ := key S hS
  have hQ : ∏ p ∈ S, (1 + 1 / ((p : ℚ) - 1)) ≤ 3 / 2 := by
    nlinarith [mul_nonneg k2 (sub_nonneg.mpr hsum)]
  linarith
