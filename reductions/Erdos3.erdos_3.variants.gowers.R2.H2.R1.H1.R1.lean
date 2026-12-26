import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1_R1

open Erdos3 Real Filter Asymptotics

/-- Local density increment. At density at least exp(-t), one can gain a
factor e while spending at most one unit of scale, provided the initial
scale exceeds t by a fixed margin. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ c B : ℝ, 0 < c ∧
  ∀ (N : ℕ) (A : Finset ℕ) (t : ℝ), 0 < N → (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k) →
    0 ≤ t → t + B < (log (log N) ^ c) → exp (-t) ≤ ((A.card : ℝ) / N) →
    ∃ (M : ℕ) (D : Finset ℕ), 0 < M ∧ M < N ∧ (D ⊆ Finset.Icc 1 M ∧ (D : Set ℕ).IsAPOfLengthFree k) ∧
      (log (log N) ^ c) ≤ (log (log M) ^ c) + 1 ∧ exp (1 - t) ≤ ((D.card : ℝ) / M)

/-- Elementary extremal facts for finite intervals. -/
def H2 : Prop := ∀ k N : ℕ, 5 ≤ k → 0 < N →
  (∃ A : Finset ℕ, (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k) ∧ A.card = r k N) ∧
  ∀ A : Finset ℕ, (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k) → ((A.card : ℝ) / N) ≤ 1

/-- Descending in interval length rules out every density above the threshold. -/
theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1.H1 := by
  intro inc facts k hk
  obtain ⟨c, B, hc, step⟩ := inc k hk
  have bound : ∀ N : ℕ, 0 < N → ∀ A : Finset ℕ, (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k) →
      ((A.card : ℝ) / N) ≤ exp (B - (log (log N) ^ c)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN A hA
      by_contra! bad
      have hp := (exp_pos _).trans bad
      have ht := log_nonpos hp.le ((facts k N hk hN).2 A hA)
      have hl := (lt_log_iff_exp_lt hp).2 bad
      obtain ⟨M, D, hM, hlt, hD, cost, gain⟩ :=
        step N A (-log (((A.card : ℝ) / N))) hN hA (by linarith) (by linarith)
          (by rw [neg_neg, exp_log hp])
      have := exp_le_exp.mp (gain.trans (ih M hlt hM D hD))
      linarith
  refine ⟨c, hc, isBigO_iff.mpr ⟨exp B, ?_⟩⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  obtain ⟨A, hA, he⟩ := (facts k N hk hN).1
  have ha := bound N hN A hA
  rw [he, exp_sub, div_le_iff₀ (by positivity : (0 : ℝ) < N)] at ha
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)]
  rw [exp_neg]
  exact ha.trans_eq (by ring)

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1_R1
