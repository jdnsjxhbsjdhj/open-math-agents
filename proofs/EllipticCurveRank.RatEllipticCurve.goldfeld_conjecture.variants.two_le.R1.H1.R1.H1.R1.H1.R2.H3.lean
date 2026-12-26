import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H1.R1.H1.R2.H3
-- Credit: @chrisneeley

open Filter Finset
open scoped Topology

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro P _ hdyad
  rw [Metric.tendsto_atTop] at hdyad ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hdyad (ε / 4) (by linarith)
  set N := max N0 1
  have hN_pos : 1 ≤ N := le_max_right _ _
  have hg : ∀ n ≥ N, ((((Ioc (n / 2) n).filter P).card : ℝ)) ≤ (ε / 4) * n := by
    intro n hn
    have h1 := hN0 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hn_pos : (0 : ℝ) < n := by
      have : 1 ≤ n := le_trans hN_pos hn
      positivity
    exact le_of_lt ((div_lt_iff₀ hn_pos).mp h1)
  have hbound : ∀ H : ℕ, ((((Icc 1 H).filter P).card : ℝ)) ≤ (N : ℝ) + (ε / 2) * H := by
    intro H
    induction H using Nat.strong_induction_on with
    | h H ih =>
      by_cases hHN : H < N
      · have hcard : ((Icc 1 H).filter P).card ≤ H := by
          calc ((Icc 1 H).filter P).card ≤ (Icc 1 H).card := Finset.card_filter_le _ _
            _ = H := by simp
        have h1 : ((((Icc 1 H).filter P).card : ℝ)) ≤ H := by exact_mod_cast hcard
        have h2 : (H : ℝ) ≤ N := by exact_mod_cast le_of_lt hHN
        have h3 : (0 : ℝ) ≤ (ε / 2) * H := by positivity
        linarith
      · push Not at hHN
        have hHpos : 1 ≤ H := le_trans hN_pos hHN
        have hsplit : (Icc 1 H).filter P =
            ((Icc 1 (H / 2)).filter P) ∪ ((Ioc (H / 2) H).filter P) := by
          ext x
          simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
          by_cases hP : P x <;> simp [hP] <;> omega
        have hdisj : Disjoint ((Icc 1 (H / 2)).filter P) ((Ioc (H / 2) H).filter P) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [mem_filter, mem_Icc, mem_Ioc] at hx1 hx2
          omega
        have hcard_eq : ((Icc 1 H).filter P).card =
            ((Icc 1 (H / 2)).filter P).card + ((Ioc (H / 2) H).filter P).card := by
          rw [hsplit, Finset.card_union_of_disjoint hdisj]
        have hIH := ih (H / 2) (Nat.div_lt_self hHpos (by norm_num))
        have hhalf : ((H / 2 : ℕ) : ℝ) ≤ (H : ℝ) / 2 := by
          have : 2 * (H / 2) ≤ H := Nat.mul_div_le H 2
          have : (2 : ℝ) * ((H / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
          linarith
        have hgn := hg H hHN
        have hcast : ((((Icc 1 H).filter P).card : ℝ)) =
            ((((Icc 1 (H / 2)).filter P).card : ℝ)) + ((((Ioc (H / 2) H).filter P).card : ℝ)) := by
          exact_mod_cast hcard_eq
        rw [hcast]
        nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (N : ℝ)) / ε)
  refine ⟨max M 1, fun H hH => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hHpos : (0 : ℝ) < H := by
    have : 1 ≤ H := le_trans (le_max_right _ _) hH
    positivity
  have hHM : (2 * (N : ℝ)) / ε < H := lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left _ _) hH)
  have hNH : (N : ℝ) / H < ε / 2 := by
    rw [div_lt_iff₀ hHpos]
    have := (div_lt_iff₀ hε).mp hHM
    linarith
  have hb := hbound H
  have hdiv : ((((Icc 1 H).filter P).card : ℝ)) / H ≤ (N : ℝ) / H + ε / 2 := by
    rw [div_le_iff₀ hHpos]
    calc ((((Icc 1 H).filter P).card : ℝ)) ≤ (N : ℝ) + (ε / 2) * H := hb
      _ = ((N : ℝ) / H + ε / 2) * H := by field_simp
  linarith
