import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H2

open Filter Topology

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1.H2 := by
  open Filter Topology in
  intro B seq hB hseq
  let K : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ => Set.Icc (-B) B
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hseq_mem : ∀ n : ℕ, seq n ∈ K := by
    intro n k _
    have hle : |seq n k| ≤ B := by
      have h1 : ((k : ℝ) + 1) ^ 4 * |seq n k| ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ 4 * |seq n j| :=
        Summable.le_tsum (hseq n).1 k fun j _ => by positivity
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
      have h2 : |seq n k| ≤ ((k : ℝ) + 1) ^ 4 * |seq n k| := by
        nlinarith [abs_nonneg (seq n k)]
      exact h2.trans (h1.trans (hseq n).2)
    exact abs_le.mp hle
  obtain ⟨c, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.isSeqCompact hseq_mem
  have hpt : ∀ k : ℕ, Tendsto (fun n : ℕ => seq (φ n) k) atTop (nhds (c k)) := by
    intro k
    exact (tendsto_pi_nhds.mp hφ_tendsto) k
  have hc_range_le : ∀ N : ℕ, (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 4 * |c k|) ≤ B := by
    intro N
    have htend : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 4 * |seq (φ n) k|)
        atTop (nhds (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 4 * |c k|)) := by
      refine tendsto_finsetSum _ fun k _ => ?_
      exact ((hpt k).abs).const_mul _
    refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hsum_le : (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 4 * |seq (φ n) k|) ≤
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * |seq (φ n) k| :=
      Summable.sum_le_tsum (Finset.range N) (fun k _ => by positivity) (hseq (φ n)).1
    exact hsum_le.trans (hseq (φ n)).2
  have hc_wt4 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 4 * |c k|) :=
    summable_of_sum_range_le (fun k => by positivity) hc_range_le
  have hc_wt4_le : (∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * |c k|) ≤ B :=
    le_of_tendsto hc_wt4.hasSum.tendsto_sum_nat (Eventually.of_forall hc_range_le)
  have hc_wt3 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |c k|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hc_wt4
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((k : ℝ) + 1) ^ 3 * |c k| = 1 * (((k : ℝ) + 1) ^ 3 * |c k|) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 3 * |c k|) := by gcongr
      _ = ((k : ℝ) + 1) ^ 4 * |c k| := by ring
  refine ⟨φ, c, hφ_mono, hc_wt3, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * B / ε)
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have htail_lt : 2 * B / ((M : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 4 * B < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith
  have hhead_tend : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 3 * |c k - c k| := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact (((hpt k).sub tendsto_const_nhds).abs).const_mul _
  rw [Metric.tendsto_atTop] at hhead_tend
  obtain ⟨N0, hN0⟩ := hhead_tend (ε / 2) (by positivity)
  refine ⟨N0, fun n hn => ?_⟩
  have hseq_wt3 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |seq (φ n) k|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hseq (φ n)).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((k : ℝ) + 1) ^ 3 * |seq (φ n) k| = 1 * (((k : ℝ) + 1) ^ 3 * |seq (φ n) k|) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 3 * |seq (φ n) k|) := by gcongr
      _ = ((k : ℝ) + 1) ^ 4 * |seq (φ n) k| := by ring
  have hdiff_wt3 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hseq_wt3.add hc_wt3)
    have htri : |seq (φ n) k - c k| ≤ |seq (φ n) k| + |c k| := abs_sub _ _
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  have hsplit : (∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) =
      (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) +
      (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 3 * |seq (φ n) (k + M) - c (k + M)|) :=
    (hdiff_wt3.sum_add_tsum_nat_add M).symm
  have htail_le : (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 3 * |seq (φ n) (k + M) - c (k + M)|) ≤
      2 * B / ((M : ℝ) + 1) := by
    have h1s : Summable (fun k : ℕ => (((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)|) :=
      (hseq (φ n)).1.comp_injective (add_left_injective M)
    have h2s : Summable (fun k : ℕ => (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|) :=
      hc_wt4.comp_injective (add_left_injective M)
    have hdom_sum : Summable (fun k : ℕ =>
        (1 / ((M : ℝ) + 1)) *
          ((((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)| +
           (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|)) :=
      (h1s.add h2s).mul_left _
    have hpt_le : ∀ k : ℕ,
        (((k + M : ℕ) : ℝ) + 1) ^ 3 * |seq (φ n) (k + M) - c (k + M)| ≤
          (1 / ((M : ℝ) + 1)) *
            ((((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)| +
             (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|) := by
      intro k
      have hge : (M : ℝ) + 1 ≤ ((k + M : ℕ) : ℝ) + 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have htri : |seq (φ n) (k + M) - c (k + M)| ≤ |seq (φ n) (k + M)| + |c (k + M)| :=
        abs_sub _ _
      have hnn3 : (0 : ℝ) ≤ (((k + M : ℕ) : ℝ) + 1) ^ 3 := by positivity
      have h1 : (((k + M : ℕ) : ℝ) + 1) ^ 3 * |seq (φ n) (k + M) - c (k + M)| ≤
          (((k + M : ℕ) : ℝ) + 1) ^ 3 * (|seq (φ n) (k + M)| + |c (k + M)|) := by gcongr
      have h2 : ((M : ℝ) + 1) * ((((k + M : ℕ) : ℝ) + 1) ^ 3 * (|seq (φ n) (k + M)| + |c (k + M)|)) ≤
          (((k + M : ℕ) : ℝ) + 1) * ((((k + M : ℕ) : ℝ) + 1) ^ 3 * (|seq (φ n) (k + M)| + |c (k + M)|)) := by
        gcongr
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hM_pos]
      have hpow4 : (((k + M : ℕ) : ℝ) + 1) * ((((k + M : ℕ) : ℝ) + 1) ^ 3 * (|seq (φ n) (k + M)| + |c (k + M)|)) =
          (((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)| +
          (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)| := by ring
      linarith [mul_le_mul_of_nonneg_left h1 hM_pos.le]
    have hshift1 : (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)|) ≤ B := by
      have hsp := (hseq (φ n)).1.sum_add_tsum_nat_add M
      have hnn : 0 ≤ ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 4 * |seq (φ n) k| :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith [(hseq (φ n)).2]
    have hshift2 : (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|) ≤ B := by
      have hsp := hc_wt4.sum_add_tsum_nat_add M
      have hnn : 0 ≤ ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 4 * |c k| :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    calc
      (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 3 * |seq (φ n) (k + M) - c (k + M)|)
          ≤ ∑' k : ℕ, (1 / ((M : ℝ) + 1)) *
              ((((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)| +
               (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|) :=
            Summable.tsum_le_tsum hpt_le (hdiff_wt3.comp_injective (add_left_injective M)) hdom_sum
      _ = (1 / ((M : ℝ) + 1)) *
            ((∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 4 * |seq (φ n) (k + M)|) +
             (∑' k : ℕ, (((k + M : ℕ) : ℝ) + 1) ^ 4 * |c (k + M)|)) := by
            rw [tsum_mul_left, h1s.tsum_add h2s]
      _ ≤ (1 / ((M : ℝ) + 1)) * (B + B) := by gcongr
      _ = 2 * B / ((M : ℝ) + 1) := by ring
  have hhead_lt : (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k|) < ε / 2 := by
    have hdist := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)] at hdist
    exact hdist
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * |seq (φ n) k - c k| :=
    tsum_nonneg fun k => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htsum_nonneg, hsplit]
  linarith
