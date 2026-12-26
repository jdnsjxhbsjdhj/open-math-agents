import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1

namespace OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1
open Filter Finset

/-- A Chebyshev upper bound at √n suffices. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (((Icc 1 n).filter fun p => Nat.Prime p ∧ p ^ 2 ≤ n).card : ℝ)
    * (Real.sqrt (Real.log (n : ℝ) / n))) atTop (nhds 0)

/-- Mean discrepancy from Poisson occupancy for the quotient intervals
(n/(k+1), n/k], counting only primes above √n. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    ((((Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2).image
      (fun p => n / p)).card : ℝ) * (Real.sqrt (Real.log (n : ℝ) / n)) - (∑ k ∈ Icc 1 n, (1 - Real.exp (-2 / ((k : ℝ) * (Real.sqrt (Real.log (n : ℝ) / n))) ^ 2))) * (Real.sqrt (Real.log (n : ℝ) / n))) atTop (nhds 0)

/-- Improper Riemann sum for 1-exp(-2/x²). -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (1 - Real.exp (-2 / ((k : ℝ) * (Real.sqrt (Real.log (n : ℝ) / n))) ^ 2))) * (Real.sqrt (Real.log (n : ℝ) / n))) atTop (nhds (Real.sqrt (2 * Real.pi)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos912_erdos_912_variants_tao_R1.H2 := by
  intro small discrepancy quad
  let w (n : ℕ) := Real.sqrt (Real.log (n : ℝ) / n)
  let S (n : ℕ) := (Icc 1 n).filter fun p => Nat.Prime p ∧ p ^ 2 ≤ n
  let L (n : ℕ) := (Icc 1 n).filter fun p => Nat.Prime p ∧ n < p ^ 2
  let Q (n : ℕ) := (L n).image fun p => n / p
  let F (n p : ℕ) := ∑ k ∈ Icc 1 (Nat.log p n), n / p ^ k
  let A (n : ℕ) := ((Icc 1 n).filter Nat.Prime).image (F n)
  have eq (n p : ℕ) (hp : p ∈ L n) : F n p = n / p := by
    obtain ⟨hi, _, h⟩ := mem_filter.mp hp
    have hl : Nat.log p n = 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by simpa using (mem_Icc.mp hi).2) h
    simp [F, hl]
  have low (n : ℕ) : Q n ⊆ A n := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1,
      (mem_filter.mp hp).2.1⟩, eq n p hp⟩
  have high (n : ℕ) : (A n).card ≤ (Q n).card + (S n).card := by
    have sub : A n ⊆ Q n ∪ (S n).image (F n) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      rcases le_or_gt (p ^ 2) n with h | h
      · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hi, hpr, h⟩, rfl⟩)
      · have hl : p ∈ L n := mem_filter.mpr ⟨hi, hpr, h⟩
        exact mem_union_left _ (mem_image.mpr ⟨p, hl, (eq n p hl).symm⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  unfold H2 at discrepancy
  unfold H3 at quad
  have hq : Tendsto (fun n => ((Q n).card : ℝ) * w n) atTop
      (nhds (Real.sqrt (2 * Real.pi))) := by
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using discrepancy.add quad
  unfold H1 at small
  have hu := hq.add small
  rw [add_zero] at hu
  have ha : Tendsto (fun n => ((A n).card : ℝ) * w n) atTop
      (nhds (Real.sqrt (2 * Real.pi))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hq hu ?_ ?_
    · intro n
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (low n)))
        (Real.sqrt_nonneg _)
    · intro n
      change ((A n).card : ℝ) * w n ≤ ((Q n).card : ℝ) * w n + ((S n).card : ℝ) * w n
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast high n) (Real.sqrt_nonneg _)
  have hs := ha.pow 2
  rw [Real.sq_sqrt (by positivity)] at hs
  intro M hM
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨N, hn⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp hs (2 * Real.pi / M) (by positivity))
  refine ⟨max N 1, fun n hn' => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e := hn n (by omega)
  rw [Real.dist_eq] at e
  change |(((A n).card : ℝ) * w n) ^ 2 - 2 * Real.pi| < _ at e
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  unfold w at e
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_sub' hn0.ne', mul_comm (n : ℝ) (2 * Real.pi),
    abs_div, abs_of_pos hn0] at e
  change |((A n).card : ℝ) ^ 2 * Real.log n - 2 * Real.pi * n| * (M : ℝ) ≤ 2 * Real.pi * (n : ℝ)
  exact ((div_lt_div_iff₀ hn0 hm).mp e).le

end OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1
