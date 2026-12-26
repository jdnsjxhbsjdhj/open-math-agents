import OMAReductions.R_Erdos15_erdos_15_R2

/-! Split the alternating rank sum into a weighted reciprocal gap sum,
an alternating reciprocal sum and a vanishing boundary term. -/

namespace OMA.R_Erdos15_erdos_15_R2_H2_R1

open Filter Topology Finset

/-- Zero density of the primes, evaluated at the primes. -/
def H1 : Prop := Tendsto (fun n : ℕ => (n : ℝ) * (Nat.nth Nat.Prime n : ℝ)⁻¹) atTop (𝓝 0)

/-- Parity cancellation for consecutive prime gaps weighted by
the rank divided by the product of the two primes. -/
def H2 : Prop := ∃ a : ℝ, Tendsto (fun n : ℕ =>
    ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (k + 1) * (
      (Nat.nth Nat.Prime k : ℝ)⁻¹ - (Nat.nth Nat.Prime (k + 1) : ℝ)⁻¹))
    atTop (𝓝 a)

lemma split_sum (r : ℕ → ℝ) (n : ℕ) :
     (∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (k + 1) * r k) =
      ((∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (k + 1) * (r k - r (k + 1))) -
      (∑ k ∈ range n, (-1 : ℝ) ^ k * r k) +
      (-1 : ℝ) ^ n * (n * r n)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, pow_succ, Nat.cast_succ]
    ring

theorem main : H1 → H2 → OMA.R_Erdos15_erdos_15_R2.H2 := by
  let r := (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)⁻¹)
  let S := (fun n : ℕ => ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (k + 1) * r k)
  intro h₁ h₂
  obtain ⟨a, ha⟩ := h₂
  have hp : StrictMono (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) := by
    intro i j hij
    exact Nat.cast_lt.mpr <| Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
  have hr : Antitone r := by
    intro i j hij
    apply inv_anti₀ _ (hp.monotone hij)
    exact_mod_cast (Nat.prime_nth_prime i).pos
  have hz : Tendsto r atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).inv_tendsto_atTop
  obtain ⟨b, hb⟩ := hr.tendsto_alternating_series_of_tendsto_zero hz
  have he : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (n * r n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    unfold H1 at h₁
    simpa only [norm_mul, norm_zero] using h₁.norm
  have hs : Tendsto S atTop (𝓝 ((a - b + 0) / 2)) := by
    simp_rw [show S = _ from funext (split_sum r)]
    exact ((ha.sub hb).add he).div_const 2
  intro j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq (1 / (j : ℝ)) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have h := hN m hm n hn
  rw [Real.dist_eq, lt_div_iff₀ hj', mul_comm] at h
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  simpa only [S, r, div_eq_mul_inv] using h.le

end OMA.R_Erdos15_erdos_15_R2_H2_R1
