import OMAReductions.R_Erdos1184_erdos_1184_R1

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R2

open scoped ArithmeticFunction.Moebius

/-- Finite inclusion-exclusion over the large prime factors of a single integer.
The sum is the alternating subset sum on those primes. -/
def H1 : Prop :=
  ∀ k x a : ℕ, 1 ≤ k → 1 ≤ a → a ≤ x →
    (∑ d ∈ ((Finset.Icc 1 x).filter fun d => ∀ p ∈ d.primeFactors, k < p), if d ∣ a then (μ d : ℝ) else 0) =
      1 - (if k < a.maxPrimeFac then (1 : ℝ) else 0)

/-- Cancellation of the signed errors in counting multiples in a translated interval. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 < α → ∀ ε : ℝ, 0 < ε →
    ∃ b K : ℕ, 1 ≤ b ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log n / Real.log k - α| < 1 / (b : ℝ) →
      |∑ d ∈ ((Finset.Icc 1 (n+k)).filter fun d => ∀ p ∈ d.primeFactors, k < p), (μ d : ℝ) * ((∑ i ∈ Finset.Icc 1 k, if d ∣ n + i then (1 : ℝ) else 0) / k - 1 / (d : ℝ))| ≤ ε

/-- The reciprocal sum has no translated interval. Only its upper cutoff varies. -/
def H3 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α →
    ∀ ε : ℝ, 0 < ε → ∃ b K : ℕ, 1 ≤ b ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log n / Real.log k - α| < 1 / (b : ℝ) →
      |(∑ d ∈ ((Finset.Icc 1 (n+k)).filter fun d => ∀ p ∈ d.primeFactors, k < p), (μ d : ℝ) * (1 / (d : ℝ))) - ρ α| ≤ ε

theorem main : H1 → H2 → H3 → OMA.R_Erdos1184_erdos_1184_R1.H2 := by
  intro sieve err model ρ hρ α hα m hm
  let ε : ℝ := 1 / (m : ℝ) / 2
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨b, B, hb, hB⟩ := err α hα ε he
  obtain ⟨c, C, hc, hC⟩ := model ρ hρ α hα ε he
  refine ⟨b+c, B+C+1, by omega, ?_⟩
  intro k hk n hn
  have shrink (t : ℕ) (ht : 1 ≤ t) (hle : t ≤ b+c) :
      |Real.log n / Real.log k - α| < 1 / (t : ℝ) :=
    hn.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle))
  have E := hB k (by omega) n (shrink b hb (by omega))
  have M := hC k (by omega) n (shrink c hc (by omega))
  have count : (∑ d ∈ ((Finset.Icc 1 (n+k)).filter fun d => ∀ p ∈ d.primeFactors, k < p), (μ d : ℝ) * (∑ i ∈ Finset.Icc 1 k, if d ∣ n + i then (1 : ℝ) else 0)) =
      (k : ℝ) - Erdos1184.f n k := by
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    trans ∑ i ∈ Finset.Icc 1 k, (1 - (if k < (n+i).maxPrimeFac then (1 : ℝ) else 0))
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      exact sieve k (n+k) (n+i) (by omega) (by omega) (by omega)
    · rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp [Erdos1184.f]
  simp_rw [mul_sub, ← mul_div_assoc] at E
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, count, sub_div,
    div_self (show (k : ℝ) ≠ 0 by exact_mod_cast (show k ≠ 0 by omega))] at E
  simp_rw [← mul_div_assoc] at M
  obtain ⟨el, eu⟩ := abs_le.mp E
  obtain ⟨ml, mu⟩ := abs_le.mp M
  unfold ε at *
  apply abs_le.mpr
  constructor <;> linarith

end OMA.R_Erdos1184_erdos_1184_R1_H2_R2
