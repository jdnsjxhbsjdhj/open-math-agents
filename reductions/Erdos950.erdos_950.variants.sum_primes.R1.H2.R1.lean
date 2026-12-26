import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H2_R1

open Filter Finset
open scoped Topology Nat.Prime

/-- Lower bound for the reciprocal-gap weighted pair count. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ x : ℕ in atTop,
    (1 - d) * (π x : ℝ) ≤ ∑ p ∈ x.primesBelow, Erdos950.f p

/-- Upper bound for ordered triples of distinct primes with largest member p. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ x : ℕ in atTop,
    (∑ p ∈ x.primesBelow, (∑ q ∈ p.primesBelow, ∑ r ∈ p.primesBelow.erase q, ((1 : ℝ) / ((p : ℝ) - q)) * ((1 : ℝ) / ((p : ℝ) - r)))) ≤ (1 + d) * (π x : ℝ)

/-- Bounded gaps have zero relative density. For fixed d only gaps below 1/d
contribute, so this follows from upper-bound sieve estimates for fixed shifts. -/
def H3 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ x : ℕ in atTop,
    (∑ p ∈ x.primesBelow, (∑ q ∈ p.primesBelow, if d < ((1 : ℝ) / ((p : ℝ) - q)) then (1 : ℝ) else 0)) ≤ d * (π x : ℝ)

lemma local_bound (p : ℕ) (d : ℝ) (hd : 0 < d) :
    (Erdos950.f p - 1)^2 ≤ (∑ q ∈ p.primesBelow, ∑ r ∈ p.primesBelow.erase q, ((1 : ℝ) / ((p : ℝ) - q)) * ((1 : ℝ) / ((p : ℝ) - r))) + (∑ q ∈ p.primesBelow, if d < ((1 : ℝ) / ((p : ℝ) - q)) then (1 : ℝ) else 0) + 1 -
      (2 - d) * Erdos950.f p := by
  have aux : Erdos950.f p ^ 2 ≤ (∑ q ∈ p.primesBelow, ∑ r ∈ p.primesBelow.erase q, ((1 : ℝ) / ((p : ℝ) - q)) * ((1 : ℝ) / ((p : ℝ) - r))) + ((∑ q ∈ p.primesBelow, if d < ((1 : ℝ) / ((p : ℝ) - q)) then (1 : ℝ) else 0) + d * Erdos950.f p) := by
    have hf : Erdos950.f p = ∑ q ∈ p.primesBelow, ((1 : ℝ) / ((p : ℝ) - q)) := by
      simp only [Erdos950.f, Nat.primesBelow, Nat.prime_iff]
    rw [sq, hf, sum_mul, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    rw [mul_sum, ← add_sum_erase _ (fun r : ℕ => ((1 : ℝ) / ((p : ℝ) - q)) * ((1 : ℝ) / ((p : ℝ) - r))) hq]
    have hg : (q : ℝ) + 1 ≤ p := by exact_mod_cast Nat.lt_of_mem_primesBelow hq
    have hw : ((1 : ℝ) / ((p : ℝ) - q)) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p : ℝ) - q)).2 (by linarith)
    have hn : 0 ≤ ((1 : ℝ) / ((p : ℝ) - q)) := div_nonneg zero_le_one (by linarith)
    split
    · linarith [mul_le_mul_of_nonneg_right hw hn, mul_nonneg hd.le hn]
    · rename_i h
      linarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) hn]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H2 := by
  intro h₁ h₂ h₃
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := min 1 (ε / 6)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdε : d ≤ ε / 6 := min_le_right _ _
  filter_upwards [h₁ d hd, h₂ d hd, h₃ d hd, eventually_ge_atTop 2] with x a b c hx
  have hp : 0 < (π x : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Nat.primeCounting_eq_zero_iff.mp (by omega))
  have hc : (x.primesBelow.card : ℝ) ≤ (π x : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ x)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  simp only [← Nat.prime_iff, ← Nat.primesBelow_eq_filter_range]
  refine lt_of_le_of_lt (sum_le_sum (s := x.primesBelow) (fun p _ => local_bound p d hd)) ?_
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    mul_one, ← mul_sum]
  have ha := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 2 - d)
  linarith [mul_nonneg (sq_nonneg d) hp.le, mul_lt_mul_of_pos_right
    (show 5 * d < ε by linarith) hp]

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H2_R1
