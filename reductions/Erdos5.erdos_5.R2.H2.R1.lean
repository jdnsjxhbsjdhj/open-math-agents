import OMAReductions.R_Erdos5_erdos_5_R2

/-!
# From bounded gaps and halving to all normalized prime gaps

A fixed bound on holes in the limit set becomes arbitrarily small after repeated
halving. Apply the bound near 2^k C, then return to the original scale.
-/

namespace OMA.R_Erdos5_erdos_5_R2_H2_R1

open Erdos5 Filter
open scoped Topology

/-- Merikoski's bounded gaps conclusion, in witness form. -/
def H1 : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 ≤ T →
    ∃ x ∈ limitPointSet, T ≤ x ∧ x ≤ T + B

/-- The remaining arithmetic question is stability under a single contraction. -/
def H2 : Prop :=
  ∀ x : ℝ, x ∈ limitPointSet → x / 2 ∈ limitPointSet

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R2.H2 := by
  rintro ⟨B, _, cover⟩ half C hC M N
  let ε : ℝ := 1 / ((M : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / (ε / 2)) (show (1 : ℝ) < 2 by norm_num)
  have hb : B < 2 ^ k * (ε / 2) := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hk
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨x, hx, lo, hi⟩ := cover (C * 2 ^ k) (by positivity)
  have shrink (j : ℕ) : x / 2 ^ j ∈ limitPointSet := by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ, div_mul_eq_div_div] <;> exact half _ ih
  have low : C ≤ x / 2 ^ k := (le_div_iff₀ hp).mpr lo
  have high : x / 2 ^ k < C + ε / 2 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  obtain ⟨f, hf, ht⟩ := (mem_limitPointSet_iff _).mp (shrink k)
  have close := Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)
  obtain ⟨i, hiN, hiC⟩ := ((hf.tendsto_atTop.eventually (eventually_ge_atTop N)).and close).exists
  refine ⟨f i, hiN, ?_⟩
  change |normalizedGap (f i) - C| < ε
  rw [Real.dist_eq, abs_lt] at hiC
  rw [abs_lt]
  constructor <;> linarith

end OMA.R_Erdos5_erdos_5_R2_H2_R1
