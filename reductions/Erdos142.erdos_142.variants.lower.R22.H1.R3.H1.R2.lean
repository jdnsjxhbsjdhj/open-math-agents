import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3

/-!
A sufficient finite-scale estimate is that density δ falls to δ/4 within
O_k(1/√δ) more scales. Each such block costs at most C√δ, and the
square roots halve at successive block boundaries.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R2

open Erdos142 Finset


/-- Quantitative escape from a density level, measured in base-four scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ 
    let d := fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
    ∀ j : ℕ, 0 < d j →
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) * Real.sqrt (d j) ≤ C ∧
      4 * d (j + t) ≤ d j

/-- Partition into four equal intervals and translate each part back. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → r k (4 * N) ≤ 4 * r k N

lemma block_bound (d : ℕ → ℝ) (hd : ∀ i : ℕ, 0 ≤ d i) (ha : Antitone d)
    (C : ℝ) (hc : 0 ≤ C)
    (drop : ∀ j : ℕ, 0 < d j → ∃ t : ℕ, 0 < t ∧
      (t : ℝ) * Real.sqrt (d j) ≤ C ∧ 4 * d (j + t) ≤ d j)
    (n j : ℕ) :
    ∑ i ∈ range n, d (j + i) ≤ 2 * C * Real.sqrt (d j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    have flat (m : ℕ) : ∑ i ∈ range m, d (j + i) ≤ (m : ℝ) * d j := by
      simpa using (sum_le_sum (s := range m) (f := fun i ↦ d (j + i))
        (g := fun _ ↦ d j) (fun i _ ↦ ha (Nat.le_add_right j i)))
    rcases (hd j).eq_or_lt with hz | hp
    · exact (flat n).trans (by rw [← hz, mul_zero]; positivity)
    obtain ⟨t, ht, hcost, hdrop⟩ := drop j hp
    have first : (t : ℝ) * d j ≤ C * Real.sqrt (d j) := by
      simpa only [mul_assoc, ← pow_two, Real.sq_sqrt hp.le] using
        mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg (d j))
    by_cases hn : n ≤ t
    · apply (flat n).trans
      calc
        _ ≤ (t : ℝ) * d j := by gcongr
        _ ≤ C * Real.sqrt (d j) := first
        _ ≤ _ := by nlinarith [mul_nonneg hc (Real.sqrt_nonneg (d j))]
    have half : 2 * Real.sqrt (d (j + t)) ≤ Real.sqrt (d j) := by
      nlinarith [Real.sq_sqrt (hd (j + t)), Real.sq_sqrt hp.le, Real.sqrt_nonneg (d j)]
    have tail := ih (n - t) (by omega) (j + t)
    rw [show n = t + (n - t) by omega, sum_range_add]
    simp only [← Nat.add_assoc]
    exact (add_le_add ((flat t).trans first) tail).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left half hc])

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3.H1 := by
  intro hdrop hfour k hk
  let d := fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  obtain ⟨C, hc, drop⟩ := hdrop k hk
  have hd (i : ℕ) : 0 ≤ d i := by unfold d; positivity
  have ha : Antitone (d) := by
    apply antitone_nat_of_succ_le
    intro i
    have h : (r k (4 * 4 ^ i) : ℝ) ≤ 4 * (r k (4 ^ i) : ℝ) := by
      exact_mod_cast hfour k (4 ^ i) hk
    simp only [d, pow_succ']
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4 : ℝ) ^ i)]
  change Summable (d)
  apply summable_of_sum_range_le (c := 2 * C * Real.sqrt (d 0)) hd
  intro n
  simpa using block_bound (d) hd ha C hc drop n 0

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R2
