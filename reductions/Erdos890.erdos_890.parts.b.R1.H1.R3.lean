import OMAReductions.R_Erdos890_erdos_890_parts_b_R1

open Filter Finset Real

namespace OMA.R_Erdos890_erdos_890_parts_b_R1_H1_R3

/-- Independent divisibility model with weight z for each prime occurrence.
Even the harmonic sum over all integers up to the cutoff costs only O_B(log log N),
so for z = (log N)^(1-d) the logarithm of this product is o(log N). -/
def H1 : Prop := ∀ k B : ℕ, ∀ d : ℝ, 0 < d → d < 1 →
  ∀ᶠ N : ℕ in atTop,
    (∏ p ∈ (Nat.primesLE ⌊(log (2 * (N : ℝ))) ^ B⌋₊),
      (1 + exp ((1 - d) * log (log N)) / (p : ℝ)) ^ k) ≤ exp (d * log N)

/-- Mean exponential moment comparison on a doubling interval, allowing
a factor N^d over the independent model. Expanding the moment leads to
counts of simultaneous congruences for squarefree divisors of the shifts. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ B : ℕ, 1 ≤ B →
  ∀ d : ℝ, 0 < d → d < 1 → ∀ᶠ N : ℕ in atTop,
    (∑ m ∈ Icc N (2 * N), exp (((1 - d) * log (log N)) *
      (∑ i ∈ range k, (((m + i).primeFactors.filter
        (fun p : ℕ => (p : ℝ) ≤ (log N) ^ B)).card : ℝ)))) ≤
      exp ((1 + d) * log N) *
        (∏ p ∈ (Nat.primesLE ⌊(log (2 * (N : ℝ))) ^ B⌋₊),
          (1 + exp ((1 - d) * log (log N)) / (p : ℝ)) ^ k)

theorem main : H1 → H2 → OMA.R_Erdos890_erdos_890_parts_b_R1.H1 := by
  intro model moment k hk B hB ε hε
  let d := ε / (3 + ε)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := by
    unfold d
    rw [div_lt_iff₀ (by positivity : 0 < 3 + ε)]
    linarith
  have he : (1 - d) * (1 + ε) = 1 + d + d := by
    have h : d * (3 + ε) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [model k B d hd hd', moment k hk B hB d hd hd',
    eventually_ge_atTop (2 : ℕ)] with n hp hm hn
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  let count := fun m : ℕ => ∑ i ∈ range k, (((m + i).primeFactors.filter
    (fun p : ℕ => (p : ℝ) ≤ (log n) ^ B)).card : ℝ)
  have h : exp (((1 - d) * log (log n)) * count n) ≤
      exp ((1 + d) * log n) * exp (d * log n) := by
    refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le))
    exact single_le_sum (f := fun m => exp (((1 - d) * log (log n)) * count m))
      (fun _ _ => (exp_pos _).le) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [← exp_add, exp_le_exp] at h
  change count n * (log (log n) / log n) ≤ 1 + ε
  rw [← mul_div_assoc, div_le_iff₀ hl]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
  rw [← mul_assoc (1 - d) (1 + ε), he]
  linarith

end OMA.R_Erdos890_erdos_890_parts_b_R1_H1_R3
