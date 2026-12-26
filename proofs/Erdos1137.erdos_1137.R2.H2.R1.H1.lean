import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1

open Nat

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2_H2_R1.H1 := by
  intro B
  let F := factorial (B + 1)
  have hF : 0 < F := factorial_pos _
  -- Count primes strictly below the start of the composite block.
  have upper : F + 2 ≤ nth Nat.Prime (count Nat.Prime (F + 2)) := le_nth_count infinite_setOfPred_prime (F + 2)
  cases hc : count Nat.Prime (F + 2) with
  | zero =>
    rw [hc, nth_prime_zero_eq_two] at upper
    omega
  | succ j =>
    rw [hc] at upper
    have lower : nth Nat.Prime j < F + 2 := by
      rw [← not_le, ← count_le_iff_le_nth infinite_setOfPred_prime, hc]
      omega
    refine ⟨j, ?_⟩
    unfold primeGap
    by_contra h
    -- A short gap would put the next prime at F + d with d dividing F.
    let d := nth Nat.Prime (j + 1) - F
    have hd : 2 ≤ d := by unfold d; omega
    have hdB : d ≤ B + 1 := by unfold d; omega
    have hdiv : d ∣ F := dvd_factorial (by omega) hdB
    have he : F + d = nth Nat.Prime (j + 1) := by unfold d; omega
    have hp := prime_nth_prime (j + 1)
    rw [← he] at hp
    exact not_prime_of_dvd_of_lt (dvd_add hdiv (dvd_refl d)) hd (by omega) hp
