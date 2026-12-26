import OMAReductions.R_oeis_a303233_R1_H2_R1
import Mathlib

private lemma no_mod3_prime_factor {m : ℕ} (hv : 4 * m + 1 = 1 ∨ (4 * m + 1).Prime) :
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  intro q hq hq3
  exfalso
  rcases hv with h1 | hp
  · rw [h1] at hq
    simp at hq
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 4 * m + 1 := Nat.dvd_of_mem_primeFactors hq
    have heq : q = 4 * m + 1 := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
    omega

theorem OMA.solution : OMA.R_oeis_a303233_R1_H2_R1.H1 := by
  intro n hn1 hn40
  interval_cases n
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inl rfl)⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 2, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 3, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 4, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨1, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 0, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
  · exact ⟨0, 1, by norm_num, no_mod3_prime_factor (Or.inr (by norm_num))⟩
