import OMAReductions.R_oeis_a066881_R1_H2_R1
import Mathlib

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a066881_R1_H2_R1.H1 := by
  constructor
  · intro x
    simp [ArithmeticFunction.sigma_apply]
  · intro m r hm
    cases r with
    | zero =>
      have h1 : sigma 1 (Nat.totient 1) = 1 := by decide
      have h2 : sigma 1 1 = 1 := by decide
      rw [pow_zero, h1, h2]
      omega
    | succ e =>
      have htot : Nat.totient (2 ^ (e + 1)) = 2 ^ e := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp
      rw [htot]
      simp only [ArithmeticFunction.sigma_apply, pow_one]
      have hsub : (2 ^ e).divisors ⊆ (2 ^ (e + 1)).divisors :=
        Nat.divisors_subset_of_dvd (by positivity) ⟨2, by ring⟩
      have hle : ∑ d ∈ (2 ^ e).divisors, d ≤ ∑ d ∈ (2 ^ (e + 1)).divisors, d :=
        Finset.sum_le_sum_of_subset hsub
      have hpos : 1 ≤ ∑ d ∈ (2 ^ (e + 1)).divisors, d := by
        have h1mem : 1 ∈ (2 ^ (e + 1)).divisors := Nat.one_mem_divisors.mpr (by positivity)
        exact le_trans (by decide : 1 ≤ 1)
          (Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1mem)
      have hlt : ∑ d ∈ (2 ^ e).divisors, d < m * ∑ d ∈ (2 ^ (e + 1)).divisors, d := by
        nlinarith
      exact ne_of_lt hlt
