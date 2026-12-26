import OMAReductions.R_oeis_a054763_R1_H2_R1
import Mathlib

open OMA.S_oeis_a054763

private lemma nth_prime_two : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide : Nat.Prime 5)

private lemma mod6_of_prime_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hd with rfl | _
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd with rfl | _
    omega
  omega

theorem OMA.solution : OMA.R_oeis_a054763_R1_H2_R1.H1 := by
  intro k hk3
  unfold a
  set p1 := Nat.nth Nat.Prime (k - 1)
  set p2 := Nat.nth Nat.Prime k
  have hp1_prime : p1.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hp2_prime : p2.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hp1_ge5 : 5 ≤ p1 := by
    rw [← nth_prime_two]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : 2 ≤ k - 1)
  have hp12 : p1 < p2 :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : k - 1 < k)
  have hm1 := mod6_of_prime_ge_five hp1_prime hp1_ge5
  have hm2 := mod6_of_prime_ge_five hp2_prime (by omega)
  omega
