import OMAReductions.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a179479.R1.H2.R1.H2.R1 at N = 1048; witness q = 1049, consecutive primes 1039, 1049, 1051. -/

namespace OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a179479

private lemma count_prime_gap {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hgap : ∀ m, p + 1 ≤ m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have hstep : ∀ k, p + 1 ≤ k → k ≤ q → Nat.count Nat.Prime k = Nat.count Nat.Prime (p + 1) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · rw [heq]
      · rw [Nat.count_succ, if_neg (hgap m (by omega) (by omega)), Nat.add_zero]
        exact ih (by omega) (by omega)
  rw [hstep q (by omega) le_rfl, Nat.count_succ, if_pos hp]

def H1 : Prop := ∀ N : ℕ, 1030 < N → N ≤ 1048 → ∃ q : ℕ, N < q ∧ ok 0 q

def H2 : Prop := ∀ N : ℕ, 1048 < N → ∃ q : ℕ, N < q ∧ ok 0 q

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨1049, by omega, by norm_num, by omega, ?_⟩
  have h1039a : (1039 : ℕ).Prime := by norm_num
  have h1049 : (1049 : ℕ).Prime := by norm_num
  have h1051 : (1051 : ℕ).Prime := by norm_num
  have hc1 : Nat.count Nat.Prime 1049 = Nat.count Nat.Prime 1039 + 1 :=
    count_prime_gap h1039a (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hc2 : Nat.count Nat.Prime 1051 = Nat.count Nat.Prime 1049 + 1 :=
    count_prime_gap h1049 (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hprev : prevP 1049 = 1039 := by
    unfold prevP
    rw [hc1, Nat.add_sub_cancel, Nat.nth_count h1039a]
  have hnext : nextP 1049 = 1051 := by
    unfold nextP
    rw [← hc2, Nat.nth_count h1051]
  rw [hprev, hnext]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 1048
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1
