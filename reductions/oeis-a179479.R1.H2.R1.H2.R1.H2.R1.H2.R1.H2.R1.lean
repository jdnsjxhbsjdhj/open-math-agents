import OMAReductions.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

def H1 : Prop := ∀ N : ℕ, 1048 < N → N < 1061 → ∃ q : ℕ, N < q ∧ ok 0 q

def H2 : Prop := ∀ N : ℕ, 1061 ≤ N → ∃ q : ℕ, N < q ∧ ok 0 q

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨1061, hhi, by norm_num, by omega, ?_⟩
  have h1051 : (1051 : ℕ).Prime := by norm_num
  have h1061 : (1061 : ℕ).Prime := by norm_num
  have h1063 : (1063 : ℕ).Prime := by norm_num
  have hc1 : Nat.count Nat.Prime 1061 = Nat.count Nat.Prime 1051 + 1 :=
    count_prime_gap h1051 (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hc2 : Nat.count Nat.Prime 1063 = Nat.count Nat.Prime 1061 + 1 :=
    count_prime_gap h1061 (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hprev : prevP 1061 = 1051 := by
    unfold prevP
    rw [hc1, Nat.add_sub_cancel, Nat.nth_count h1051]
  have hnext : nextP 1061 = 1063 := by
    unfold nextP
    rw [← hc2, Nat.nth_count h1063]
  rw [hprev, hnext]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hlt : N < 1061
  · exact h1 N hlo hlt
  · exact h2 N (by omega)

end OMA.R_oeis_a179479_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
