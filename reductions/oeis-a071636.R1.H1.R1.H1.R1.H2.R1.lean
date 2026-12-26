import OMAReductions.R_oeis_a071636_R1_H1_R1_H1_R1
import Mathlib

/-
Every n with 450 < n <= 578 and n % 24 = 2 is a sum of two primes
both congruent to 13 modulo 24. The leftover is every such n > 578.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H1_R1_H2_R1

private theorem exists_458 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 458 :=
  ⟨37, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 482 :=
  ⟨61, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 506 :=
  ⟨109, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 530 :=
  ⟨109, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 554 :=
  ⟨13, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = 578 :=
  ⟨37, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 578) (hm : n % 24 = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = n := by
  have hdis : n = 458 ∨ n = 482 ∨ n = 506 ∨ n = 530 ∨ n = 554 ∨ n = 578 := by omega
  rcases hdis with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_458
  · exact exists_482
  · exact exists_506
  · exact exists_530
  · exact exists_554
  · exact exists_578

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 578 → n % 24 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 578 < n → n % 24 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hgt hm
  by_cases hle : n ≤ 578
  · exact h1 n hgt hle hm
  · exact h2 n (Nat.lt_of_not_ge hle) hm

end OMA.R_oeis_a071636_R1_H1_R1_H1_R1_H2_R1
