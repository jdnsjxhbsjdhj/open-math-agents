import OMAReductions.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 81200 ≤ B → B < 86040 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 86040 ≤ B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨86040, hhi, ?_, ?_, ?_⟩
  · have h : 2 * 86040 + 1 = 7 * (13 * (31 * 61)) := by norm_num
    rw [h]
    have hp7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
    have hp13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
    have hp31 : Squarefree (31 : ℕ) := (by norm_num : Nat.Prime 31).squarefree
    have hp61 : Squarefree (61 : ℕ) := (by norm_num : Nat.Prime 61).squarefree
    have h2 : Squarefree (31 * 61 : ℕ) := (Nat.squarefree_mul (by norm_num : Nat.Coprime 31 61)).mpr ⟨hp31, hp61⟩
    have h3 : Squarefree (13 * (31 * 61) : ℕ) := (Nat.squarefree_mul (by norm_num : Nat.Coprime 13 (31 * 61))).mpr ⟨hp13, h2⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 7 (13 * (31 * 61)))).mpr ⟨hp7, h3⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 86040 + 1 = 7 * (13 * (31 * 61)) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | hrest
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
      subst hp7; norm_num
    · rcases hp.dvd_mul.mp hrest with h13 | hrest2
      · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
        subst hp13; norm_num
      · rcases hp.dvd_mul.mp hrest2 with h31 | h61
        · have hp31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31
          subst hp31; norm_num
        · have hp61 : p = 61 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h61
          subst hp61; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 86040
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
