import OMAReductions.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 37679 < B → B < 81200 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 81200 ≤ B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨81200, hhi, ?_, ?_, ?_⟩
  · have h : 2 * 81200 + 1 = 17 * (41 * 233) := by norm_num
    rw [h]
    have h17 : Squarefree (17 : ℕ) := (by norm_num : Nat.Prime 17).squarefree
    have h41 : Squarefree (41 : ℕ) := (by norm_num : Nat.Prime 41).squarefree
    have h233 : Squarefree (233 : ℕ) := (by norm_num : Nat.Prime 233).squarefree
    have h41233 : Squarefree (41 * 233 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 41 233)).mpr ⟨h41, h233⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 17 (41 * 233))).mpr ⟨h17, h41233⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 81200 + 1 = 17 * (41 * 233) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h17 | hrest
    · have hp17 : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17
      subst hp17; norm_num
    · rcases hp.dvd_mul.mp hrest with h41 | h233
      · have hp41 : p = 41 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h41
        subst hp41; norm_num
      · have hp233 : p = 233 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h233
        subst hp233; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 81200
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
