import OMAReductions.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a393131.R1.H2.R1.H2.R1.H2.R1.H2.R1 at B = 37679; witness n = 37680, 2n+1 = 75361 = 11*13*17*31. -/

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 23327 < B → B ≤ 37679 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 37679 < B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨37680, by omega, ?_, ?_, ?_⟩
  · have h : 2 * 37680 + 1 = 11 * (13 * (17 * 31)) := by norm_num
    rw [h]
    have h11 : Squarefree (11 : ℕ) := (by norm_num : Nat.Prime 11).squarefree
    have h13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
    have h17 : Squarefree (17 : ℕ) := (by norm_num : Nat.Prime 17).squarefree
    have h31 : Squarefree (31 : ℕ) := (by norm_num : Nat.Prime 31).squarefree
    have h1731 : Squarefree (17 * 31 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 17 31)).mpr ⟨h17, h31⟩
    have h131731 : Squarefree (13 * (17 * 31) : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 13 (17 * 31))).mpr ⟨h13, h1731⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 11 (13 * (17 * 31)))).mpr ⟨h11, h131731⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 37680 + 1 = 11 * (13 * (17 * 31)) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h11 | hrest
    · have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11
      subst hp11; norm_num
    · rcases hp.dvd_mul.mp hrest with h13 | h1731
      · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
        subst hp13; norm_num
      · rcases hp.dvd_mul.mp h1731 with h17 | h31
        · have hp17 : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17
          subst hp17; norm_num
        · have hp31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31
          subst hp31; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 37679
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
