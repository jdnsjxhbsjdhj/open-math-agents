import OMAReductions.R_oeis_a393131_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a393131.R1.H2.R1.H2.R1 at B = 20519; witness n = 20520, 2n+1 = 41041 = 7*11*13*41. -/

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 7919 < B → B ≤ 20519 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 20519 < B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨20520, by omega, ?_, ?_, ?_⟩
  · have h : 2 * 20520 + 1 = 7 * (11 * (13 * 41)) := by norm_num
    rw [h]
    have h7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
    have h11 : Squarefree (11 : ℕ) := (by norm_num : Nat.Prime 11).squarefree
    have h13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
    have h41 : Squarefree (41 : ℕ) := (by norm_num : Nat.Prime 41).squarefree
    have h1341 : Squarefree (13 * 41 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 13 41)).mpr ⟨h13, h41⟩
    have h111341 : Squarefree (11 * (13 * 41) : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 11 (13 * 41))).mpr ⟨h11, h1341⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 7 (11 * (13 * 41)))).mpr ⟨h7, h111341⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 20520 + 1 = 7 * (11 * (13 * 41)) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | hrest
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
      subst hp7; norm_num
    · rcases hp.dvd_mul.mp hrest with h11 | h1341
      · have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11
        subst hp11; norm_num
      · rcases hp.dvd_mul.mp h1341 with h13 | h41
        · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
          subst hp13; norm_num
        · have hp41 : p = 41 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h41
          subst hp41; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 20519
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1
