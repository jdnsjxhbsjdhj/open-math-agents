import OMAReductions.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a393131.R1.H2.R1.H2.R1.H2.R1 at B = 23327; witness n = 23328, 2n+1 = 46657 = 13*37*97. -/

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 20519 < B → B ≤ 23327 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 23327 < B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨23328, by omega, ?_, ?_, ?_⟩
  · have h : 2 * 23328 + 1 = 13 * (37 * 97) := by norm_num
    rw [h]
    have h13 : Squarefree (13 : ℕ) := (by norm_num : Nat.Prime 13).squarefree
    have h37 : Squarefree (37 : ℕ) := (by norm_num : Nat.Prime 37).squarefree
    have h97 : Squarefree (97 : ℕ) := (by norm_num : Nat.Prime 97).squarefree
    have h3797 : Squarefree (37 * 97 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 37 97)).mpr ⟨h37, h97⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 13 (37 * 97))).mpr ⟨h13, h3797⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 23328 + 1 = 13 * (37 * 97) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h13 | hrest
    · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
      subst hp13; norm_num
    · rcases hp.dvd_mul.mp hrest with h37 | h97
      · have hp37 : p = 37 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h37
        subst hp37; norm_num
      · have hp97 : p = 97 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h97
        subst hp97; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 23327
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1_H2_R1_H2_R1
