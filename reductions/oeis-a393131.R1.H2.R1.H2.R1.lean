import OMAReductions.R_oeis_a393131_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a393131.R1.H2.R1 at B = 7919; witness n = 7920, 2n+1 = 15841 = 7*31*73. -/

namespace OMA.R_oeis_a393131_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 863 < B → B ≤ 7919 → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

def H2 : Prop := ∀ B : ℕ, 7919 < B → ∃ n : ℕ, B < n ∧ Squarefree (2 * n + 1) ∧ ¬ (2 * n + 1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨7920, by omega, ?_, ?_, ?_⟩
  · have h : 2 * 7920 + 1 = 7 * (31 * 73) := by norm_num
    rw [h]
    have h7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
    have h31 : Squarefree (31 : ℕ) := (by norm_num : Nat.Prime 31).squarefree
    have h73 : Squarefree (73 : ℕ) := (by norm_num : Nat.Prime 73).squarefree
    have h3173 : Squarefree (31 * 73 : ℕ) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 31 73)).mpr ⟨h31, h73⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 7 (31 * 73))).mpr ⟨h7, h3173⟩
  · norm_num
  · intro p hp hdvd
    have h : 2 * 7920 + 1 = 7 * (31 * 73) := by norm_num
    rw [h] at hdvd
    rcases hp.dvd_mul.mp hdvd with h7 | h3173
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
      subst hp7; norm_num
    · rcases hp.dvd_mul.mp h3173 with h31 | h73
      · have hp31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31
        subst hp31; norm_num
      · have hp73 : p = 73 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h73
        subst hp73; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393131_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 7919
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a393131_R1_H2_R1_H2_R1
