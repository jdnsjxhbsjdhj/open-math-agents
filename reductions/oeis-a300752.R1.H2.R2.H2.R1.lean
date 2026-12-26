import OMAReductions.R_oeis_a300752_R1_H2_R2

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a300752_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ 16 ∣ n →
    ¬ (n = 31 ∨ n = 43 ∨ n = 100 ∨ n = 111 ∨ n = 151 ∨ n = 168 ∨ n = 200 ∨ n = 248 ∨ n = 263 ∨ n = 319 ∨ n = 456 ∨ n = 479 ∨ n = 871 ∨ n = 1752 ∨ n = 1864 ∨ n = 3544) →
    ∃ s t u d w : ℕ, 0 < u ∧ s + 3 * t ^ 2 = u ^ 2 ∧
      ((34 * n = 34 * (9 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        3 * d ≤ 5 * s ∧ (3 * s < 5 * d → (34 : ℤ) ∣ (d : ℤ) - 13 * s)) ∨
       (26 * n = 26 * (1 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        1 * d ≤ 5 * s ∧ (1 * s < 5 * d → (26 : ℤ) ∣ (d : ℤ) - 5 * s)))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 16 ∣ n →
    ¬ (n = 31 ∨ n = 43 ∨ n = 100 ∨ n = 111 ∨ n = 151 ∨ n = 168 ∨ n = 200 ∨ n = 248 ∨ n = 263 ∨ n = 319 ∨ n = 456 ∨ n = 479 ∨ n = 871 ∨ n = 1752 ∨ n = 1864 ∨ n = 3544) →
    ∃ s t u d w : ℕ, 0 < u ∧ s + 3 * t ^ 2 = u ^ 2 ∧
      ((34 * n = 34 * (9 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        3 * d ≤ 5 * s ∧ (3 * s < 5 * d → (34 : ℤ) ∣ (d : ℤ) - 13 * s)) ∨
       (26 * n = 26 * (1 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        1 * d ≤ 5 * s ∧ (1 * s < 5 * d → (26 : ℤ) ∣ (d : ℤ) - 5 * s)))

theorem main : H1 → H2 → OMA.R_oeis_a300752_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a300752_R1_H2_R2_H2_R1
