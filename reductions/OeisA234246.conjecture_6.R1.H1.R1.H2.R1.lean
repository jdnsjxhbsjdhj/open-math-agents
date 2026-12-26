import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1

/-!
Split tail 7 < n at n = 307.
-/

namespace OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 307 → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1
