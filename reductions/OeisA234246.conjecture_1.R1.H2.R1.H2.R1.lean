import OMAReductions.R_OeisA234246_conjecture_1_R1_H2_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_OeisA234246_conjecture_1_R1_H2_R1_H2_R1

open OeisA234246

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ n ∣ 6 →
    (∀ j c : ℕ, 0 < j → 0 < c →
      n ≠ j + (c^2*j.totient+2*c) ∧
        (2*c < c^2*j.totient → n ≠ j + (c^2*j.totient-2*c))) →
    (∀ m g c : ℕ, 0 < m → Odd c → m.totient = 4*g →
      n ≠ m + (c^2*g+c) ∧ (c < c^2*g → n ≠ m + (c^2*g-c))) →
    0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ n ∣ 6 →
    (∀ j c : ℕ, 0 < j → 0 < c →
      n ≠ j + (c^2*j.totient+2*c) ∧
        (2*c < c^2*j.totient → n ≠ j + (c^2*j.totient-2*c))) →
    (∀ m g c : ℕ, 0 < m → Odd c → m.totient = 4*g →
      n ≠ m + (c^2*g+c) ∧ (c < c^2*g → n ≠ m + (c^2*g-c))) →
    0 < a n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234246_conjecture_1_R1_H2_R1_H2_R1
