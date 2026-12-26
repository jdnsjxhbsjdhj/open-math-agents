import OMAReductions.R_oeis_a109732_R1_H1_R1

/-!
Split H3 interval 18 ≤ n at n = 318.
-/

namespace OMA.R_oeis_a109732_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 18 ≤ n → n ≤ 318 → n % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 318 < n → n % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a109732_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 318
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a109732_R1_H1_R1_H3_R1
