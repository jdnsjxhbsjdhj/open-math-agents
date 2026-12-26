import OMAReductions.R_oeis_a160266_R1

/-!
Split tail 1 ≤ n at n = 300.
-/

namespace OMA.R_oeis_a160266_R1_H2_R1

open OMA.S_oeis_a160266

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 300 → n % 4 = 3 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 3 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1

theorem main : H1 → H2 → OMA.R_oeis_a160266_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a160266_R1_H2_R1
