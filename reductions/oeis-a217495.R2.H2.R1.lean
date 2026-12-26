import OMAReductions.R_oeis_a217495_R2

/-!
Split tail 20 < n at n = 100.
-/

namespace OMA.R_oeis_a217495_R2_H2_R1

open OMA.S_oeis_a217495

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 100 → n % 3 = 2 → Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n % 3 = 2 → Odd n → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217495_R2.H2 := by
  intro h1 h2 n hn hm ho hf
  by_cases hle : n ≤ 100
  · exact h1 n hn hle hm ho hf
  · exact h2 n (by omega) hm ho hf

end OMA.R_oeis_a217495_R2_H2_R1
