import OMAReductions.R_oeis_a145040_R1

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_oeis_a145040_R1_H2_R1

open OMA.S_oeis_a145040

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → 5 ^ M (n - 1) ≡ 1 [MOD M n] → InSeq n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → 5 ^ M (n - 1) ≡ 1 [MOD M n] → InSeq n

theorem main : H1 → H2 → OMA.R_oeis_a145040_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a145040_R1_H2_R1
