import OMAReductions.R_oeis_a360930_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a360930_R1_H2_R1_H2_R1

open OMA.S_oeis_a360930

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 2 = 1 → 772299 < n → n ≠ 772301 → Expressible n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 2 = 1 → 772299 < n → n ≠ 772301 → Expressible n

theorem main : H1 → H2 → OMA.R_oeis_a360930_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a360930_R1_H2_R1_H2_R1
