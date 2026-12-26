import OMAReductions.R_oeis_a293979_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a293979_R1_H1_R1

open OMA.S_oeis_a293979

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4 = 1 → ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a293979.primeLatz^[k] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 1 → ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a293979.primeLatz^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a293979_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a293979_R1_H1_R1
