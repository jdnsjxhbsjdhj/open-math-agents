import OMAReductions.R_oeis_a342916_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a342916_R1_H1_R1_H2_R1

open OMA.S_oeis_a342916

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → Odd n → 11 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ n + 1 ∣ psi n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → Odd n → 11 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ n + 1 ∣ psi n

theorem main : H1 → H2 → OMA.R_oeis_a342916_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a342916_R1_H1_R1_H2_R1
