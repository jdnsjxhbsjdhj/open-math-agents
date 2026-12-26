import OMAReductions.R_oeis_a283239_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a283239_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → OMA.S_oeis_a283239.a n = 1 →
    n ∈ ({0, 8, 43, 84, 133, 253, 399, 488, 523, 803, 7369} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OMA.S_oeis_a283239.a n = 1 →
    n ∈ ({0, 8, 43, 84, 133, 253, 399, 488, 523, 803, 7369} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a283239_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283239_R1_H2_R1
