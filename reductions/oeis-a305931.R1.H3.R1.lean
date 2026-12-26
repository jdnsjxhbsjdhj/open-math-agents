import OMAReductions.R_oeis_a305931_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a305931_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a305931_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a305931_R1_H3_R1
