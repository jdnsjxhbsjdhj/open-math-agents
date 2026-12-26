import OMAReductions.R_oeis_a263319_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a263319_R1_H2_R1

open OMA.S_oeis_a263319

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 0 < m → 0 < n →
    Nat.totient m * Nat.primeCounting (m * (m - 1)) =
      Nat.totient n * Nat.primeCounting (n * (n - 1)) → m = n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 0 < m → 0 < n →
    Nat.totient m * Nat.primeCounting (m * (m - 1)) =
      Nat.totient n * Nat.primeCounting (n * (n - 1)) → m = n

theorem main : H1 → H2 → OMA.R_oeis_a263319_R1.H2 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_oeis_a263319_R1_H2_R1
