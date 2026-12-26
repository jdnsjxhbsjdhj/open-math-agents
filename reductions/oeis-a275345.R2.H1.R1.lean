import OMAReductions.R_oeis_a275345_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a275345_R2_H1_R1

open OMA.S_oeis_a275345

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 0 < m → 0 < n → b m = b n →
    ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 0 < m → 0 < n → b m = b n →
    ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

theorem main : H1 → H2 → OMA.R_oeis_a275345_R2.H1 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_oeis_a275345_R2_H1_R1
