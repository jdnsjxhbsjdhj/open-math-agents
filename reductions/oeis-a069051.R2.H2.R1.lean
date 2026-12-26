import OMAReductions.R_oeis_a069051_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a069051_R2_H2_R1

def H1 : Prop :=
  ∀ p n : ℕ, p ≤ 300 → 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

def H2 : Prop :=
  ∀ p n : ℕ, 300 < p → 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a069051_R2.H2 := by
  intro h1 h2 p n
  by_cases hle : p ≤ 300
  · exact h1 p n hle
  · exact h2 p n (by omega)

end OMA.R_oeis_a069051_R2_H2_R1
