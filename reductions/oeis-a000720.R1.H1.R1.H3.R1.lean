import OMAReductions.R_oeis_a000720_R1_H1_R1

/-!
Split H3 at x = 300.
-/

namespace OMA.R_oeis_a000720_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 300 → 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → ¬ Nat.Prime (x + 1) → Nat.Prime y → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → ¬ Nat.Prime (x + 1) → Nat.Prime y → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_oeis_a000720_R1_H1_R1.H3 := by
  intro h1 h2 x y
  by_cases hle : x ≤ 300
  · exact h1 x y hle
  · exact h2 x y (by omega)

end OMA.R_oeis_a000720_R1_H1_R1_H3_R1
