import OMAReductions.R_oeis_a396456_R1

/-!
Split H3 at x = 300.
-/

namespace OMA.R_oeis_a396456_R1_H3_R1

open OMA.S_oeis_a396456

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 300 → PrimeComplete x → PrimeComplete y → x < y →
    (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →
    (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → PrimeComplete x → PrimeComplete y → x < y →
    (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →
    (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a396456_R1.H3 := by
  intro h1 h2 x y
  by_cases hle : x ≤ 300
  · exact h1 x y hle
  · exact h2 x y (by omega)

end OMA.R_oeis_a396456_R1_H3_R1
