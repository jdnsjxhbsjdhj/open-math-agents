import OMAReductions.R_oeis_a001013_R3

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a001013_R3_H1_R1

open OMA.S_oeis_a001013

def H1 : Prop :=
  ∀ k g : ℕ, k ≤ 300 → 2 ≤ g → g ≤ k - 2 →
    (∀ p : ℕ, k - g < p → p ≤ k → ¬p.Prime) →
    (∃ A : ℕ, ∀ p : ℕ, p.Prime → (p ∣ k.descFactorial g ↔ p ≤ A)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      padicValNat q (k.descFactorial g) ≤ padicValNat p (k.descFactorial g)) →
    k.descFactorial g ∈
      ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
        50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
        2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
        85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580] : List ℕ)

def H2 : Prop :=
  ∀ k g : ℕ, 300 < k → 2 ≤ g → g ≤ k - 2 →
    (∀ p : ℕ, k - g < p → p ≤ k → ¬p.Prime) →
    (∃ A : ℕ, ∀ p : ℕ, p.Prime → (p ∣ k.descFactorial g ↔ p ≤ A)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      padicValNat q (k.descFactorial g) ≤ padicValNat p (k.descFactorial g)) →
    k.descFactorial g ∈
      ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
        50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
        2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
        85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580] : List ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a001013_R3.H1 := by
  intro h1 h2 k g
  by_cases hle : k ≤ 300
  · exact h1 k g hle
  · exact h2 k g (by omega)

end OMA.R_oeis_a001013_R3_H1_R1
