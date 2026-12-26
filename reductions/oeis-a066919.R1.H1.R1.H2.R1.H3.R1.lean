import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1

/-!
Split H3 at r = 300.
-/

namespace OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1

open OMA.S_oeis_a066919 (sigma)

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    (∀ k : ℕ, IsSquare (sigma^[k] (r^2))) →
    (∀ B k : ℕ, B.factorial ^ (2 * B.factorial + 1) ≤ k →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ sigma^[k] (r^2) * sigma^[k+1] (r^2)) →
    False

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    (∀ k : ℕ, IsSquare (sigma^[k] (r^2))) →
    (∀ B k : ℕ, B.factorial ^ (2 * B.factorial + 1) ≤ k →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ sigma^[k] (r^2) * sigma^[k+1] (r^2)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a066919_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1
