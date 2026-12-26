import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1
