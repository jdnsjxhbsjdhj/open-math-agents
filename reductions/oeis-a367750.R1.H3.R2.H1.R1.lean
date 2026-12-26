import OMAReductions.R_oeis_a367750_R1_H3_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a367750_R1_H3_R2_H1_R1

open OMA.S_oeis_a367750

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1)

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H3_R2.H1 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_oeis_a367750_R1_H3_R2_H1_R1
