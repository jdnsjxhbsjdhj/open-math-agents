import OMAReductions.R_oeis_a321137_R1

/-!
Split H1 interval 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a321137_R1_H1_R1

open OMA.S_oeis_a321137 Function

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) →
    ∀ p : ℕ, p.Prime → p ≤ 7 → m.factorization p ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) →
    ∀ p : ℕ, p.Prime → p ≤ 7 → m.factorization p ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a321137_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a321137_R1_H1_R1
