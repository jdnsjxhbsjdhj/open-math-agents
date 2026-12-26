import OMAReductions.R_oeis_a284145_R1

/-!
Split H2 interval 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a284145_R1_H2_R1

open OMA.S_oeis_a284145

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

theorem main : H1 → H2 → OMA.R_oeis_a284145_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a284145_R1_H2_R1
