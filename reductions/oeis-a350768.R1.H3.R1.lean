import OMAReductions.R_oeis_a350768_R1

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a350768_R1_H3_R1

open OMA.S_oeis_a350768

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

theorem main : H1 → H2 → OMA.R_oeis_a350768_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a350768_R1_H3_R1
