import OMAReductions.R_OeisA135508_conjecture_R3

/-!
Split H3 interval 5 ≤ m at m = 305.
-/

namespace OMA.R_OeisA135508_conjecture_R3_H3_R1

open OeisA135508

def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 305 → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

def H2 : Prop :=
  ∀ m : ℕ, 305 < m → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R3.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 305
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA135508_conjecture_R3_H3_R1
