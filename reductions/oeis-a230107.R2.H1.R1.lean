import OMAReductions.R_oeis_a230107_R2

/-!
Split H1 at C = 300.
-/

namespace OMA.R_oeis_a230107_R2_H1_R1

open OMA.S_oeis_a230107 Finset

def H1 : Prop :=
  ∀ C : ℕ, C ≤ 300 → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

def H2 : Prop :=
  ∀ C : ℕ, 300 < C → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

theorem main : H1 → H2 → OMA.R_oeis_a230107_R2.H1 := by
  intro h1 h2 C
  by_cases hle : C ≤ 300
  · exact h1 C hle
  · exact h2 C (by omega)

end OMA.R_oeis_a230107_R2_H1_R1
