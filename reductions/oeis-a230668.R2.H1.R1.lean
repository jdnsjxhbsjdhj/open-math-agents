import OMAReductions.R_oeis_a230668_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a230668_R2_H1_R1

open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → (∀ i < 5, Squarefree (m + 2 * i)) →
    (∀ i < 5, Good (m + 2 * i)) → m % 10 = 1

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → (∀ i < 5, Squarefree (m + 2 * i)) →
    (∀ i < 5, Good (m + 2 * i)) → m % 10 = 1

theorem main : H1 → H2 → OMA.R_oeis_a230668_R2.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a230668_R2_H1_R1
