import OMAReductions.R_oeis_a230668_R1_H1_R1

/-!
Split tail 17 ≤ m at m = 317.
-/

namespace OMA.R_oeis_a230668_R1_H1_R1_H2_R1

open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ m : ℕ, 17 ≤ m → m ≤ 317 → m % 20 = 17 → Good (m + 8) → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

def H2 : Prop :=
  ∀ m : ℕ, 317 < m → m % 20 = 17 → Good (m + 8) → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 317
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a230668_R1_H1_R1_H2_R1
