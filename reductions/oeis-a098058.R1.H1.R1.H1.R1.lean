import OMAReductions.R_oeis_a098058_R1_H1_R1

/-!
Split H1 at length = 300.
-/

namespace OMA.R_oeis_a098058_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ length : ℕ, length ≤ 300 → Odd length → 15 ≤ length → length % 4 = 1 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

def H2 : Prop :=
  ∀ length : ℕ, 300 < length → Odd length → 15 ≤ length → length % 4 = 1 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1_H1_R1.H1 := by
  intro h1 h2 length
  by_cases hle : length ≤ 300
  · exact h1 length hle
  · exact h2 length (by omega)

end OMA.R_oeis_a098058_R1_H1_R1_H1_R1
