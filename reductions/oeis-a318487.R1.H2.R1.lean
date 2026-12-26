import OMAReductions.R_oeis_a318487_R1

/-!
Split tail 199254 < n at n = 200254.
-/

namespace OMA.R_oeis_a318487_R1_H2_R1

open OMA.S_oeis_a318487

def H1 : Prop :=
  ∀ n : ℕ, 199254 < n → n ≤ 200254 → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

def H2 : Prop :=
  ∀ n : ℕ, 200254 < n → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

theorem main : H1 → H2 → OMA.R_oeis_a318487_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 200254
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a318487_R1_H2_R1
