import OMAReductions.R_oeis_a078720_R1_H2_R1

/-!
Split H1 interval 1000 ≤ n at n = 2000.
-/

namespace OMA.R_oeis_a078720_R1_H2_R1_H1_R1

open OMA.S_oeis_a078720

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 2000 → ([27,31,47,63,71,91,103,111,127] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ([27,31,47,63,71,91,103,111,127] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a078720_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a078720_R1_H2_R1_H1_R1
