import OMAReductions.R_oeis_a081169_R2_H1_R1

/-!
Split H1 interval 20000 ≤ n at n = 21000.
-/

namespace OMA.R_oeis_a081169_R2_H1_R1_H1_R1

open OMA.S_oeis_a081169

def H1 : Prop :=
  ∀ n : ℕ, 20000 ≤ n → n ≤ 21000 → n % 256 ∈ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229] →
    ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 21000 < n → n % 256 ∈ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229] →
    ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a081169_R2_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 21000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a081169_R2_H1_R1_H1_R1
