import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 6 = 1 → 85 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 6 = 1 → 85 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1
