import OMAReductions.R_mo_224254_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_mo_224254_R1_H2_R1

open OMA.S_mo_224254

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → -(Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)) <
      (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → -(Real.log (n + 2) ^ 2 * Real.sqrt (n + 2)) <
      (pi2 n : ℝ) - 2 * twinConst * ∫ x in (2 : ℝ)..n, 1 / Real.log x ^ 2

theorem main : H1 → H2 → OMA.R_mo_224254_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_224254_R1_H2_R1
