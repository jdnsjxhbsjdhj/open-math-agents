import OMAReductions.R_oeis_a287299_R1_H2_R1

/-!
Split H1 interval 5000 < n at n = 6000.
-/

namespace OMA.R_oeis_a287299_R1_H2_R1_H1_R1

open OMA.S_oeis_a287299

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 6000 → n%4≠1 →
    ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n=p^2+b

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → n%4≠1 →
    ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n=p^2+b

theorem main : H1 → H2 → OMA.R_oeis_a287299_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a287299_R1_H2_R1_H1_R1
