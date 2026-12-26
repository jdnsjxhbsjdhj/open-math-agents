import OMAReductions.R_oeis_a264789_R1

/-!
Split H1 interval 1000 ≤ n at n = 2000.
-/

namespace OMA.R_oeis_a264789_R1_H1_R1

open OMA.S_oeis_a264789

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 2000 → ∃ k : ℕ, 1 ≤ k ∧
      39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ k : ℕ, 1 ≤ k ∧
      39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card

theorem main : H1 → H2 → OMA.R_oeis_a264789_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264789_R1_H1_R1
