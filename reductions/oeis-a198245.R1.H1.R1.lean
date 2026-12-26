import OMAReductions.R_oeis_a198245_R1

/-!
Split H1 interval 45 < n at n = 345.
-/

namespace OMA.R_oeis_a198245_R1_H1_R1

open OMA.S_oeis_a198245
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 45 < n → n ≤ 345 → Odd n →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 345 < n → Odd n →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)

theorem main : H1 → H2 → OMA.R_oeis_a198245_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 345
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a198245_R1_H1_R1
