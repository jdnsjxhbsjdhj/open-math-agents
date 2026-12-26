import OMAReductions.R_mo_510780_R1

/-!
Split H4 interval 0 < n at n = 300.
-/

namespace OMA.R_mo_510780_R1_H4_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour dyadicSum additiveCharacter)

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_mo_510780_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_510780_R1_H4_R1
