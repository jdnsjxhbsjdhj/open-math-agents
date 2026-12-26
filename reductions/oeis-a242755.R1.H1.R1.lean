import OMAReductions.R_oeis_a242755_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a242755_R1_H1_R1

open OMA.S_oeis_a242755

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ m : ℕ, B ≤ m ∧ B < 2 ^ m ∧ ∃ S : Finset ℕ,
    3 * 2 ^ m < S.card * m ^ 2 ∧
    ∀ p ∈ S, 2 ^ m < p ∧ p ≤ 2 * 2 ^ m ∧ p.Prime ∧
      ∃ q : ℕ, 2 ≤ q ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p] ∧
        ∀ d : ℕ, d ∣ q → 1 < d → 2 * 2 ^ m < d ^ 3

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ m : ℕ, B ≤ m ∧ B < 2 ^ m ∧ ∃ S : Finset ℕ,
    3 * 2 ^ m < S.card * m ^ 2 ∧
    ∀ p ∈ S, 2 ^ m < p ∧ p ≤ 2 * 2 ^ m ∧ p.Prime ∧
      ∃ q : ℕ, 2 ≤ q ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p] ∧
        ∀ d : ℕ, d ∣ q → 1 < d → 2 * 2 ^ m < d ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a242755_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a242755_R1_H1_R1
