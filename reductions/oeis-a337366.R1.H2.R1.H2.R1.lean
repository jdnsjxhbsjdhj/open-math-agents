import OMAReductions.R_oeis_a337366_R1_H2_R1

/-!
Split tail 72 < n at n = 372.
-/

namespace OMA.R_oeis_a337366_R1_H2_R1_H2_R1

open OMA.S_oeis_a337366
open OMA.R_oeis_a337366_R1

def H1 : Prop :=
  ∀ n : ℕ, 72 < n → n ≤ 372 → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ t B : ℕ, cp n = B*t^3 ∧ ∃ d : ℕ, B ≤ d^3 ∧ d^3 ≤ 4*B ∧
      ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*B ∧ 3*z^3 ≤ B ∧ z^3 ≡ B [MOD d] ∧
        let q := (B-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

def H2 : Prop :=
  ∀ n : ℕ, 372 < n → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ t B : ℕ, cp n = B*t^3 ∧ ∃ d : ℕ, B ≤ d^3 ∧ d^3 ≤ 4*B ∧
      ∃ z : ℕ, 2*z ≤ d ∧ d^3 + 4*z^3 ≤ 4*B ∧ 3*z^3 ≤ B ∧ z^3 ≡ B [MOD d] ∧
        let q := (B-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

theorem main : H1 → H2 → OMA.R_oeis_a337366_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 372
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a337366_R1_H2_R1_H2_R1
