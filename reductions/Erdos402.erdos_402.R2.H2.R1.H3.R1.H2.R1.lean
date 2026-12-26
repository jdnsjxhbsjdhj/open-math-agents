import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1

/-!
Split tail 2220000000000 < N at N = 2220000001000.
-/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ N : ℕ, 2220000000000 < N → N ≤ 2220000001000 → ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
    (∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2 * q < N) →
    (∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < N) →
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p < 2 * N ∧ ((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).card ≤ 2 * N - p

def H2 : Prop :=
  ∀ N : ℕ, 2220000001000 < N → ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
    (∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2 * q < N) →
    (∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < N) →
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p < 2 * N ∧ ((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).card ≤ 2 * N - p

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 2220000001000
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1
