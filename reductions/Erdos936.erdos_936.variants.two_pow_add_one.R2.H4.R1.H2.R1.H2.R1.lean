import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1

/-!
Split tail 0 < C at C = 300.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ C : ℕ, 0 < C → C ≤ 300 → ∃ M : ℕ, ∀ k t : ℕ, Odd t → M ≤ 2^k*t →
    C ≤ 2^(k+4) → ∀ d y : ℕ, Squarefree d → 1 < d → d ∣ t →
    (∀ p : ℕ, p.Prime → p ∣ d → 2^(k+4) ∣ p-1) →
    (2^(4*(2^k*t)))^2 + 1 ≠ d*y^2

def H2 : Prop :=
  ∀ C : ℕ, 300 < C → ∃ M : ℕ, ∀ k t : ℕ, Odd t → M ≤ 2^k*t →
    C ≤ 2^(k+4) → ∀ d y : ℕ, Squarefree d → 1 < d → d ∣ t →
    (∀ p : ℕ, p.Prime → p ∣ d → 2^(k+4) ∣ p-1) →
    (2^(4*(2^k*t)))^2 + 1 ≠ d*y^2

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases hle : C ≤ 300
  · exact h1 C hlo hle
  · exact h2 C (by omega)

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1_H2_R1
