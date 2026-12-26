import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2

/-!
Split tail 105 ≤ n at n = 405.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 105 ≤ n → n ≤ 405 → Odd n → ¬ (3 ∣ n) → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False

def H2 : Prop :=
  ∀ n : ℕ, 405 < n → Odd n → ¬ (3 ∣ n) → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 405
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H2_R1
