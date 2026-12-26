import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R2

/-!
Split tail 10000 ≤ p at p = 11000.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 10000 ≤ p → p ≤ 11000 → p.Prime → Kurepa.left_factorial p % p ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 11000 < p → p.Prime → Kurepa.left_factorial p % p ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 11000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1
