import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → p%4 = 3 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 ≤ p → p%4 = 3 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1
