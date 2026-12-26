import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q e : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 2 ≤ e → q^e ≠ 9 → (q % 3 ≠ 2 ∨ Even e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ p ∈ S, (1+p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ q e : ℕ, 300 < q → q.Prime → q ≠ 2 → 2 ≤ e → q^e ≠ 9 → (q % 3 ≠ 2 ∨ Even e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      (1 + q ^ e).factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ p ∈ S, (1+p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 q e
  by_cases hle : q ≤ 300
  · exact h1 q e hle
  · exact h2 q e (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1
