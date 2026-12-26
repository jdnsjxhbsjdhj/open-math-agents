import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1

/-!
Split H1 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun q => ((q+1).primeFactors.filter (fun p => p ∈ S ∧ ¬ p ∣ 2^a+1)).Nonempty)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun q => ((q+1).primeFactors.filter (fun p => p ∈ S ∧ ¬ p ∣ 2^a+1)).Nonempty)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1.H1 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H1_R1
