import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2

/-!
Split H2 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2_H2_R1

open Finset
open Finset

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → (∀ p∈c.primeFactors, 2 ≤ c.factorization p) →
    (∏ u∈c.primeFactors,(1+u^c.factorization u)).primeFactorsList.countP
      (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) ≤
      c.primeFactorsList.countP (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) →
    (∀ p:ℕ, p.Prime → p≠5 → c≠p^2) →
    ∃ Q : Finset ℕ, (∀ q∈Q, q.Prime ∧ q≠2) ∧ ∃ K : ℕ,
    ∀ s j d : ℕ, ∀ P : Finset ℕ, 28 ≤ s → 4*(c+1) ≤ 2^s →
      Odd d → 1 < d → d < c → d ∣ c → (∀ p∈P, p.Prime ∧ 2 < p) →
      (∏ p∈P,(p+1))<2*(∏ p∈P,p) →
      (2*(2^s*(2^s-1))+1)*(∏ p∈P,(p+1))=(2^j*d)*(∏ p∈P,p) →
      ((s%60=7 ∨ s%60=52) → 13∣d ∨ 41∣d ∨ 7∣d) →
      (2*(2^s*(2^s-1))+1).primeFactorsList.countP
        (fun p => decide (p%24=13 ∧ ¬ ∃ q∈Q, q∣p+1)) ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → (∀ p∈c.primeFactors, 2 ≤ c.factorization p) →
    (∏ u∈c.primeFactors,(1+u^c.factorization u)).primeFactorsList.countP
      (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) ≤
      c.primeFactorsList.countP (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) →
    (∀ p:ℕ, p.Prime → p≠5 → c≠p^2) →
    ∃ Q : Finset ℕ, (∀ q∈Q, q.Prime ∧ q≠2) ∧ ∃ K : ℕ,
    ∀ s j d : ℕ, ∀ P : Finset ℕ, 28 ≤ s → 4*(c+1) ≤ 2^s →
      Odd d → 1 < d → d < c → d ∣ c → (∀ p∈P, p.Prime ∧ 2 < p) →
      (∏ p∈P,(p+1))<2*(∏ p∈P,p) →
      (2*(2^s*(2^s-1))+1)*(∏ p∈P,(p+1))=(2^j*d)*(∏ p∈P,p) →
      ((s%60=7 ∨ s%60=52) → 13∣d ∨ 41∣d ∨ 7∣d) →
      (2*(2^s*(2^s-1))+1).primeFactorsList.countP
        (fun p => decide (p%24=13 ∧ ¬ ∃ q∈Q, q∣p+1)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2_H2_R1
