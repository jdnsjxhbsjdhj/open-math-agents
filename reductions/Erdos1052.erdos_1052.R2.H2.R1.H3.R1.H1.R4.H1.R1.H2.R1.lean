import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1_H2_R1

open Finset
open scoped Classical
open scoped Classical
open scoped Classical
open Finset
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators

def H1 : Prop :=
  ∀ d k : ℕ, d ≤ 300 → Odd d → 1 < d → d < 2^k → 2^k < 2*d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∀ h : ℕ → ℕ, h 2 = 1 →
      (∀ x y : ℕ, x≠0 → y≠0 → h (x*y) = h x+h y) →
      (∀ p : ℕ, p.Prime → 2<p → h (p+1) = h p) → (∀ n : ℕ, n≠0 → n≤2^(h n)) →
      ∀ s : ℕ, ∃ P : ℕ, ∀ (a : ℕ) (S : Finset ℕ), max 5 k ≤ a →
        (∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d) →
        (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p) →
        (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ a →
          (∀ r : ℕ, r.Prime → Odd r → r ∣ a → r=p) → max 5 k ≤ a/p →
          h (2^(a/p)+1)-a/p < h (2^a+1)-a) → a.factorization 2=s →
          ∀ p : ℕ, p.Prime → Odd p → p∣a → p≤P

def H2 : Prop :=
  ∀ d k : ℕ, 300 < d → Odd d → 1 < d → d < 2^k → 2^k < 2*d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∀ h : ℕ → ℕ, h 2 = 1 →
      (∀ x y : ℕ, x≠0 → y≠0 → h (x*y) = h x+h y) →
      (∀ p : ℕ, p.Prime → 2<p → h (p+1) = h p) → (∀ n : ℕ, n≠0 → n≤2^(h n)) →
      ∀ s : ℕ, ∃ P : ℕ, ∀ (a : ℕ) (S : Finset ℕ), max 5 k ≤ a →
        (∀p∈S,p.Prime ∧ p≠2 ∧ ¬p∣d) →
        (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*d*(∏p∈S,p) →
        (∀ p : ℕ, p.Prime → Odd p → p^2 ∣ a →
          (∀ r : ℕ, r.Prime → Odd r → r ∣ a → r=p) → max 5 k ≤ a/p →
          h (2^(a/p)+1)-a/p < h (2^a+1)-a) → a.factorization 2=s →
          ∀ p : ℕ, p.Prime → Odd p → p∣a → p≤P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1.H2 := by
  intro h1 h2 d k
  by_cases hle : d ≤ 300
  · exact h1 d k hle
  · exact h2 d k (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4_H1_R1_H2_R1
