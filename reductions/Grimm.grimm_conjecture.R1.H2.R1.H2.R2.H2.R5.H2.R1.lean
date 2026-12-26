import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      ∀ b : Fin k, b ∈ T → (∀ i ∈ T, i ≤ b) →
      (∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ T) →
        E.card ≤ ((E.biUnion fun i => (n + i).primeFactors) \
          (T.biUnion fun i => (n + i).primeFactors)).card) →
      (∀ i : Fin k, i ≤ b →
        ((n + i).primeFactors ⊆ T.biUnion (fun j => (n + j).primeFactors) ↔ i ∈ T)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      ∀ b : Fin k, b ∈ T → (∀ i ∈ T, i ≤ b) →
      (∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ T) →
        E.card ≤ ((E.biUnion fun i => (n + i).primeFactors) \
          (T.biUnion fun i => (n + i).primeFactors)).card) →
      (∀ i : Fin k, i ≤ b →
        ((n + i).primeFactors ⊆ T.biUnion (fun j => (n + j).primeFactors) ↔ i ∈ T)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1
