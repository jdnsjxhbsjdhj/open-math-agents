import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_mo_374173_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    (∀ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 ≠ 1) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 2) →
    ((∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 3) ∨
      3 ≤ ((range (1 + Nat.log 5 k)).filter (fun i => k / 5^i % 5 = 2)).card) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p^i % p)) r

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    (∀ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 ≠ 1) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 2) →
    ((∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 3) ∨
      3 ≤ ((range (1 + Nat.log 5 k)).filter (fun i => k / 5^i % 5 = 2)).card) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p) →
        ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p^i % p)) r

theorem main : H1 → H2 → OMA.R_mo_374173_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mo_374173_R1_H1_R1_H2_R1_H2_R1
