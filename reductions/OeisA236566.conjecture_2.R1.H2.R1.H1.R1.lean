import OMAReductions.R_OeisA236566_conjecture_2_R1_H2_R1

/-!
Split H1 interval 4000 < n at n = 5000.
-/

namespace OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1

open Finset
open Finset
open Classical in
open Finset Filter
open OMA.IndexedTwinTail

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 5000 → (2*n+1).Prime →
    (∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime) →
    (∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime)) →
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p → ¬ (2*p ≡ 2*n+1 [MOD s])

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → (2*n+1).Prime →
    (∀ p ∈ ({3,5,11} : Finset ℕ), ¬ (2*n+1-2*p).Prime) →
    (∀ q ∈ ({3,5} : Finset ℕ), ¬ ((n-(q-1)/2).Prime ∧
      (Nat.nth Nat.Prime ((n-(q-1)/2)+1)+2).Prime)) →
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
      ∀ s : ℕ, s.Prime → 3 ≤ s → s^2 ≤ 2*n+1-2*p → ¬ (2*p ≡ 2*n+1 [MOD s])

theorem main : H1 → H2 → OMA.R_OeisA236566_conjecture_2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1
