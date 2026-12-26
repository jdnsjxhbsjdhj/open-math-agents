import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1

/-!
Split H2 (n ≥ 1) at n = 301.
-/

namespace OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → n ≤ 301 → ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    (∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      (h+P.card).choose h ≤
        ((Icc 1 ((n+(a+D)+1)^h)).filter (fun v => v.primeFactors ⊆ P.erase p)).card) →
    ((Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)).card ≤ P.card

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    (∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      (h+P.card).choose h ≤
        ((Icc 1 ((n+(a+D)+1)^h)).filter (fun v => v.primeFactors ⊆ P.erase p)).card) →
    ((Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)).card ≤ P.card

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1
