import OMAReductions.R_Erdos723_erdos_723_R1_H3_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (n = 20 ∨ 24 ≤ n) → ¬ IsPrimePow n →
    (n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ h0 : 0 < n,
    ¬ ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n,
      (∀ k c, L k ⟨0, h0⟩ c = c) ∧
      (∀ k r, Function.Injective (L k r)) ∧
      (∀ k c, Function.Injective (fun r => L k r c)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (n = 20 ∨ 24 ≤ n) → ¬ IsPrimePow n →
    (n % 4 = 1 ∨ n % 4 = 2 → ∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ h0 : 0 < n,
    ¬ ∃ L : Fin (n - 3) → Fin n → Fin n → Fin n,
      (∀ k c, L k ⟨0, h0⟩ c = c) ∧
      (∀ k r, Function.Injective (L k r)) ∧
      (∀ k c, Function.Injective (fun r => L k r c)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Function.Injective (fun p : Fin n × Fin n => (L k₁ p.1 p.2, L k₂ p.1 p.2)))

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1_H3_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos723_erdos_723_R1_H3_R1_H4_R1
