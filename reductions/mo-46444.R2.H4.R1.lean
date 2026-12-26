import OMAReductions.R_mo_46444_R2

/-!
Split H4 interval 1 < n at n = 301.
-/

namespace OMA.R_mo_46444_R2_H4_R1

open OMA.S_mo_46444
open Subgroup

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

theorem main : H1 → H2 → OMA.R_mo_46444_R2.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_46444_R2_H4_R1
