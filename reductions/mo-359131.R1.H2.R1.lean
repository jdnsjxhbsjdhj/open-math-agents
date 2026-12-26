import OMAReductions.R_mo_359131_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_mo_359131_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

theorem main : H1 → H2 → OMA.R_mo_359131_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mo_359131_R1_H2_R1
