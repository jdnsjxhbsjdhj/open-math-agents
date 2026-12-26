import OMAReductions.R_mo_315679_R1_H2_R1

/-!
Split tail 9 ≤ n at n = 309.
-/

namespace OMA.R_mo_315679_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 309 → let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    ∀ s t : Finset V, Fintype.card V < 2*s.card → Fintype.card V < 2*t.card →
      ∃ i ∈ s, ∃ j ∈ t, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)

def H2 : Prop :=
  ∀ n : ℕ, 309 < n → let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    ∀ s t : Finset V, Fintype.card V < 2*s.card → Fintype.card V < 2*t.card →
      ∃ i ∈ s, ∃ j ∈ t, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)

theorem main : H1 → H2 → OMA.R_mo_315679_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 309
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_315679_R1_H2_R1_H2_R1
