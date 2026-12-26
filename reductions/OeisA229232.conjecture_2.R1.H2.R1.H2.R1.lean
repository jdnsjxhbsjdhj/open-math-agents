import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∀ hn : n > 1, 16 < n → Odd n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ hn : n > 1, 16 < n → Odd n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1
