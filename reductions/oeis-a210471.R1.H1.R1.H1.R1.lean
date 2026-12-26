import OMAReductions.R_oeis_a210471_R1_H1_R1

/-!
Split H1 interval 250 < m at m = 550.
-/

namespace OMA.R_oeis_a210471_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 250 < m → m ≤ 550 → m % 2 = 0 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 550 < m → m % 2 = 0 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a210471_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 550
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a210471_R1_H1_R1_H1_R1
