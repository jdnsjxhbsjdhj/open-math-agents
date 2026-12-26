import OMAReductions.R_oeis_a290815_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a290815_R1_H2_R1_H2_R1

open OMA.S_oeis_a290815 OMA.R_oeis_a290815_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ m e : ℕ, m ≤ 300 → 3 ≤ m → 3 ∣ m →
    (9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1) → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

def H2 : Prop :=
  ∀ m e : ℕ, 300 < m → 3 ≤ m → 3 ∣ m →
    (9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1) → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

theorem main : H1 → H2 → OMA.R_oeis_a290815_R1_H2_R1.H2 := by
  intro h1 h2 m e
  by_cases hle : m ≤ 300
  · exact h1 m e hle
  · exact h2 m e (by omega)

end OMA.R_oeis_a290815_R1_H2_R1_H2_R1
