import OMAReductions.R_oeis_a120292_R1_H1_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_oeis_a120292_R1_H1_R1_H2_R1

open OMA.A120292 OMA.S_oeis_a120292

def H1 : Prop :=
  ∀ t k : ℕ, t ≤ 300 → t.Prime → 2 < t → 1 ≤ k → 4096^3 ≤ t^(k+3) →
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3)

def H2 : Prop :=
  ∀ t k : ℕ, 300 < t → t.Prime → 2 < t → 1 ≤ k → 4096^3 ≤ t^(k+3) →
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3)

theorem main : H1 → H2 → OMA.R_oeis_a120292_R1_H1_R1.H2 := by
  intro h1 h2 t k
  by_cases hle : t ≤ 300
  · exact h1 t k hle
  · exact h2 t k (by omega)

end OMA.R_oeis_a120292_R1_H1_R1_H2_R1
