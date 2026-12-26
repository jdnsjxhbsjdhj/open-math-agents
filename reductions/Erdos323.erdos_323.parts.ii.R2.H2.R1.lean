import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1

open Filter
open scoped Asymptotics

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R2.H2 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_Erdos323_erdos_323_parts_ii_R2_H2_R1
