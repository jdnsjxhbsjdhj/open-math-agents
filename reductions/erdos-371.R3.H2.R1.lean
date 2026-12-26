import OMAReductions.R_erdos_371_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_erdos_371_R3_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card : ℕ) : ℤ) - 1 * N| < 2 * N

theorem main : H1 → H2 → OMA.R_erdos_371_R3.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_erdos_371_R3_H2_R1
