import OMAReductions.R_erdos_529_R1

/-!
Split H4 (k ≥ 5) at k = 305.
-/

namespace OMA.R_erdos_529_R1_H4_R1

open Filter OMA.S_erdos_529

def H1 : Prop :=
  ∀ k : ℕ, k ≥ 5 → k ≤ 305 → (fun n : ℕ ↦ (∑ w ∈ selfAvoidingWalks k n, ∑ i, ((position w n i : ℝ)) ^ 2) /
    (selfAvoidingWalks k n).card) =O[atTop] (fun n : ℕ ↦ (n : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → (fun n : ℕ ↦ (∑ w ∈ selfAvoidingWalks k n, ∑ i, ((position w n i : ℝ)) ^ 2) /
    (selfAvoidingWalks k n).card) =O[atTop] (fun n : ℕ ↦ (n : ℝ))

theorem main : H1 → H2 → OMA.R_erdos_529_R1.H4 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_erdos_529_R1_H4_R1
