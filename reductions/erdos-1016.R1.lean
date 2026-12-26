import OMAStatements.S_erdos_1016

/-!
# Order-Parity Split (`Even n` vs. `Odd n`) for `erdos-1016`

Using monotonicity of the additive constant `C` (`max C₁ C₂`), splits the pancyclic graph
edge-count lower bound `erdos-1016` cleanly by the parity of the vertex count `n ≥ 3`:
- `H1`: even vertex counts `4 ≤ n`, `Even n`;
- `H2`: odd vertex counts `3 ≤ n`, `Odd n`.
-/

namespace OMA.R_erdos_1016_R1

open OMA.S_erdos_1016

/-- Pancyclic edge-count lower bound for even orders `4 ≤ n`, `Even n`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → Even n → ∀ G : SimpleGraph (Fin n), IsPancyclic G →
    (n : ℝ) + Real.logb 2 n + logStar n - C ≤ G.edgeSet.ncard

/-- Pancyclic edge-count lower bound for odd orders `3 ≤ n`, `Odd n`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Odd n → ∀ G : SimpleGraph (Fin n), IsPancyclic G →
    (n : ℝ) + Real.logb 2 n + logStar n - C ≤ G.edgeSet.ncard

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1016.main := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂, fun n hn G hpan => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · have h4 : 4 ≤ n := by
      obtain ⟨k, hk⟩ := hev
      omega
    linarith [h₁ n h4 hev G hpan, le_max_left C₁ C₂]
  · linarith [h₂ n hn hodd G hpan, le_max_right C₁ C₂]

end OMA.R_erdos_1016_R1
