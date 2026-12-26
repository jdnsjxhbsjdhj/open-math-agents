import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1` (6 disjoint cubes) into two
balanced disjoint sub-cases: `H1` (2 cubes) and `H2` (4 cubes), each covering ~50% of the
search space (`4.17e6` vs `4.41e6` under `strat_est_8c`).
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1

/-- Part 1: blue first agreement at `k = 3`, group 1a (2 cubes). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,false)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: blue first agreement at `k = 3`, group 1b (4 cubes). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(130,false),(162,false),(144,false),(156,false),(132,false),(126,false)],
      [(129,false),(130,false),(162,false),(144,false),(156,true)],
      [(129,false),(130,true),(144,false),(138,false),(141,false),(123,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c hl hr h0 ⟨_, by decide, hq⟩ hne hav
  · exact h2 c hl hr h0 ⟨_, by decide, hq⟩ hne hav
  · exact h2 c hl hr h0 ⟨_, by decide, hq⟩ hne hav
  · exact h1 c hl hr h0 ⟨_, by decide, hq⟩ hne hav
  · exact h1 c hl hr h0 ⟨_, by decide, hq⟩ hne hav
  · exact h2 c hl hr h0 ⟨_, by decide, hq⟩ hne hav

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
