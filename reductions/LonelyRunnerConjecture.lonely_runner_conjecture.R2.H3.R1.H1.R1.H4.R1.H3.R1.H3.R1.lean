import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1

/-!
Split H3 interval 401 ≤ M at M = 575.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1

open MeasureTheory Set

def H1 : Prop :=
  ∀ M : ℕ, 401 ≤ M → M ≤ 575 → M ≤ 750 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

def H2 : Prop :=
  ∀ M : ℕ, 575 < M → M ≤ 750 →
    ∃ (Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 575
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
