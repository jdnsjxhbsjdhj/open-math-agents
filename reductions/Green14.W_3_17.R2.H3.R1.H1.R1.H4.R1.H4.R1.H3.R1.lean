import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H3` (blue first agreement at `k = 3`,
cells `131` and `147`, with `c 128 = true`) into 4 balanced groups of cubes of one
complete refutation tree (2556644 exact leaves under `trail [4,3,2,2,2,2,2,2,5]`,
partitioned into 24 disjoint cubes across the three live `(c 129, c 130)` cases).
The trivial branch `c 129 = true, c 130 = true` is proved directly inside `main` via
the red 3-term arithmetic progression `128, 129, 130`, leaving zero dead cubes.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-- Blue first agreement at `k = 3` on group 1 (6 cubes, 638998 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(130,false),(162,false),(144,false),(156,false),(132,false),(126,false)],
      [(129,false),(130,false),(162,false),(144,false),(156,true)],
      [(129,false),(130,true),(144,false),(138,false),(141,false),(123,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,false)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 3` on group 2 (6 cubes, 639173 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(130,false),(162,false),(144,false),(156,false),(132,false),(126,true)],
      [(129,false),(130,false),(162,false),(144,true)],
      [(129,false),(130,true),(144,false),(138,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 3` on group 3 (6 cubes, 639263 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(130,false),(162,false),(144,false),(156,false),(132,true)],
      [(129,false),(130,true),(144,false),(138,false),(141,false),(123,false),(120,false)],
      [(129,false),(130,true),(144,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,true)],
      [(129,true),(130,false),(162,false),(174,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 3` on group 4 (6 cubes, 639210 leaves). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = false →
    c (150 - 3) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129,false),(130,false),(162,true)],
      [(129,false),(130,true),(144,false),(138,false),(141,false),(123,false),(120,true)],
      [(129,false),(130,true),(144,false),(138,false),(141,true)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,false),(192,false)],
      [(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,false),(192,true)],
      [(129,true),(130,false),(162,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  cases e129 : c 129 with
  | true =>
    cases e130 : c 130 with
    | true =>
      refine hav true 128 1 (by decide) (by decide) ?_
      intro t ht
      change t ≤ 2 at ht
      match t with
      | 0 => exact h0
      | 1 => exact e129
      | 2 => exact e130
      | _ + 3 => omega
    | false =>
      cases e162 : c 162 with
      | true =>
        exact h4 c hl hr h0 ⟨[(129,true),(130,false),(162,true)], by decide, by simp [e129, e130, e162]⟩ hne hav
      | false =>
        cases e174 : c 174 with
        | true =>
          exact h3 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,true)], by decide, by simp [e129, e130, e162, e174]⟩ hne hav
        | false =>
          cases e156 : c 156 with
          | true =>
            exact h2 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,true)], by decide, by simp [e129, e130, e162, e174, e156]⟩ hne hav
          | false =>
            cases e144 : c 144 with
            | true =>
              exact h3 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,true)], by decide, by simp [e129, e130, e162, e174, e156, e144]⟩ hne hav
            | false =>
              cases e180 : c 180 with
              | true =>
                exact h3 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180]⟩ hne hav
              | false =>
                cases e132 : c 132 with
                | true =>
                  exact h2 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132]⟩ hne hav
                | false =>
                  cases e120 : c 120 with
                  | true =>
                    exact h1 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120]⟩ hne hav
                  | false =>
                    cases e114 : c 114 with
                    | true =>
                      exact h2 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120, e114]⟩ hne hav
                    | false =>
                      cases e186 : c 186 with
                      | true =>
                        cases e96 : c 96 with
                        | true =>
                          exact h1 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120, e114, e186, e96]⟩ hne hav
                        | false =>
                          exact h1 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,true),(96,false)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120, e114, e186, e96]⟩ hne hav
                      | false =>
                        cases e192 : c 192 with
                        | true =>
                          exact h4 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,false),(192,true)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120, e114, e186, e192]⟩ hne hav
                        | false =>
                          exact h4 c hl hr h0 ⟨[(129,true),(130,false),(162,false),(174,false),(156,false),(144,false),(180,false),(132,false),(120,false),(114,false),(186,false),(192,false)], by decide, by simp [e129, e130, e162, e174, e156, e144, e180, e132, e120, e114, e186, e192]⟩ hne hav
  | false =>
    cases e130 : c 130 with
    | true =>
      cases e144 : c 144 with
      | true =>
        exact h3 c hl hr h0 ⟨[(129,false),(130,true),(144,true)], by decide, by simp [e129, e130, e144]⟩ hne hav
      | false =>
        cases e138 : c 138 with
        | true =>
          exact h2 c hl hr h0 ⟨[(129,false),(130,true),(144,false),(138,true)], by decide, by simp [e129, e130, e144, e138]⟩ hne hav
        | false =>
          cases e141 : c 141 with
          | true =>
            exact h4 c hl hr h0 ⟨[(129,false),(130,true),(144,false),(138,false),(141,true)], by decide, by simp [e129, e130, e144, e138, e141]⟩ hne hav
          | false =>
            cases e123 : c 123 with
            | true =>
              exact h1 c hl hr h0 ⟨[(129,false),(130,true),(144,false),(138,false),(141,false),(123,true)], by decide, by simp [e129, e130, e144, e138, e141, e123]⟩ hne hav
            | false =>
              cases e120 : c 120 with
              | true =>
                exact h4 c hl hr h0 ⟨[(129,false),(130,true),(144,false),(138,false),(141,false),(123,false),(120,true)], by decide, by simp [e129, e130, e144, e138, e141, e123, e120]⟩ hne hav
              | false =>
                exact h3 c hl hr h0 ⟨[(129,false),(130,true),(144,false),(138,false),(141,false),(123,false),(120,false)], by decide, by simp [e129, e130, e144, e138, e141, e123, e120]⟩ hne hav
    | false =>
      cases e162 : c 162 with
      | true =>
        exact h4 c hl hr h0 ⟨[(129,false),(130,false),(162,true)], by decide, by simp [e129, e130, e162]⟩ hne hav
      | false =>
        cases e144 : c 144 with
        | true =>
          exact h2 c hl hr h0 ⟨[(129,false),(130,false),(162,false),(144,true)], by decide, by simp [e129, e130, e162, e144]⟩ hne hav
        | false =>
          cases e156 : c 156 with
          | true =>
            exact h1 c hl hr h0 ⟨[(129,false),(130,false),(162,false),(144,false),(156,true)], by decide, by simp [e129, e130, e162, e144, e156]⟩ hne hav
          | false =>
            cases e132 : c 132 with
            | true =>
              exact h3 c hl hr h0 ⟨[(129,false),(130,false),(162,false),(144,false),(156,false),(132,true)], by decide, by simp [e129, e130, e162, e144, e156, e132]⟩ hne hav
            | false =>
              cases e126 : c 126 with
              | true =>
                exact h2 c hl hr h0 ⟨[(129,false),(130,false),(162,false),(144,false),(156,false),(132,false),(126,true)], by decide, by simp [e129, e130, e162, e144, e156, e132, e126]⟩ hne hav
              | false =>
                exact h1 c hl hr h0 ⟨[(129,false),(130,false),(162,false),(144,false),(156,false),(132,false),(126,false)], by decide, by simp [e129, e130, e162, e144, e156, e132, e126]⟩ hne hav

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
