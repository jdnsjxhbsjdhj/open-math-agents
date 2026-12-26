import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Balanced 4-way cube split of `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2` into slim CI-safe leaves. -/
-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-- Group 1 (1 prescribed cube(s), 147366 leaves). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 2 (1 prescribed cube(s), 141487 leaves). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 3 (4 prescribed cube(s), 121928 leaves). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Group 4 (4 prescribed cube(s), 122888 leaves). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    (∃ F ∈ ([
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, true)],
      [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 hc hne hav
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, false)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)]] : List (List (ℕ × Bool))) ++
      ([[(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, true)], [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with (((hF1 | hF2) | hF3) | hF4)
    · exact h1 c hl hr h0 ⟨F, hF1, hq⟩ hne hav
    · exact h2 c hl hr h0 ⟨F, hF2, hq⟩ hne hav
    · exact h3 c hl hr h0 ⟨F, hF3, hq⟩ hne hav
    · exact h4 c hl hr h0 ⟨F, hF4, hq⟩ hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e141 : c 141 = false := hq (141, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e138 : c 138 = false := hq (138, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e152 : c 152 = true := hq (152, true) (by decide)
    have e162 : c 162 = true := hq (162, true) (by decide)
    exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e162])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e141 : c 141 = false := hq (141, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e138 : c 138 = false := hq (138, false) (by decide)
    have e135 : c 135 = true := hq (135, true) (by decide)
    have e152 : c 152 = false := hq (152, false) (by decide)
    have e154 : c 154 = false := hq (154, false) (by decide)
    cases e75 : c 75 with
    | true =>
      exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e154, e75])
    | false =>
      exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e152, e154, e75])
  ·
    have e129 : c 129 = false := hq (129, false) (by decide)
    have e130 : c 130 = true := hq (130, true) (by decide)
    have e131 : c 131 = true := hq (131, true) (by decide)
    have e141 : c 141 = false := hq (141, false) (by decide)
    have e144 : c 144 = false := hq (144, false) (by decide)
    have e156 : c 156 = false := hq (156, false) (by decide)
    have e138 : c 138 = false := hq (138, false) (by decide)
    have e135 : c 135 = false := hq (135, false) (by decide)
    cases e76 : c 76 with
    | true =>
      exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76])
    | false =>
      cases e202 : c 202 with
      | true =>
        exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202])
      | false =>
        cases e82 : c 82 with
        | true =>
          exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202, e82])
        | false =>
          cases e201 : c 201 with
          | true =>
            exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202, e82, e201])
          | false =>
            cases e159 : c 159 with
            | true =>
              exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202, e82, e201, e159])
            | false =>
              cases e123 : c 123 with
              | true =>
                exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, true)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202, e82, e201, e159, e123])
              | false =>
                exact go [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, false)] (by decide) (by simp [e129, e130, e131, e141, e144, e156, e138, e135, e76, e202, e82, e201, e159, e123])

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
