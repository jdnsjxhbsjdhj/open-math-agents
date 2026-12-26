import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,true)], by simp, hq⟩
  ·
    cases e119_0 : c 119 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, true) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (88, true) (by simp)
      · exact e119_0
    | false =>
      cases e95_1 : c 95 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (88, true) (by simp)
        · exact e119_0
        · exact e95_1
      | false =>
        cases e135_2 : c 135 with
        | true =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, true) (by simp)
          · exact hq (103, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact hq (94, false) (by simp)
          · exact hq (88, true) (by simp)
          · exact e119_0
          · exact e95_1
          · exact e135_2
        | false =>
          cases e139_3 : c 139 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (103, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (88, true) (by simp)
            · exact e119_0
            · exact e95_1
            · exact e135_2
            · exact e139_3
          | false =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (103, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (88, true) (by simp)
            · exact e119_0
            · exact e95_1
            · exact e135_2
            · exact e139_3
  ·
    cases e138_0 : c 138 with
    | true =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, true) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (88, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (121, false) (by simp)
      · exact hq (109, false) (by simp)
      · exact hq (112, true) (by simp)
      · exact e138_0
    | false =>
      cases e78_1 : c 78 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (109, false) (by simp)
        · exact hq (112, true) (by simp)
        · exact e138_0
        · exact e78_1
      | false =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (109, false) (by simp)
        · exact hq (112, true) (by simp)
        · exact e138_0
        · exact e78_1
  ·
    cases e82_0 : c 82 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, true) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (88, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (121, false) (by simp)
      · exact hq (109, false) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (97, true) (by simp)
      · exact e82_0
    | false =>
      cases e76_1 : c 76 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (109, false) (by simp)
        · exact hq (112, false) (by simp)
        · exact hq (97, true) (by simp)
        · exact e82_0
        · exact e76_1
      | false =>
        cases e46_2 : c 46 with
        | true =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, true) (by simp)
          · exact hq (103, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact hq (94, false) (by simp)
          · exact hq (88, false) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (109, false) (by simp)
          · exact hq (112, false) (by simp)
          · exact hq (97, true) (by simp)
          · exact e82_0
          · exact e76_1
          · exact e46_2
        | false =>
          cases e70_3 : c 70 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (103, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (88, false) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (109, false) (by simp)
            · exact hq (112, false) (by simp)
            · exact hq (97, true) (by simp)
            · exact e82_0
            · exact e76_1
            · exact e46_2
            · exact e70_3
          | false =>
            cases e64_4 : c 64 with
            | true =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (120, true) (by simp)
              · exact hq (122, false) (by simp)
              · exact hq (128, false) (by simp)
              · exact hq (108, false) (by simp)
              · exact hq (106, false) (by simp)
              · exact hq (136, true) (by simp)
              · exact hq (103, false) (by simp)
              · exact hq (124, false) (by simp)
              · exact hq (94, false) (by simp)
              · exact hq (88, false) (by simp)
              · exact hq (118, false) (by simp)
              · exact hq (121, false) (by simp)
              · exact hq (109, false) (by simp)
              · exact hq (112, false) (by simp)
              · exact hq (97, true) (by simp)
              · exact e82_0
              · exact e76_1
              · exact e46_2
              · exact e70_3
              · exact e64_4
            | false =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (120, true) (by simp)
              · exact hq (122, false) (by simp)
              · exact hq (128, false) (by simp)
              · exact hq (108, false) (by simp)
              · exact hq (106, false) (by simp)
              · exact hq (136, true) (by simp)
              · exact hq (103, false) (by simp)
              · exact hq (124, false) (by simp)
              · exact hq (94, false) (by simp)
              · exact hq (88, false) (by simp)
              · exact hq (118, false) (by simp)
              · exact hq (121, false) (by simp)
              · exact hq (109, false) (by simp)
              · exact hq (112, false) (by simp)
              · exact hq (97, true) (by simp)
              · exact e82_0
              · exact e76_1
              · exact e46_2
              · exact e70_3
              · exact e64_4

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
