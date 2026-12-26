import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)], by simp, hq⟩
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,true)], by simp, hq⟩
  ·
    cases e98_0 : c 98 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,true)], by simp, ?_⟩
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
      · exact hq (94, true) (by simp)
      · exact hq (138, false) (by simp)
      · exact e98_0
    | false =>
      cases e114_1 : c 114 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,true)], by simp, ?_⟩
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
        · exact hq (94, true) (by simp)
        · exact hq (138, false) (by simp)
        · exact e98_0
        · exact e114_1
      | false =>
        cases e154_2 : c 154 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,true)], by simp, ?_⟩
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
          · exact hq (94, true) (by simp)
          · exact hq (138, false) (by simp)
          · exact e98_0
          · exact e114_1
          · exact e154_2
        | false =>
          cases e170_3 : c 170 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,true)], by simp, ?_⟩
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
            · exact hq (94, true) (by simp)
            · exact hq (138, false) (by simp)
            · exact e98_0
            · exact e114_1
            · exact e154_2
            · exact e170_3
          | false =>
            cases e90_4 : c 90 with
            | true =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,true)], by simp, ?_⟩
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
              · exact hq (94, true) (by simp)
              · exact hq (138, false) (by simp)
              · exact e98_0
              · exact e114_1
              · exact e154_2
              · exact e170_3
              · exact e90_4
            | false =>
              cases e82_5 : c 82 with
              | true =>
                refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,true)], by simp, ?_⟩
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
                · exact hq (94, true) (by simp)
                · exact hq (138, false) (by simp)
                · exact e98_0
                · exact e114_1
                · exact e154_2
                · exact e170_3
                · exact e90_4
                · exact e82_5
              | false =>
                refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,false)], by simp, ?_⟩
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
                · exact hq (94, true) (by simp)
                · exact hq (138, false) (by simp)
                · exact e98_0
                · exact e114_1
                · exact e154_2
                · exact e170_3
                · exact e90_4
                · exact e82_5
  ·
    cases e98_0 : c 98 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,true)], by simp, ?_⟩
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
      · exact hq (88, false) (by simp)
      · exact hq (118, true) (by simp)
      · exact e98_0
    | false =>
      cases e90_1 : c 90 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,true)], by simp, ?_⟩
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
        · exact hq (88, false) (by simp)
        · exact hq (118, true) (by simp)
        · exact e98_0
        · exact e90_1
      | false =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,false)], by simp, ?_⟩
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
        · exact hq (88, false) (by simp)
        · exact hq (118, true) (by simp)
        · exact e98_0
        · exact e90_1
  ·
    cases e78_0 : c 78 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,true)], by simp, ?_⟩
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
      · exact hq (88, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (121, false) (by simp)
      · exact hq (109, true) (by simp)
      · exact e78_0
    | false =>
      cases e90_1 : c 90 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,true)], by simp, ?_⟩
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
        · exact hq (109, true) (by simp)
        · exact e78_0
        · exact e90_1
      | false =>
        cases e102_2 : c 102 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,true)], by simp, ?_⟩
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
          · exact hq (109, true) (by simp)
          · exact e78_0
          · exact e90_1
          · exact e102_2
        | false =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,false)], by simp, ?_⟩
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
          · exact hq (109, true) (by simp)
          · exact e78_0
          · exact e90_1
          · exact e102_2

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
