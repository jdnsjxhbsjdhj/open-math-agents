import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Balanced 4-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: the board extends one of the listed refined cubes. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    exact h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,true)], by simp, hq⟩
  ·
    cases e154_0 : c 154 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (124, true) (by simp)
      · exact hq (146, false) (by simp)
      · exact hq (156, false) (by simp)
      · exact hq (141, true) (by simp)
      · exact e154_0
    | false =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (124, true) (by simp)
      · exact hq (146, false) (by simp)
      · exact hq (156, false) (by simp)
      · exact hq (141, true) (by simp)
      · exact e154_0
  ·
    cases e138_0 : c 138 with
    | true =>
      refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (112, true) (by simp)
      · exact hq (133, false) (by simp)
      · exact hq (139, true) (by simp)
      · exact e138_0
    | false =>
      cases e150_1 : c 150 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact hq (116, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (142, false) (by simp)
        · exact hq (148, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (112, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (139, true) (by simp)
        · exact e138_0
        · exact e150_1
      | false =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact hq (116, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (142, false) (by simp)
        · exact hq (148, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (112, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (139, true) (by simp)
        · exact e138_0
        · exact e150_1
  ·
    cases e121_0 : c 121 with
    | true =>
      refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (112, true) (by simp)
      · exact hq (133, false) (by simp)
      · exact hq (139, false) (by simp)
      · exact e121_0
    | false =>
      cases e145_1 : c 145 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact hq (116, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (142, false) (by simp)
        · exact hq (148, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (112, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (139, false) (by simp)
        · exact e121_0
        · exact e145_1
      | false =>
        cases e151_2 : c 151 with
        | true =>
          refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, false) (by simp)
          · exact hq (116, false) (by simp)
          · exact hq (94, false) (by simp)
          · exact hq (142, false) (by simp)
          · exact hq (148, false) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact hq (112, true) (by simp)
          · exact hq (133, false) (by simp)
          · exact hq (139, false) (by simp)
          · exact e121_0
          · exact e145_1
          · exact e151_2
        | false =>
          cases e157_3 : c 157 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, false) (by simp)
            · exact hq (116, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (142, false) (by simp)
            · exact hq (148, false) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (112, true) (by simp)
            · exact hq (133, false) (by simp)
            · exact hq (139, false) (by simp)
            · exact e121_0
            · exact e145_1
            · exact e151_2
            · exact e157_3
          | false =>
            cases e163_4 : c 163 with
            | true =>
              refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (120, true) (by simp)
              · exact hq (122, false) (by simp)
              · exact hq (128, false) (by simp)
              · exact hq (108, false) (by simp)
              · exact hq (106, false) (by simp)
              · exact hq (136, false) (by simp)
              · exact hq (116, false) (by simp)
              · exact hq (94, false) (by simp)
              · exact hq (142, false) (by simp)
              · exact hq (148, false) (by simp)
              · exact hq (118, false) (by simp)
              · exact hq (124, false) (by simp)
              · exact hq (112, true) (by simp)
              · exact hq (133, false) (by simp)
              · exact hq (139, false) (by simp)
              · exact e121_0
              · exact e145_1
              · exact e151_2
              · exact e157_3
              · exact e163_4
            | false =>
              cases e166_5 : c 166 with
              | true =>
                refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hq (120, true) (by simp)
                · exact hq (122, false) (by simp)
                · exact hq (128, false) (by simp)
                · exact hq (108, false) (by simp)
                · exact hq (106, false) (by simp)
                · exact hq (136, false) (by simp)
                · exact hq (116, false) (by simp)
                · exact hq (94, false) (by simp)
                · exact hq (142, false) (by simp)
                · exact hq (148, false) (by simp)
                · exact hq (118, false) (by simp)
                · exact hq (124, false) (by simp)
                · exact hq (112, true) (by simp)
                · exact hq (133, false) (by simp)
                · exact hq (139, false) (by simp)
                · exact e121_0
                · exact e145_1
                · exact e151_2
                · exact e157_3
                · exact e163_4
                · exact e166_5
              | false =>
                cases e169_6 : c 169 with
                | true =>
                  refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,true)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hq (120, true) (by simp)
                  · exact hq (122, false) (by simp)
                  · exact hq (128, false) (by simp)
                  · exact hq (108, false) (by simp)
                  · exact hq (106, false) (by simp)
                  · exact hq (136, false) (by simp)
                  · exact hq (116, false) (by simp)
                  · exact hq (94, false) (by simp)
                  · exact hq (142, false) (by simp)
                  · exact hq (148, false) (by simp)
                  · exact hq (118, false) (by simp)
                  · exact hq (124, false) (by simp)
                  · exact hq (112, true) (by simp)
                  · exact hq (133, false) (by simp)
                  · exact hq (139, false) (by simp)
                  · exact e121_0
                  · exact e145_1
                  · exact e151_2
                  · exact e157_3
                  · exact e163_4
                  · exact e166_5
                  · exact e169_6
                | false =>
                  cases e172_7 : c 172 with
                  | true =>
                    refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,true)], by simp, ?_⟩
                    intro q hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hq (120, true) (by simp)
                    · exact hq (122, false) (by simp)
                    · exact hq (128, false) (by simp)
                    · exact hq (108, false) (by simp)
                    · exact hq (106, false) (by simp)
                    · exact hq (136, false) (by simp)
                    · exact hq (116, false) (by simp)
                    · exact hq (94, false) (by simp)
                    · exact hq (142, false) (by simp)
                    · exact hq (148, false) (by simp)
                    · exact hq (118, false) (by simp)
                    · exact hq (124, false) (by simp)
                    · exact hq (112, true) (by simp)
                    · exact hq (133, false) (by simp)
                    · exact hq (139, false) (by simp)
                    · exact e121_0
                    · exact e145_1
                    · exact e151_2
                    · exact e157_3
                    · exact e163_4
                    · exact e166_5
                    · exact e169_6
                    · exact e172_7
                  | false =>
                    cases e175_8 : c 175 with
                    | true =>
                      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,true)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact hq (120, true) (by simp)
                      · exact hq (122, false) (by simp)
                      · exact hq (128, false) (by simp)
                      · exact hq (108, false) (by simp)
                      · exact hq (106, false) (by simp)
                      · exact hq (136, false) (by simp)
                      · exact hq (116, false) (by simp)
                      · exact hq (94, false) (by simp)
                      · exact hq (142, false) (by simp)
                      · exact hq (148, false) (by simp)
                      · exact hq (118, false) (by simp)
                      · exact hq (124, false) (by simp)
                      · exact hq (112, true) (by simp)
                      · exact hq (133, false) (by simp)
                      · exact hq (139, false) (by simp)
                      · exact e121_0
                      · exact e145_1
                      · exact e151_2
                      · exact e157_3
                      · exact e163_4
                      · exact e166_5
                      · exact e169_6
                      · exact e172_7
                      · exact e175_8
                    | false =>
                      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,false)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact hq (120, true) (by simp)
                      · exact hq (122, false) (by simp)
                      · exact hq (128, false) (by simp)
                      · exact hq (108, false) (by simp)
                      · exact hq (106, false) (by simp)
                      · exact hq (136, false) (by simp)
                      · exact hq (116, false) (by simp)
                      · exact hq (94, false) (by simp)
                      · exact hq (142, false) (by simp)
                      · exact hq (148, false) (by simp)
                      · exact hq (118, false) (by simp)
                      · exact hq (124, false) (by simp)
                      · exact hq (112, true) (by simp)
                      · exact hq (133, false) (by simp)
                      · exact hq (139, false) (by simp)
                      · exact e121_0
                      · exact e145_1
                      · exact e151_2
                      · exact e157_3
                      · exact e163_4
                      · exact e166_5
                      · exact e169_6
                      · exact e172_7
                      · exact e175_8
  ·
    cases e88_0 : c 88 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (116, false) (by simp)
      · exact hq (94, false) (by simp)
      · exact hq (142, false) (by simp)
      · exact hq (148, false) (by simp)
      · exact hq (118, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (121, false) (by simp)
      · exact hq (109, false) (by simp)
      · exact hq (133, true) (by simp)
      · exact e88_0
    | false =>
      cases e82_1 : c 82 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, false) (by simp)
        · exact hq (116, false) (by simp)
        · exact hq (94, false) (by simp)
        · exact hq (142, false) (by simp)
        · exact hq (148, false) (by simp)
        · exact hq (118, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact hq (112, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (109, false) (by simp)
        · exact hq (133, true) (by simp)
        · exact e88_0
        · exact e82_1
      | false =>
        cases e154_2 : c 154 with
        | true =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, false) (by simp)
          · exact hq (116, false) (by simp)
          · exact hq (94, false) (by simp)
          · exact hq (142, false) (by simp)
          · exact hq (148, false) (by simp)
          · exact hq (118, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact hq (112, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (109, false) (by simp)
          · exact hq (133, true) (by simp)
          · exact e88_0
          · exact e82_1
          · exact e154_2
        | false =>
          cases e76_3 : c 76 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, false) (by simp)
            · exact hq (116, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (142, false) (by simp)
            · exact hq (148, false) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (112, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (109, false) (by simp)
            · exact hq (133, true) (by simp)
            · exact e88_0
            · exact e82_1
            · exact e154_2
            · exact e76_3
          | false =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, false) (by simp)
            · exact hq (116, false) (by simp)
            · exact hq (94, false) (by simp)
            · exact hq (142, false) (by simp)
            · exact hq (148, false) (by simp)
            · exact hq (118, false) (by simp)
            · exact hq (124, false) (by simp)
            · exact hq (112, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (109, false) (by simp)
            · exact hq (133, true) (by simp)
            · exact e88_0
            · exact e82_1
            · exact e154_2
            · exact e76_3

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
