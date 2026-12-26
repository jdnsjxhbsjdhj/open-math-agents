import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Balanced 4-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,true)],
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,true)],
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,true)],
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: the board extends one of the listed refined cubes. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    cases e147_0 : c 147 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, true) (by simp)
      · exact hq (136, true) (by simp)
      · exact hq (142, false) (by simp)
      · exact e147_0
    | false =>
      cases e137_1 : c 137 with
      | true =>
        refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, true) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (142, false) (by simp)
        · exact e147_0
        · exact e137_1
      | false =>
        cases e157_2 : c 157 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, true) (by simp)
          · exact hq (136, true) (by simp)
          · exact hq (142, false) (by simp)
          · exact e147_0
          · exact e137_1
          · exact e157_2
        | false =>
          cases e117_3 : c 117 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, true) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (142, false) (by simp)
            · exact e147_0
            · exact e137_1
            · exact e157_2
            · exact e117_3
          | false =>
            cases e107_4 : c 107 with
            | true =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (120, true) (by simp)
              · exact hq (122, false) (by simp)
              · exact hq (128, false) (by simp)
              · exact hq (108, true) (by simp)
              · exact hq (136, true) (by simp)
              · exact hq (142, false) (by simp)
              · exact e147_0
              · exact e137_1
              · exact e157_2
              · exact e117_3
              · exact e107_4
            | false =>
              cases e102_5 : c 102 with
              | true =>
                refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hq (120, true) (by simp)
                · exact hq (122, false) (by simp)
                · exact hq (128, false) (by simp)
                · exact hq (108, true) (by simp)
                · exact hq (136, true) (by simp)
                · exact hq (142, false) (by simp)
                · exact e147_0
                · exact e137_1
                · exact e157_2
                · exact e117_3
                · exact e107_4
                · exact e102_5
              | false =>
                refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,false)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hq (120, true) (by simp)
                · exact hq (122, false) (by simp)
                · exact hq (128, false) (by simp)
                · exact hq (108, true) (by simp)
                · exact hq (136, true) (by simp)
                · exact hq (142, false) (by simp)
                · exact e147_0
                · exact e137_1
                · exact e157_2
                · exact e117_3
                · exact e107_4
                · exact e102_5
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)], by simp, hq⟩
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,true)], by simp, hq⟩
  ·
    cases e134_0 : c 134 with
    | true =>
      cases e156_1 : c 156 with
      | true =>
        refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,true)], by simp, ?_⟩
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
        · exact hq (118, true) (by simp)
        · exact hq (132, false) (by simp)
        · exact hq (138, false) (by simp)
        · exact hq (140, false) (by simp)
        · exact hq (144, false) (by simp)
        · exact e134_0
        · exact e156_1
      | false =>
        cases e164_2 : c 164 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,true)], by simp, ?_⟩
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
          · exact hq (118, true) (by simp)
          · exact hq (132, false) (by simp)
          · exact hq (138, false) (by simp)
          · exact hq (140, false) (by simp)
          · exact hq (144, false) (by simp)
          · exact e134_0
          · exact e156_1
          · exact e164_2
        | false =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,false)], by simp, ?_⟩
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
          · exact hq (118, true) (by simp)
          · exact hq (132, false) (by simp)
          · exact hq (138, false) (by simp)
          · exact hq (140, false) (by simp)
          · exact hq (144, false) (by simp)
          · exact e134_0
          · exact e156_1
          · exact e164_2
    | false =>
      cases e152_1 : c 152 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,true)], by simp, ?_⟩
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
        · exact hq (118, true) (by simp)
        · exact hq (132, false) (by simp)
        · exact hq (138, false) (by simp)
        · exact hq (140, false) (by simp)
        · exact hq (144, false) (by simp)
        · exact e134_0
        · exact e152_1
      | false =>
        cases e146_2 : c 146 with
        | true =>
          cases e131_3 : c 131 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,true)], by simp, ?_⟩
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
            · exact hq (118, true) (by simp)
            · exact hq (132, false) (by simp)
            · exact hq (138, false) (by simp)
            · exact hq (140, false) (by simp)
            · exact hq (144, false) (by simp)
            · exact e134_0
            · exact e152_1
            · exact e146_2
            · exact e131_3
          | false =>
            refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,false)], by simp, ?_⟩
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
            · exact hq (118, true) (by simp)
            · exact hq (132, false) (by simp)
            · exact hq (138, false) (by simp)
            · exact hq (140, false) (by simp)
            · exact hq (144, false) (by simp)
            · exact e134_0
            · exact e152_1
            · exact e146_2
            · exact e131_3
        | false =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,false)], by simp, ?_⟩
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
          · exact hq (118, true) (by simp)
          · exact hq (132, false) (by simp)
          · exact hq (138, false) (by simp)
          · exact hq (140, false) (by simp)
          · exact hq (144, false) (by simp)
          · exact e134_0
          · exact e152_1
          · exact e146_2
  ·
    cases e160_0 : c 160 with
    | true =>
      refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,true)], by simp, ?_⟩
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
      · exact hq (112, false) (by simp)
      · exact hq (121, true) (by simp)
      · exact hq (88, true) (by simp)
      · exact e160_0
    | false =>
      cases e166_1 : c 166 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,true)], by simp, ?_⟩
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
        · exact hq (121, true) (by simp)
        · exact hq (88, true) (by simp)
        · exact e160_0
        · exact e166_1
      | false =>
        cases e178_2 : c 178 with
        | true =>
          refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,true)], by simp, ?_⟩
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
          · exact hq (121, true) (by simp)
          · exact hq (88, true) (by simp)
          · exact e160_0
          · exact e166_1
          · exact e178_2
        | false =>
          cases e190_3 : c 190 with
          | true =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,true)], by simp, ?_⟩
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
            · exact hq (121, true) (by simp)
            · exact hq (88, true) (by simp)
            · exact e160_0
            · exact e166_1
            · exact e178_2
            · exact e190_3
          | false =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,false)], by simp, ?_⟩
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
            · exact hq (121, true) (by simp)
            · exact hq (88, true) (by simp)
            · exact e160_0
            · exact e166_1
            · exact e178_2
            · exact e190_3
  ·
    cases e76_0 : c 76 with
    | true =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,true)], by simp, ?_⟩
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
      · exact hq (109, true) (by simp)
      · exact hq (154, true) (by simp)
      · exact e76_0
    | false =>
      refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,false)], by simp, ?_⟩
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
      · exact hq (109, true) (by simp)
      · exact hq (154, true) (by simp)
      · exact e76_0

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
