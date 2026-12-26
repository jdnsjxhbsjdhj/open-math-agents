import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Balanced 4-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: the board extends one of the listed refined cubes. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb p hp hl hrt hprev hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  have h111 : c 111 = false := hl
  have h126 : c 126 = false := hrt
  have h0 := hprev 0 (by decide)
  have h110 : c 110 = true := by simpa [show Nat.testBit 1 0 = true by decide] using h0.1
  have h127 : c 127 = false := by simpa [show Nat.testBit 1 0 = true by decide] using h0.2
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,false)], by simp, hq⟩
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)], by simp, hq⟩
  ·
    exact h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,false)], by simp, hq⟩
  ·
    cases e118_0 : c 118 with
    | true =>
      cases e132_1 : c 132 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact e118_0
        · exact e132_1
      | false =>
        cases e138_2 : c 138 with
        | true =>
          refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
          · exact e118_0
          · exact e132_1
          · exact e138_2
        | false =>
          cases e140_3 : c 140 with
          | true =>
            refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact e118_0
            · exact e132_1
            · exact e138_2
            · exact e140_3
          | false =>
            cases e144_4 : c 144 with
            | true =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e132_1
              · exact e138_2
              · exact e140_3
              · exact e144_4
            | false =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e132_1
              · exact e138_2
              · exact e140_3
              · exact e144_4
    | false =>
      cases e124_1 : c 124 with
      | true =>
        cases e146_2 : c 146 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
          · exact e118_0
          · exact e124_1
          · exact e146_2
        | false =>
          cases e156_3 : c 156 with
          | true =>
            refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact e118_0
            · exact e124_1
            · exact e146_2
            · exact e156_3
          | false =>
            cases e141_4 : c 141 with
            | true =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e124_1
              · exact e146_2
              · exact e156_3
              · exact e141_4
            | false =>
              refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e124_1
              · exact e146_2
              · exact e156_3
              · exact e141_4
      | false =>
        cases e112_2 : c 112 with
        | true =>
          cases e133_3 : c 133 with
          | true =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
            · exact e118_0
            · exact e124_1
            · exact e112_2
            · exact e133_3
          | false =>
            cases e139_4 : c 139 with
            | true =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e124_1
              · exact e112_2
              · exact e133_3
              · exact e139_4
            | false =>
              refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e124_1
              · exact e112_2
              · exact e133_3
              · exact e139_4
        | false =>
          cases e121_3 : c 121 with
          | true =>
            cases e88_4 : c 88 with
            | true =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
              · exact e118_0
              · exact e124_1
              · exact e112_2
              · exact e121_3
              · exact e88_4
            | false =>
              cases e82_5 : c 82 with
              | true =>
                refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,true)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e88_4
                · exact e82_5
              | false =>
                refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,false)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e88_4
                · exact e82_5
          | false =>
            cases e109_4 : c 109 with
            | true =>
              cases e154_5 : c 154 with
              | true =>
                refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e109_4
                · exact e154_5
              | false =>
                refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e109_4
                · exact e154_5
            | false =>
              cases e133_5 : c 133 with
              | true =>
                refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e109_4
                · exact e133_5
              | false =>
                refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false)], by simp, ?_⟩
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
                · exact e118_0
                · exact e124_1
                · exact e112_2
                · exact e121_3
                · exact e109_4
                · exact e133_5

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
