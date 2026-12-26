import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Balanced 4-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H4: the board extends one of the listed refined cubes. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  rcases hFmem with rfl | rfl | rfl
  ·
    cases e112_0 : c 112 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact e112_0
    | false =>
      cases e106_1 : c 106 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, true) (by simp)
        · exact e112_0
        · exact e106_1
      | false =>
        cases e103_2 : c 103 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, true) (by simp)
          · exact e112_0
          · exact e106_1
          · exact e103_2
        | false =>
          cases e109_3 : c 109 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, true) (by simp)
            · exact e112_0
            · exact e106_1
            · exact e103_2
            · exact e109_3
          | false =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, true) (by simp)
            · exact e112_0
            · exact e106_1
            · exact e103_2
            · exact e109_3
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)], by simp, hq⟩
  ·
    cases e103_0 : c 103 with
    | true =>
      cases e92_1 : c 92 with
      | true =>
        refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact e103_0
        · exact e92_1
      | false =>
        cases e88_2 : c 88 with
        | true =>
          refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, true) (by simp)
          · exact e103_0
          · exact e92_1
          · exact e88_2
        | false =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, true) (by simp)
          · exact e103_0
          · exact e92_1
          · exact e88_2
    | false =>
      cases e124_1 : c 124 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact e103_0
        · exact e124_1
      | false =>
        cases e94_2 : c 94 with
        | true =>
          cases e138_3 : c 138 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact e103_0
            · exact e124_1
            · exact e94_2
            · exact e138_3
          | false =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact e103_0
            · exact e124_1
            · exact e94_2
            · exact e138_3
        | false =>
          cases e88_3 : c 88 with
          | true =>
            refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact e103_0
            · exact e124_1
            · exact e94_2
            · exact e88_3
          | false =>
            cases e118_4 : c 118 with
            | true =>
              refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true)], by simp, ?_⟩
              intro q hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hq (120, true) (by simp)
              · exact hq (122, false) (by simp)
              · exact hq (128, false) (by simp)
              · exact hq (108, false) (by simp)
              · exact hq (106, false) (by simp)
              · exact hq (136, true) (by simp)
              · exact e103_0
              · exact e124_1
              · exact e94_2
              · exact e88_3
              · exact e118_4
            | false =>
              cases e121_5 : c 121 with
              | true =>
                refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,true)], by simp, ?_⟩
                intro q hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hq (120, true) (by simp)
                · exact hq (122, false) (by simp)
                · exact hq (128, false) (by simp)
                · exact hq (108, false) (by simp)
                · exact hq (106, false) (by simp)
                · exact hq (136, true) (by simp)
                · exact e103_0
                · exact e124_1
                · exact e94_2
                · exact e88_3
                · exact e118_4
                · exact e121_5
              | false =>
                cases e109_6 : c 109 with
                | true =>
                  refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true)], by simp, ?_⟩
                  intro q hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hq (120, true) (by simp)
                  · exact hq (122, false) (by simp)
                  · exact hq (128, false) (by simp)
                  · exact hq (108, false) (by simp)
                  · exact hq (106, false) (by simp)
                  · exact hq (136, true) (by simp)
                  · exact e103_0
                  · exact e124_1
                  · exact e94_2
                  · exact e88_3
                  · exact e118_4
                  · exact e121_5
                  · exact e109_6
                | false =>
                  cases e112_7 : c 112 with
                  | true =>
                    refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true)], by simp, ?_⟩
                    intro q hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hq (120, true) (by simp)
                    · exact hq (122, false) (by simp)
                    · exact hq (128, false) (by simp)
                    · exact hq (108, false) (by simp)
                    · exact hq (106, false) (by simp)
                    · exact hq (136, true) (by simp)
                    · exact e103_0
                    · exact e124_1
                    · exact e94_2
                    · exact e88_3
                    · exact e118_4
                    · exact e121_5
                    · exact e109_6
                    · exact e112_7
                  | false =>
                    cases e97_8 : c 97 with
                    | true =>
                      refine h4 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact hq (120, true) (by simp)
                      · exact hq (122, false) (by simp)
                      · exact hq (128, false) (by simp)
                      · exact hq (108, false) (by simp)
                      · exact hq (106, false) (by simp)
                      · exact hq (136, true) (by simp)
                      · exact e103_0
                      · exact e124_1
                      · exact e94_2
                      · exact e88_3
                      · exact e118_4
                      · exact e121_5
                      · exact e109_6
                      · exact e112_7
                      · exact e97_8
                    | false =>
                      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,false)], by simp, ?_⟩
                      intro q hm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact hq (120, true) (by simp)
                      · exact hq (122, false) (by simp)
                      · exact hq (128, false) (by simp)
                      · exact hq (108, false) (by simp)
                      · exact hq (106, false) (by simp)
                      · exact hq (136, true) (by simp)
                      · exact e103_0
                      · exact e124_1
                      · exact e94_2
                      · exact e88_3
                      · exact e118_4
                      · exact e121_5
                      · exact e109_6
                      · exact e112_7
                      · exact e97_8

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
