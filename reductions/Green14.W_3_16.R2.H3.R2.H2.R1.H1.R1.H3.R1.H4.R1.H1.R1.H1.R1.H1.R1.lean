import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,false),(103,true),(136,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true),(148,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,true),(136,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,true),(148,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    cases e148_0 : c 148 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,true),(148,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, true) (by simp)
      · exact e148_0
    | false =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,true),(148,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, true) (by simp)
      · exact e148_0
  ·
    cases e136_0 : c 136 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,true),(136,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (103, true) (by simp)
      · exact e136_0
    | false =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,true),(136,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (103, true) (by simp)
      · exact e136_0
  ·
    cases e94_0 : c 94 with
    | true =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (136, true) (by simp)
      · exact hq (103, true) (by simp)
      · exact hq (92, false) (by simp)
      · exact hq (88, false) (by simp)
      · exact e94_0
    | false =>
      cases e90_1 : c 90 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (136, true) (by simp)
        · exact hq (103, true) (by simp)
        · exact hq (92, false) (by simp)
        · exact hq (88, false) (by simp)
        · exact e94_0
        · exact e90_1
      | false =>
        cases e98_2 : c 98 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, false) (by simp)
          · exact hq (136, true) (by simp)
          · exact hq (103, true) (by simp)
          · exact hq (92, false) (by simp)
          · exact hq (88, false) (by simp)
          · exact e94_0
          · exact e90_1
          · exact e98_2
        | false =>
          cases e102_3 : c 102 with
          | true =>
            refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (103, true) (by simp)
            · exact hq (92, false) (by simp)
            · exact hq (88, false) (by simp)
            · exact e94_0
            · exact e90_1
            · exact e98_2
            · exact e102_3
          | false =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, false) (by simp)
            · exact hq (136, true) (by simp)
            · exact hq (103, true) (by simp)
            · exact hq (92, false) (by simp)
            · exact hq (88, false) (by simp)
            · exact e94_0
            · exact e90_1
            · exact e98_2
            · exact e102_3
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,true)], by simp, hq⟩
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,false)], by simp, hq⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
