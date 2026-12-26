import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 2-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,false)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,true)],
      [(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,true)], by simp, hq⟩
  ·
    cases e136_0 : c 136 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (109, true) (by simp)
      · exact e136_0
    | false =>
      cases e101_1 : c 101 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, true) (by simp)
        · exact hq (112, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (109, true) (by simp)
        · exact e136_0
        · exact e101_1
      | false =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, true) (by simp)
        · exact hq (112, false) (by simp)
        · exact hq (106, false) (by simp)
        · exact hq (103, false) (by simp)
        · exact hq (109, true) (by simp)
        · exact e136_0
        · exact e101_1
  ·
    cases e133_0 : c 133 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (109, false) (by simp)
      · exact e133_0
    | false =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, true) (by simp)
      · exact hq (112, false) (by simp)
      · exact hq (106, false) (by simp)
      · exact hq (103, false) (by simp)
      · exact hq (109, false) (by simp)
      · exact e133_0
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,true)], by simp, hq⟩
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,true)], by simp, hq⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
