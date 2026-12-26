import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,false)],
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,true)],
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,true)],
      [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    cases e134_0 : c 134 with
    | true =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, true) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (124, true) (by simp)
      · exact e134_0
    | false =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,false)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, true) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (124, true) (by simp)
      · exact e134_0
  ·
    cases e118_0 : c 118 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, true) (by simp)
      · exact hq (136, false) (by simp)
      · exact hq (124, false) (by simp)
      · exact e118_0
    | false =>
      cases e121_1 : c 121 with
      | true =>
        refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, true) (by simp)
        · exact hq (136, false) (by simp)
        · exact hq (124, false) (by simp)
        · exact e118_0
        · exact e121_1
      | false =>
        cases e133_2 : c 133 with
        | true =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, true) (by simp)
          · exact hq (136, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact e118_0
          · exact e121_1
          · exact e133_2
        | false =>
          refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,false)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, true) (by simp)
          · exact hq (136, false) (by simp)
          · exact hq (124, false) (by simp)
          · exact e118_0
          · exact e121_1
          · exact e133_2
  ·
    cases e117_0 : c 117 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,true)], by simp, ?_⟩
      intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq (120, true) (by simp)
      · exact hq (122, false) (by simp)
      · exact hq (128, false) (by simp)
      · exact hq (108, false) (by simp)
      · exact hq (106, true) (by simp)
      · exact hq (132, false) (by simp)
      · exact hq (131, false) (by simp)
      · exact hq (133, true) (by simp)
      · exact e117_0
    | false =>
      cases e137_1 : c 137 with
      | true =>
        refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (120, true) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (108, false) (by simp)
        · exact hq (106, true) (by simp)
        · exact hq (132, false) (by simp)
        · exact hq (131, false) (by simp)
        · exact hq (133, true) (by simp)
        · exact e117_0
        · exact e137_1
      | false =>
        cases e112_2 : c 112 with
        | true =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (120, true) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (108, false) (by simp)
          · exact hq (106, true) (by simp)
          · exact hq (132, false) (by simp)
          · exact hq (131, false) (by simp)
          · exact hq (133, true) (by simp)
          · exact e117_0
          · exact e137_1
          · exact e112_2
        | false =>
          cases e97_3 : c 97 with
          | true =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, true) (by simp)
            · exact hq (132, false) (by simp)
            · exact hq (131, false) (by simp)
            · exact hq (133, true) (by simp)
            · exact e117_0
            · exact e137_1
            · exact e112_2
            · exact e97_3
          | false =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (120, true) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (108, false) (by simp)
            · exact hq (106, true) (by simp)
            · exact hq (132, false) (by simp)
            · exact hq (131, false) (by simp)
            · exact hq (133, true) (by simp)
            · exact e117_0
            · exact e137_1
            · exact e112_2
            · exact e97_3
  ·
    exact h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,true)], by simp, hq⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
