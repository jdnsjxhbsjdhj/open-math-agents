import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! Balanced 3-way split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1` into refined cubes for compacted `rejectFast` verification. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 111 = false → c 126 = false → c 127 = false →
    (∃ F ∈ ([
      [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,false)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,true)],
      [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 c hr hb h110 h111 h126 h127 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    cases e142_0 : c 142 with
    | true =>
      refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,true)], by simp, ?_⟩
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
      · exact hq (133, false) (by simp)
      · exact hq (129, true) (by simp)
      · exact e142_0
    | false =>
      refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,false)], by simp, ?_⟩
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
      · exact hq (133, false) (by simp)
      · exact hq (129, true) (by simp)
      · exact e142_0
  ·
    exact h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,false)], by simp, hq⟩
  ·
    exact h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,true)], by simp, hq⟩
  ·
    cases e91_0 : c 91 with
    | true =>
      refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,true)], by simp, ?_⟩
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
      · exact hq (94, true) (by simp)
      · exact hq (131, false) (by simp)
      · exact hq (121, false) (by simp)
      · exact hq (141, false) (by simp)
      · exact hq (101, false) (by simp)
      · exact hq (96, false) (by simp)
      · exact e91_0
    | false =>
      cases e151_1 : c 151 with
      | true =>
        cases e81_2 : c 81 with
        | true =>
          refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,true)], by simp, ?_⟩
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
          · exact hq (94, true) (by simp)
          · exact hq (131, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (141, false) (by simp)
          · exact hq (101, false) (by simp)
          · exact hq (96, false) (by simp)
          · exact e91_0
          · exact e151_1
          · exact e81_2
        | false =>
          cases e86_3 : c 86 with
          | true =>
            refine h3 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,true)], by simp, ?_⟩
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
            · exact hq (94, true) (by simp)
            · exact hq (131, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (141, false) (by simp)
            · exact hq (101, false) (by simp)
            · exact hq (96, false) (by simp)
            · exact e91_0
            · exact e151_1
            · exact e81_2
            · exact e86_3
          | false =>
            refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,false)], by simp, ?_⟩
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
            · exact hq (94, true) (by simp)
            · exact hq (131, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (141, false) (by simp)
            · exact hq (101, false) (by simp)
            · exact hq (96, false) (by simp)
            · exact e91_0
            · exact e151_1
            · exact e81_2
            · exact e86_3
      | false =>
        cases e156_2 : c 156 with
        | true =>
          refine h1 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,true)], by simp, ?_⟩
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
          · exact hq (94, true) (by simp)
          · exact hq (131, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (141, false) (by simp)
          · exact hq (101, false) (by simp)
          · exact hq (96, false) (by simp)
          · exact e91_0
          · exact e151_1
          · exact e156_2
        | false =>
          refine h2 c hr hb h110 h111 h126 h127 ⟨[(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,false)], by simp, ?_⟩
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
          · exact hq (94, true) (by simp)
          · exact hq (131, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (141, false) (by simp)
          · exact hq (101, false) (by simp)
          · exact hq (96, false) (by simp)
          · exact e91_0
          · exact e151_1
          · exact e156_2

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
