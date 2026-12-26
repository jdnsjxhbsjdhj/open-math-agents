import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Split of `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3` into 4 balanced sub-cases
by refining cube 2 along cells `131`, `132`, `115`, and `118`. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-- Sub-case H1: the board extends one of the listed refined cubes. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,false)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Sub-case H2: the board extends one of the listed refined cubes. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,true),(115,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Sub-case H3: the board extends one of the listed refined cubes. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,true),(115,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,false),(118,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False
/-- Sub-case H4: the board extends one of the listed refined cubes. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,false),(118,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb b0 b1 b2 b3 b4 hF
  rcases hF with ⟨F, hFmem, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · exact h1 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,false)], by simp, hq⟩
  · cases e131 : c 131 with
    | true =>
      cases e115 : c 115 with
      | true =>
        refine h3 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,true),(115,true)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (111, true) (by simp)
        · exact hq (120, false) (by simp)
        · exact hq (117, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (129, false) (by simp)
        · exact e131
        · exact e115
      | false =>
        refine h2 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,true),(115,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (111, true) (by simp)
        · exact hq (120, false) (by simp)
        · exact hq (117, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (129, false) (by simp)
        · exact e131
        · exact e115
    | false =>
      cases e132 : c 132 with
      | true =>
        cases e115 : c 115 with
        | true =>
          refine h3 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,true)], by simp, ?_⟩
          intro q hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq (111, true) (by simp)
          · exact hq (120, false) (by simp)
          · exact hq (117, true) (by simp)
          · exact hq (133, false) (by simp)
          · exact hq (121, false) (by simp)
          · exact hq (130, false) (by simp)
          · exact hq (128, false) (by simp)
          · exact hq (122, false) (by simp)
          · exact hq (129, false) (by simp)
          · exact e131
          · exact e132
          · exact e115
        | false =>
          cases e118 : c 118 with
          | true =>
            refine h3 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,false),(118,true)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (111, true) (by simp)
            · exact hq (120, false) (by simp)
            · exact hq (117, true) (by simp)
            · exact hq (133, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (130, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (129, false) (by simp)
            · exact e131
            · exact e132
            · exact e115
            · exact e118
          | false =>
            refine h4 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,true),(115,false),(118,false)], by simp, ?_⟩
            intro q hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hq (111, true) (by simp)
            · exact hq (120, false) (by simp)
            · exact hq (117, true) (by simp)
            · exact hq (133, false) (by simp)
            · exact hq (121, false) (by simp)
            · exact hq (130, false) (by simp)
            · exact hq (128, false) (by simp)
            · exact hq (122, false) (by simp)
            · exact hq (129, false) (by simp)
            · exact e131
            · exact e132
            · exact e115
            · exact e118
      | false =>
        refine h1 c hr hb b0 b1 b2 b3 b4 ⟨[(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false),(131,false),(132,false)], by simp, ?_⟩
        intro q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (111, true) (by simp)
        · exact hq (120, false) (by simp)
        · exact hq (117, true) (by simp)
        · exact hq (133, false) (by simp)
        · exact hq (121, false) (by simp)
        · exact hq (130, false) (by simp)
        · exact hq (128, false) (by simp)
        · exact hq (122, false) (by simp)
        · exact hq (129, false) (by simp)
        · exact e131
        · exact e132

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
