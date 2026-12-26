import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (3449854 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,false),(114,true),(124,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,false),(151,false),(136,true),(135,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,false),(151,false),(136,false),(131,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,false),(115,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,false),(151,false),(136,false),(131,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,true),(144,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,false),(123,false),(122,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,true),(97,false),(115,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,false),(151,false),(136,true),(135,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,true),(144,true),(100,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,true),(97,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,true),(97,false),(115,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,true),(96,false),(151,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,true),(130,false),(115,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,true),(144,true),(100,false)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,false),(123,true)],
        [(120,false),(116,false),(114,true),(124,false),(128,false),(132,false),(130,false),(125,false),(123,false),(122,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (116, false), (114, true), (124, true)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, false)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, false)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, true)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, false)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, false)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, true)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, true)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, true)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, true)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, true)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, true)], [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, false)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, false)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, true)], [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with ((hF | hF) | hF) | hF
    · exact h1 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h3 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h4 c hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have e120 : c 120 = false := hq (120, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    cases e124 : c 124 with
    | true =>
      exact go [(120, false), (116, false), (114, true), (124, true)] (by decide) (by simp [e120, e116, e114, e124])
    | false =>
      cases e128 : c 128 with
      | true =>
        cases e130 : c 130 with
        | true =>
          cases e96 : c 96 with
          | true =>
            cases e97 : c 97 with
            | true =>
              exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e97])
            | false =>
              cases e115 : c 115 with
              | true =>
                exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e97, e115])
              | false =>
                exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, true), (97, false), (115, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e97, e115])
          | false =>
            cases e151 : c 151 with
            | true =>
              exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e151])
            | false =>
              cases e136 : c 136 with
              | true =>
                cases e135 : c 135 with
                | true =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e151, e136, e135])
                | false =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, true), (135, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e151, e136, e135])
              | false =>
                cases e131 : c 131 with
                | true =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e151, e136, e131])
                | false =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, true), (96, false), (151, false), (136, false), (131, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e96, e151, e136, e131])
        | false =>
          cases e115 : c 115 with
          | true =>
            exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e115])
          | false =>
            exact go [(120, false), (116, false), (114, true), (124, false), (128, true), (130, false), (115, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e130, e115])
      | false =>
        cases e132 : c 132 with
        | true =>
          exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e132])
        | false =>
          cases e130 : c 130 with
          | true =>
            exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130])
          | false =>
            cases e125 : c 125 with
            | true =>
              cases e144 : c 144 with
              | true =>
                cases e100 : c 100 with
                | true =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e144, e100])
                | false =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, true), (100, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e144, e100])
              | false =>
                exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, true), (144, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e144])
            | false =>
              cases e123 : c 123 with
              | true =>
                exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e123])
              | false =>
                cases e122 : c 122 with
                | true =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, true)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e123, e122])
                | false =>
                  exact go [(120, false), (116, false), (114, true), (124, false), (128, false), (132, false), (130, false), (125, false), (123, false), (122, false)] (by decide) (by simp [e120, e116, e114, e124, e128, e132, e130, e125, e123, e122])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
