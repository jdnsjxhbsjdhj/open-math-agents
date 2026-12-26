import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (4921098 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,false),(135,true),(142,false),(117,false)],
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,false),(135,false)],
        [(120,false),(116,true),(114,false),(108,true),(130,false)],
        [(120,false),(116,true),(114,false),(108,false),(132,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,true),(129,false)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,false),(117,true),(144,true),(133,false)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,false),(117,false),(123,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,true)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,false),(117,true),(144,true),(133,true)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,false),(117,false),(123,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,false),(116,true),(114,true)],
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,true),(129,true)],
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,false),(135,true),(142,true)],
        [(120,false),(116,true),(114,false),(108,true),(130,true),(132,false),(135,true),(142,false),(117,true)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,true)],
        [(120,false),(116,true),(114,false),(108,false),(132,false),(102,false),(138,false),(117,true),(144,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, false)], [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, false)], [(120, false), (116, true), (114, false), (108, true), (130, false)], [(120, false), (116, true), (114, false), (108, false), (132, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, false)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, false)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, true)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, true)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, false), (116, true), (114, true)], [(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, true)], [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, true)], [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, true)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, true)], [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, false)]] : List (List (ℕ × Bool))) →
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
    have e116 : c 116 = true := hq (116, true) (by decide)
    cases e114 : c 114 with
    | true =>
      exact go [(120, false), (116, true), (114, true)] (by decide) (by simp [e120, e116, e114])
    | false =>
      cases e108 : c 108 with
      | true =>
        cases e130 : c 130 with
        | true =>
          cases e132 : c 132 with
          | true =>
            cases e129 : c 129 with
            | true =>
              exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, true)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e129])
            | false =>
              exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, true), (129, false)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e129])
          | false =>
            cases e135 : c 135 with
            | true =>
              cases e142 : c 142 with
              | true =>
                exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, true)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e135, e142])
              | false =>
                cases e117 : c 117 with
                | true =>
                  exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, true)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e135, e142, e117])
                | false =>
                  exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, true), (142, false), (117, false)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e135, e142, e117])
            | false =>
              exact go [(120, false), (116, true), (114, false), (108, true), (130, true), (132, false), (135, false)] (by decide) (by simp [e120, e116, e114, e108, e130, e132, e135])
        | false =>
          exact go [(120, false), (116, true), (114, false), (108, true), (130, false)] (by decide) (by simp [e120, e116, e114, e108, e130])
      | false =>
        cases e132 : c 132 with
        | true =>
          exact go [(120, false), (116, true), (114, false), (108, false), (132, true)] (by decide) (by simp [e120, e116, e114, e108, e132])
        | false =>
          cases e102 : c 102 with
          | true =>
            exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, true)] (by decide) (by simp [e120, e116, e114, e108, e132, e102])
          | false =>
            cases e138 : c 138 with
            | true =>
              exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, true)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138])
            | false =>
              cases e117 : c 117 with
              | true =>
                cases e144 : c 144 with
                | true =>
                  cases e133 : c 133 with
                  | true =>
                    exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, true)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138, e117, e144, e133])
                  | false =>
                    exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, true), (133, false)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138, e117, e144, e133])
                | false =>
                  exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, true), (144, false)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138, e117, e144])
              | false =>
                cases e123 : c 123 with
                | true =>
                  exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, true)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138, e117, e123])
                | false =>
                  exact go [(120, false), (116, true), (114, false), (108, false), (132, false), (102, false), (138, false), (117, false), (123, false)] (by decide) (by simp [e120, e116, e114, e108, e132, e102, e138, e117, e123])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
