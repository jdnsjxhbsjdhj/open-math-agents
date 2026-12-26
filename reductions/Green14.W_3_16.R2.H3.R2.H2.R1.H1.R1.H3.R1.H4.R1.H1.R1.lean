import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 4 groups of cubes of a complete refutation tree (6475437 leaves). -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

/-- Part 1: the board also extends one of the listed colourings of some cells. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(122,true)],
        [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed colourings of some cells. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,false)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 3: the board also extends one of the listed colourings of some cells. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(122,false),(128,false),(108,true),(136,false)],
        [(120,true),(122,false),(128,false),(108,false),(106,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,false)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 4: the board also extends one of the listed colourings of some cells. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(120,true),(122,false),(128,true)],
        [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,true)],
        [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,true)],
        [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(120, true), (122, true)], [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, false), (82, false)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, false), (128, false), (108, true), (136, true), (142, false)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, false), (133, false)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, false), (148, false)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, false), (128, false), (108, true), (136, false)], [(120, true), (122, false), (128, false), (108, false), (106, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, false), (103, false)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, true)]] : List (List (ℕ × Bool))) ++
        ([[(120, true), (122, false), (128, true)], [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, true)], [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, false), (82, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, false), (133, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, false), (103, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, true)], [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, false), (148, true)]] : List (List (ℕ × Bool))) →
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
  · have e120 : c 120 = true := hq (120, true) (by decide)
    cases e122 : c 122 with
    | true =>
      exact go [(120, true), (122, true)] (by decide) (by simp [e120, e122])
    | false =>
      cases e128 : c 128 with
      | true =>
        exact go [(120, true), (122, false), (128, true)] (by decide) (by simp [e120, e122, e128])
      | false =>
        cases e108 : c 108 with
        | true =>
          cases e136 : c 136 with
          | true =>
            cases e142 : c 142 with
            | true =>
              cases e90 : c 90 with
              | true =>
                exact go [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, true)] (by decide) (by simp [e120, e122, e128, e108, e136, e142, e90])
              | false =>
                cases e82 : c 82 with
                | true =>
                  exact go [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, false), (82, true)] (by decide) (by simp [e120, e122, e128, e108, e136, e142, e90, e82])
                | false =>
                  exact go [(120, true), (122, false), (128, false), (108, true), (136, true), (142, true), (90, false), (82, false)] (by decide) (by simp [e120, e122, e128, e108, e136, e142, e90, e82])
            | false =>
              exact go [(120, true), (122, false), (128, false), (108, true), (136, true), (142, false)] (by decide) (by simp [e120, e122, e128, e108, e136, e142])
          | false =>
            exact go [(120, true), (122, false), (128, false), (108, true), (136, false)] (by decide) (by simp [e120, e122, e128, e108, e136])
        | false =>
          cases e106 : c 106 with
          | true =>
            exact go [(120, true), (122, false), (128, false), (108, false), (106, true)] (by decide) (by simp [e120, e122, e128, e108, e106])
          | false =>
            cases e136 : c 136 with
            | true =>
              exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136])
            | false =>
              cases e116 : c 116 with
              | true =>
                cases e109 : c 109 with
                | true =>
                  cases e125 : c 125 with
                  | true =>
                    exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e125])
                  | false =>
                    cases e129 : c 129 with
                    | true =>
                      exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e125, e129])
                    | false =>
                      cases e132 : c 132 with
                      | true =>
                        exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e125, e129, e132])
                      | false =>
                        cases e133 : c 133 with
                        | true =>
                          exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, false), (133, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e125, e129, e132, e133])
                        | false =>
                          exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, true), (125, false), (129, false), (132, false), (133, false)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e125, e129, e132, e133])
                | false =>
                  cases e121 : c 121 with
                  | true =>
                    exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e121])
                  | false =>
                    cases e133 : c 133 with
                    | true =>
                      exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e121, e133])
                    | false =>
                      cases e103 : c 103 with
                      | true =>
                        exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, false), (103, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e121, e133, e103])
                      | false =>
                        exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, true), (109, false), (121, false), (133, false), (103, false)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e109, e121, e133, e103])
              | false =>
                cases e94 : c 94 with
                | true =>
                  exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e94])
                | false =>
                  cases e142 : c 142 with
                  | true =>
                    exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e94, e142])
                  | false =>
                    cases e148 : c 148 with
                    | true =>
                      exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, false), (148, true)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e94, e142, e148])
                    | false =>
                      exact go [(120, true), (122, false), (128, false), (108, false), (106, false), (136, false), (116, false), (94, false), (142, false), (148, false)] (by decide) (by simp [e120, e122, e128, e108, e106, e136, e116, e94, e142, e148])

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
