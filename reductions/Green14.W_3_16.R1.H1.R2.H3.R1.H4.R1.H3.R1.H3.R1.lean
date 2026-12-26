import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of one central word into 2 groups of cubes of a complete refutation tree (177243 leaves). -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1

/-- Part 1: the board also extends one of the listed partial colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(132,true)],
        [(132,false),(148,false),(156,false),(100,false),(116,false),(164,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

/-- Part 2: the board also extends one of the listed partial colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(3, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) →
      (∃ F ∈ ([
        [(132,false),(148,true)],
        [(132,false),(148,false),(156,true)],
        [(132,false),(148,false),(156,false),(100,true)],
        [(132,false),(148,false),(156,false),(100,false),(116,true)],
        [(132,false),(148,false),(156,false),(100,false),(116,false),(164,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 c c0 c1 hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have go : ∀ F : List (ℕ × Bool), F ∈ ([[(132, true)], [(132, false), (148, false), (156, false), (100, false), (116, false), (164, false)]] : List (List (ℕ × Bool))) ++
        ([[(132, false), (148, true)], [(132, false), (148, false), (156, true)], [(132, false), (148, false), (156, false), (100, true)], [(132, false), (148, false), (156, false), (100, false), (116, true)], [(132, false), (148, false), (156, false), (100, false), (116, false), (164, true)]] : List (List (ℕ × Bool))) →
      (∀ q ∈ F, c q.1 = q.2) → False := by
    intro F hF hq
    simp only [List.mem_append] at hF
    rcases hF with hF | hF
    · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
    · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp ⟨F, hF, hq⟩
  cases e132 : c 132 with
  | true =>
    exact go [(132, true)] (by decide) (by simp [e132])
  | false =>
    cases e148 : c 148 with
    | true =>
      exact go [(132, false), (148, true)] (by decide) (by simp [e132, e148])
    | false =>
      cases e156 : c 156 with
      | true =>
        exact go [(132, false), (148, false), (156, true)] (by decide) (by simp [e132, e148, e156])
      | false =>
        cases e100 : c 100 with
        | true =>
          exact go [(132, false), (148, false), (156, false), (100, true)] (by decide) (by simp [e132, e148, e156, e100])
        | false =>
          cases e116 : c 116 with
          | true =>
            exact go [(132, false), (148, false), (156, false), (100, false), (116, true)] (by decide) (by simp [e132, e148, e156, e100, e116])
          | false =>
            cases e164 : c 164 with
            | true =>
              exact go [(132, false), (148, false), (156, false), (100, false), (116, false), (164, true)] (by decide) (by simp [e132, e148, e156, e100, e116, e164])
            | false =>
              exact go [(132, false), (148, false), (156, false), (100, false), (116, false), (164, false)] (by decide) (by simp [e132, e148, e156, e100, e116, e164])

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1
