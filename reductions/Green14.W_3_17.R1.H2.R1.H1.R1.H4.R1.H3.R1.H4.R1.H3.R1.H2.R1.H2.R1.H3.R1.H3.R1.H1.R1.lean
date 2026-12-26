import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 4, 139 + 4) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, false), (118, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, false), (118, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, true), (57, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, true), (57, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    cases w152 : c 152 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, and_self]⟩ hs ha
    | false =>
      cases w116 : c 116 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, and_self]⟩ hs ha
      | false =>
        cases w156 : c 156 with
        | true =>
          cases w112 : c 112 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w112, and_self]⟩ hs ha
          | false =>
            cases w118 : c 118 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w112, w118, and_self]⟩ hs ha
            | false =>
              exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, true), (112, false), (118, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w112, w118, and_self]⟩ hs ha
        | false =>
          cases w111 : c 111 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, and_self]⟩ hs ha
          | false =>
            cases w147 : c 147 with
            | true =>
              exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, and_self]⟩ hs ha
            | false =>
              cases w174 : c 174 with
              | true =>
                exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, and_self]⟩ hs ha
              | false =>
                cases w183 : c 183 with
                | true =>
                  exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, and_self]⟩ hs ha
                | false =>
                  cases w102 : c 102 with
                  | true =>
                    exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, and_self]⟩ hs ha
                  | false =>
                    cases w93 : c 93 with
                    | true =>
                      exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, and_self]⟩ hs ha
                    | false =>
                      cases w84 : c 84 with
                      | true =>
                        exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, and_self]⟩ hs ha
                      | false =>
                        cases w75 : c 75 with
                        | true =>
                          exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, w75, and_self]⟩ hs ha
                        | false =>
                          cases w192 : c 192 with
                          | true =>
                            exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, w75, w192, and_self]⟩ hs ha
                          | false =>
                            cases w201 : c 201 with
                            | true =>
                              cases w57 : c 57 with
                              | true =>
                                exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, true), (57, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, w75, w192, w201, w57, and_self]⟩ hs ha
                              | false =>
                                exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, true), (57, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, w75, w192, w201, w57, and_self]⟩ hs ha
                            | false =>
                              exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w152, w116, w156, w111, w147, w174, w183, w102, w93, w84, w75, w192, w201, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w155 : c 155 = true := hq (155, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w155, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w155 : c 155 = false := hq (155, false) (by decide)
    have w167 : c 167 = true := hq (167, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w155, w167, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
