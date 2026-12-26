import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 7, 139 + 7) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, true), (133, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, true), (133, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, true), (133, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, true), (133, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, true), (178, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, true), (178, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = true := hq (118, true) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w154 : c 154 = true := hq (154, true) (by decide)
    cases w149 : c 149 with
    | true =>
      cases w133 : c 133 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, true), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w149, w133, and_self]⟩ hs ha
      | false =>
        exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, true), (133, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w149, w133, and_self]⟩ hs ha
    | false =>
      exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true), (149, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w149, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    cases w110 : c 110 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, and_self]⟩ hs ha
    | false =>
      cases w122 : c 122 with
      | true =>
        cases w109 : c 109 with
        | true =>
          cases w133 : c 133 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, true), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w109, w133, and_self]⟩ hs ha
          | false =>
            exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, true), (133, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w109, w133, and_self]⟩ hs ha
        | false =>
          exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, true), (109, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w109, and_self]⟩ hs ha
      | false =>
        cases w120 : c 120 with
        | true =>
          exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, and_self]⟩ hs ha
        | false =>
          cases w98 : c 98 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, and_self]⟩ hs ha
          | false =>
            cases w102 : c 102 with
            | true =>
              exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, w102, and_self]⟩ hs ha
            | false =>
              cases w94 : c 94 with
              | true =>
                cases w115 : c 115 with
                | true =>
                  cases w178 : c 178 with
                  | true =>
                    exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, true), (178, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, w102, w94, w115, w178, and_self]⟩ hs ha
                  | false =>
                    exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, true), (178, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, w102, w94, w115, w178, and_self]⟩ hs ha
                | false =>
                  exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, true), (115, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, w102, w94, w115, and_self]⟩ hs ha
              | false =>
                exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true), (110, false), (122, false), (120, false), (98, false), (102, false), (94, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w110, w122, w120, w98, w102, w94, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w166 : c 166 = true := hq (166, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w166 : c 166 = false := hq (166, false) (by decide)
    have w127 : c 127 = true := hq (127, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w135, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
