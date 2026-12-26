import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 6, 139 + 6) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    cases w154 : c 154 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, and_self]⟩ hs ha
    | false =>
      cases w166 : c 166 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, w166, and_self]⟩ hs ha
      | false =>
        cases w160 : c 160 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, w166, w160, and_self]⟩ hs ha
        | false =>
          cases w148 : c 148 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, w166, w160, w148, and_self]⟩ hs ha
          | false =>
            cases w118 : c 118 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, w166, w160, w148, w118, and_self]⟩ hs ha
            | false =>
              exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w154, w166, w160, w148, w118, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w146 : c 146 = true := hq (146, true) (by decide)
    cases w112 : c 112 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, and_self]⟩ hs ha
    | false =>
      cases w122 : c 122 with
      | true =>
        exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, and_self]⟩ hs ha
      | false =>
        cases w166 : c 166 with
        | true =>
          exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, w166, and_self]⟩ hs ha
        | false =>
          cases w160 : c 160 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, w166, w160, and_self]⟩ hs ha
          | false =>
            cases w130 : c 130 with
            | true =>
              exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, w166, w160, w130, and_self]⟩ hs ha
            | false =>
              cases w124 : c 124 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, w166, w160, w130, w124, and_self]⟩ hs ha
              | false =>
                exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w112, w122, w166, w160, w130, w124, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w153 : c 153 = true := hq (153, true) (by decide)
    have w151 : c 151 = true := hq (151, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w151, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
