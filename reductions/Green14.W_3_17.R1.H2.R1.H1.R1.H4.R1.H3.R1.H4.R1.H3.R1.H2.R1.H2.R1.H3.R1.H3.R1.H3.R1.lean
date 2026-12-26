import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 4, 139 + 4) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, true), (115, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, true), (115, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, false), (160, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, false), (160, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, false), (160, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, false), (160, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w118 : c 118 = true := hq (118, true) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w160 : c 160 = false := hq (160, false) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    cases w145 : c 145 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, and_self]⟩ hs ha
    | false =>
      cases w133 : c 133 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, and_self]⟩ hs ha
      | false =>
        cases w151 : c 151 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, and_self]⟩ hs ha
        | false =>
          cases w127 : c 127 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, w127, and_self]⟩ hs ha
          | false =>
            cases w163 : c 163 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, w127, w163, and_self]⟩ hs ha
            | false =>
              cases w169 : c 169 with
              | true =>
                cases w115 : c 115 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, true), (115, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, w127, w163, w169, w115, and_self]⟩ hs ha
                | false =>
                  exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, true), (115, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, w127, w163, w169, w115, and_self]⟩ hs ha
              | false =>
                exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, w145, w133, w151, w127, w163, w169, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    cases w166 : c 166 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w166, and_self]⟩ hs ha
    | false =>
      cases w154 : c 154 with
      | true =>
        exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w166, w154, and_self]⟩ hs ha
      | false =>
        cases w160 : c 160 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w166, w154, w160, and_self]⟩ hs ha
        | false =>
          exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, false), (160, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w166, w154, w160, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w118 : c 118 = false := hq (118, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w127 : c 127 = true := hq (127, true) (by decide)
    cases w154 : c 154 with
    | true =>
      exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w127, w154, and_self]⟩ hs ha
    | false =>
      cases w160 : c 160 with
      | true =>
        exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w127, w154, w160, and_self]⟩ hs ha
      | false =>
        exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, false), (160, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w127, w154, w160, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
