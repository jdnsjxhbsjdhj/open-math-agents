import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 2 groups of cubes of one refutation tree; the pairs inside (139 - 7, 139 + 7) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, false), (169, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, false), (169, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro k1 k2 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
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
    have w135 : c 135 = false := hq (135, false) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w135, and_self]⟩ hs ha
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
    have w127 : c 127 = false := hq (127, false) (by decide)
    cases w151 : c 151 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, and_self]⟩ hs ha
    | false =>
      cases w121 : c 121 with
      | true =>
        cases w134 : c 134 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, and_self]⟩ hs ha
        | false =>
          cases w149 : c 149 with
          | true =>
            cases w160 : c 160 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, w149, w160, and_self]⟩ hs ha
            | false =>
              cases w157 : c 157 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, w149, w160, w157, and_self]⟩ hs ha
              | false =>
                cases w169 : c 169 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, false), (169, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, w149, w160, w157, w169, and_self]⟩ hs ha
                | false =>
                  exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, true), (160, false), (157, false), (169, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, w149, w160, w157, w169, and_self]⟩ hs ha
          | false =>
            exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, true), (134, false), (149, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, w134, w149, and_self]⟩ hs ha
      | false =>
        exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false), (151, false), (121, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w151, w121, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
