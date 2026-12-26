import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 2 groups of cubes of one refutation tree; the pairs inside (139 - 8, 139 + 8) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, false), (118, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, false), (118, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro k1 k2 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w131 : c 131 = true := hq (131, true) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w126 : c 126 = false := hq (126, false) (by decide)
    have w120 : c 120 = false := hq (120, false) (by decide)
    have w111 : c 111 = false := hq (111, false) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w105 : c 105 = true := hq (105, true) (by decide)
    have w119 : c 119 = false := hq (119, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w121 : c 121 = true := hq (121, true) (by decide)
    have w159 : c 159 = false := hq (159, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, w159, w124, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w131 : c 131 = true := hq (131, true) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w126 : c 126 = false := hq (126, false) (by decide)
    have w120 : c 120 = false := hq (120, false) (by decide)
    have w111 : c 111 = false := hq (111, false) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w105 : c 105 = true := hq (105, true) (by decide)
    have w119 : c 119 = false := hq (119, false) (by decide)
    have w122 : c 122 = false := hq (122, false) (by decide)
    have w121 : c 121 = false := hq (121, false) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w131 : c 131 = true := hq (131, true) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w126 : c 126 = false := hq (126, false) (by decide)
    have w120 : c 120 = false := hq (120, false) (by decide)
    have w111 : c 111 = false := hq (111, false) (by decide)
    have w129 : c 129 = false := hq (129, false) (by decide)
    have w123 : c 123 = false := hq (123, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w105 : c 105 = false := hq (105, false) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w131 : c 131 = true := hq (131, true) (by decide)
    have w147 : c 147 = false := hq (147, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    cases w127 : c 127 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, and_self]⟩ hs ha
    | false =>
      cases w154 : c 154 with
      | true =>
        cases w116 : c 116 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, and_self]⟩ hs ha
        | false =>
          cases w122 : c 122 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, and_self]⟩ hs ha
          | false =>
            cases w157 : c 157 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, w157, and_self]⟩ hs ha
            | false =>
              cases w117 : c 117 with
              | true =>
                cases w130 : c 130 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, w157, w117, w130, and_self]⟩ hs ha
                | false =>
                  cases w118 : c 118 with
                  | true =>
                    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, w157, w117, w130, w118, and_self]⟩ hs ha
                  | false =>
                    exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, true), (130, false), (118, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, w157, w117, w130, w118, and_self]⟩ hs ha
              | false =>
                exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, true), (116, false), (122, false), (157, false), (117, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, w116, w122, w157, w117, and_self]⟩ hs ha
      | false =>
        exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false), (127, false), (154, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w127, w154, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
