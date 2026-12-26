import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 8, 139 + 8) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, false), (129, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, false), (129, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, false), (137, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, false), (137, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, true)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, false)],
      [(128, true), (150, true), (131, true), (147, false), (132, false), (148, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 8 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro k1 k2 k3 k4 c q hlo hhi w128 w150 w131 w147 hs ha
  have hq : q = 8 := by
    have h5 : 8 ≤ q := hlo
    have h6 : q ≤ 8 := hhi
    omega
  subst hq
  change c 131 = true at w131
  change c 147 = false at w147
  cases w132 : c 132 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, and_self]⟩ hs ha
  | false =>
    cases w148 : c 148 with
    | true =>
      cases w126 : c 126 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, and_self]⟩ hs ha
      | false =>
        cases w120 : c 120 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, and_self]⟩ hs ha
        | false =>
          cases w111 : c 111 with
          | true =>
            cases w161 : c 161 with
            | true =>
              cases w159 : c 159 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w161, w159, and_self]⟩ hs ha
              | false =>
                cases w154 : c 154 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w161, w159, w154, and_self]⟩ hs ha
                | false =>
                  cases w129 : c 129 with
                  | true =>
                    exact k1 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, false), (129, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w161, w159, w154, w129, and_self]⟩ hs ha
                  | false =>
                    exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, false), (129, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w161, w159, w154, w129, and_self]⟩ hs ha
            | false =>
              exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w161, and_self]⟩ hs ha
          | false =>
            cases w129 : c 129 with
            | true =>
              exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, and_self]⟩ hs ha
            | false =>
              cases w123 : c 123 with
              | true =>
                cases w153 : c 153 with
                | true =>
                  exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w153, and_self]⟩ hs ha
                | false =>
                  cases w137 : c 137 with
                  | true =>
                    exact k2 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, false), (137, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w153, w137, and_self]⟩ hs ha
                  | false =>
                    exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, false), (137, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w153, w137, and_self]⟩ hs ha
              | false =>
                cases w135 : c 135 with
                | true =>
                  exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, and_self]⟩ hs ha
                | false =>
                  cases w117 : c 117 with
                  | true =>
                    exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, and_self]⟩ hs ha
                  | false =>
                    cases w105 : c 105 with
                    | true =>
                      cases w119 : c 119 with
                      | true =>
                        exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, and_self]⟩ hs ha
                      | false =>
                        cases w122 : c 122 with
                        | true =>
                          exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, and_self]⟩ hs ha
                        | false =>
                          cases w121 : c 121 with
                          | true =>
                            cases w159 : c 159 with
                            | true =>
                              exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, w159, and_self]⟩ hs ha
                            | false =>
                              cases w124 : c 124 with
                              | true =>
                                exact k3 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, w159, w124, and_self]⟩ hs ha
                              | false =>
                                exact k4 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, true), (159, false), (124, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, w159, w124, and_self]⟩ hs ha
                          | false =>
                            exact k4 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, true), (119, false), (122, false), (121, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, w119, w122, w121, and_self]⟩ hs ha
                    | false =>
                      exact k4 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, false), (135, false), (117, false), (105, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, w126, w120, w111, w129, w123, w135, w117, w105, and_self]⟩ hs ha
    | false =>
      exact k4 c ⟨[(128, true), (150, true), (131, true), (147, false), (132, false), (148, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w131, w147, w132, w148, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
