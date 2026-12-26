import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 2 groups of cubes of one refutation tree; the pairs inside (139 - 12, 139 + 12) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (127, true), (151, false), (136, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, true)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, false), (155, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 12 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, false), (155, false)],
      [(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 12 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro k1 k2 c q hlo hhi w128 w150 w127 w151 hs ha
  have hq : q = 12 := by
    have h5 : 12 ≤ q := hlo
    have h6 : q ≤ 12 := hhi
    omega
  subst hq
  change c 127 = true at w127
  change c 151 = false at w151
  cases w136 : c 136 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, and_self]⟩ hs ha
  | false =>
    cases w124 : c 124 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, and_self]⟩ hs ha
    | false =>
      cases w134 : c 134 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, and_self]⟩ hs ha
      | false =>
        cases w119 : c 119 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, and_self]⟩ hs ha
        | false =>
          cases w154 : c 154 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, and_self]⟩ hs ha
          | false =>
            cases w114 : c 114 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, and_self]⟩ hs ha
            | false =>
              cases w109 : c 109 with
              | true =>
                cases w135 : c 135 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, w109, w135, and_self]⟩ hs ha
                | false =>
                  cases w130 : c 130 with
                  | true =>
                    exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, w109, w135, w130, and_self]⟩ hs ha
                  | false =>
                    cases w155 : c 155 with
                    | true =>
                      exact k1 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, false), (155, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, w109, w135, w130, w155, and_self]⟩ hs ha
                    | false =>
                      exact k2 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, true), (135, false), (130, false), (155, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, w109, w135, w130, w155, and_self]⟩ hs ha
              | false =>
                exact k2 c ⟨[(128, true), (150, true), (127, true), (151, false), (136, false), (124, false), (134, false), (119, false), (154, false), (114, false), (109, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w127, w151, w136, w124, w134, w119, w154, w114, w109, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
