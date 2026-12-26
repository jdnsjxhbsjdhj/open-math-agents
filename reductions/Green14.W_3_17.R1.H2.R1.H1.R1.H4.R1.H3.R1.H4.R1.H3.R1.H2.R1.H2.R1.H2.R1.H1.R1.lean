import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 2 groups of cubes of one refutation tree; the pairs inside (139 - 10, 139 + 10) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (129, true), (149, false), (136, true)],
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, true)],
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, true)],
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, true)],
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, false), (165, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 10 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, false), (165, false)],
      [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 10 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k1 k2 c q hlo hhi w128 w150 w129 w149 hs ha
  have hq : q = 10 := by
    have h5 : 10 ≤ q := hlo
    have h6 : q ≤ 10 := hhi
    omega
  subst hq
  change c 129 = true at w129
  change c 149 = false at w149
  cases w136 : c 136 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, and_self]⟩ hs ha
  | false =>
    cases w133 : c 133 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, and_self]⟩ hs ha
    | false =>
      cases w151 : c 151 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, w151, and_self]⟩ hs ha
      | false =>
        cases w154 : c 154 with
        | true =>
          cases w134 : c 134 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, w151, w154, w134, and_self]⟩ hs ha
          | false =>
            cases w165 : c 165 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, false), (165, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, w151, w154, w134, w165, and_self]⟩ hs ha
            | false =>
              exact k2 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, false), (165, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, w151, w154, w134, w165, and_self]⟩ hs ha
        | false =>
          exact k2 c ⟨[(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w129, w149, w136, w133, w151, w154, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
