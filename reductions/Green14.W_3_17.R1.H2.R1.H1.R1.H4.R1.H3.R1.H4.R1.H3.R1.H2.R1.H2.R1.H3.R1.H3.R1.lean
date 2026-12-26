import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 4, 139 + 4) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true)],
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 4 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro k1 k2 k3 k4 c q hlo hhi w128 w150 w135 w143 hs ha
  have hq : q = 4 := by
    have h5 : 4 ≤ q := hlo
    have h6 : q ≤ 4 := hhi
    omega
  subst hq
  change c 135 = true at w135
  change c 143 = false at w143
  cases w130 : c 130 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, and_self]⟩ hs ha
  | false =>
    cases w138 : c 138 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, and_self]⟩ hs ha
    | false =>
      cases w148 : c 148 with
      | true =>
        cases w155 : c 155 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w155, and_self]⟩ hs ha
        | false =>
          cases w167 : c 167 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w155, w167, and_self]⟩ hs ha
          | false =>
            exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w155, w167, and_self]⟩ hs ha
      | false =>
        cases w124 : c 124 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, and_self]⟩ hs ha
        | false =>
          cases w118 : c 118 with
          | true =>
            cases w154 : c 154 with
            | true =>
              exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, and_self]⟩ hs ha
            | false =>
              cases w160 : c 160 with
              | true =>
                exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, and_self]⟩ hs ha
              | false =>
                cases w157 : c 157 with
                | true =>
                  exact k2 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, and_self]⟩ hs ha
                | false =>
                  exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w154, w160, w157, and_self]⟩ hs ha
          | false =>
            cases w133 : c 133 with
            | true =>
              exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, and_self]⟩ hs ha
            | false =>
              cases w127 : c 127 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w127, and_self]⟩ hs ha
              | false =>
                exact k4 c ⟨[(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w135, w143, w130, w138, w148, w124, w118, w133, w127, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
