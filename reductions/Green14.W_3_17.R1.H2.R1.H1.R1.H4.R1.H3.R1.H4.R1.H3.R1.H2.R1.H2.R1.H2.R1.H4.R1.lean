import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 7, 139 + 7) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, false), (157, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, false), (157, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, true)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, false)],
      [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 7 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro k1 k2 k3 k4 c q hlo hhi w128 w150 w132 w146 hs ha
  have hq : q = 7 := by
    have h5 : 7 ≤ q := hlo
    have h6 : q ≤ 7 := hhi
    omega
  subst hq
  change c 132 = true at w132
  change c 146 = false at w146
  cases w138 : c 138 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, and_self]⟩ hs ha
  | false =>
    cases w156 : c 156 with
    | true =>
      cases w154 : c 154 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, and_self]⟩ hs ha
      | false =>
        cases w148 : c 148 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, and_self]⟩ hs ha
        | false =>
          cases w133 : c 133 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, and_self]⟩ hs ha
          | false =>
            cases w166 : c 166 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, and_self]⟩ hs ha
            | false =>
              cases w135 : c 135 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, w135, and_self]⟩ hs ha
              | false =>
                cases w147 : c 147 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, w135, w147, and_self]⟩ hs ha
                | false =>
                  cases w127 : c 127 with
                  | true =>
                    exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, w135, w147, w127, and_self]⟩ hs ha
                  | false =>
                    cases w157 : c 157 with
                    | true =>
                      exact k1 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, w135, w147, w127, w157, and_self]⟩ hs ha
                    | false =>
                      exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, false), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w154, w148, w133, w166, w135, w147, w127, w157, and_self]⟩ hs ha
    | false =>
      cases w112 : c 112 with
      | true =>
        exact k2 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, and_self]⟩ hs ha
      | false =>
        cases w118 : c 118 with
        | true =>
          exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, and_self]⟩ hs ha
        | false =>
          cases w154 : c 154 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, and_self]⟩ hs ha
          | false =>
            cases w148 : c 148 with
            | true =>
              exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, and_self]⟩ hs ha
            | false =>
              cases w133 : c 133 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, and_self]⟩ hs ha
              | false =>
                cases w166 : c 166 with
                | true =>
                  exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, and_self]⟩ hs ha
                | false =>
                  cases w127 : c 127 with
                  | true =>
                    cases w135 : c 135 with
                    | true =>
                      exact k3 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w135, and_self]⟩ hs ha
                    | false =>
                      exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, true), (135, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, w135, and_self]⟩ hs ha
                  | false =>
                    exact k4 c ⟨[(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, false), (118, false), (154, false), (148, false), (133, false), (166, false), (127, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w132, w146, w138, w156, w112, w118, w154, w148, w133, w166, w127, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
