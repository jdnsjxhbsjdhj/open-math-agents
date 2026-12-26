import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 6, 139 + 6) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c q hlo hhi w128 w150 w133 w145 hs ha
  have hq : q = 6 := by
    have h5 : 6 ≤ q := hlo
    have h6 : q ≤ 6 := hhi
    omega
  subst hq
  change c 133 = true at w133
  change c 145 = false at w145
  cases w132 : c 132 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, and_self]⟩ hs ha
  | false =>
    cases w146 : c 146 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, and_self]⟩ hs ha
    | false =>
      cases w153 : c 153 with
      | true =>
        cases w151 : c 151 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w151, and_self]⟩ hs ha
        | false =>
          exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w151, and_self]⟩ hs ha
      | false =>
        cases w125 : c 125 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, and_self]⟩ hs ha
        | false =>
          cases w156 : c 156 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, and_self]⟩ hs ha
          | false =>
            cases w164 : c 164 with
            | true =>
              exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, and_self]⟩ hs ha
            | false =>
              cases w151 : c 151 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, and_self]⟩ hs ha
              | false =>
                cases w124 : c 124 with
                | true =>
                  exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, and_self]⟩ hs ha
                | false =>
                  cases w108 : c 108 with
                  | true =>
                    exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, and_self]⟩ hs ha
                  | false =>
                    cases w100 : c 100 with
                    | true =>
                      exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, and_self]⟩ hs ha
                    | false =>
                      exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
