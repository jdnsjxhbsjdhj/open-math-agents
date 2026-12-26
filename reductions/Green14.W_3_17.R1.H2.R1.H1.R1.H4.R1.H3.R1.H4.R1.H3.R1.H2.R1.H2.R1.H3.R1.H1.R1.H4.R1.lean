import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 6, 139 + 6) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, false), (60, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, false), (60, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, false), (196, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, false), (196, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, true), (196, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, true), (196, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w153 : c 153 = false := hq (153, false) (by decide)
    have w125 : c 125 = false := hq (125, false) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w164 : c 164 = false := hq (164, false) (by decide)
    have w151 : c 151 = false := hq (151, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w108 : c 108 = false := hq (108, false) (by decide)
    have w100 : c 100 = false := hq (100, false) (by decide)
    cases w148 : c 148 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, and_self]⟩ hs ha
    | false =>
      cases w180 : c 180 with
      | true =>
        cases w84 : c 84 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w84, and_self]⟩ hs ha
        | false =>
          cases w92 : c 92 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w84, w92, and_self]⟩ hs ha
          | false =>
            cases w68 : c 68 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w84, w92, w68, and_self]⟩ hs ha
            | false =>
              cases w60 : c 60 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, false), (60, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w84, w92, w68, w60, and_self]⟩ hs ha
              | false =>
                exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, true), (84, false), (92, false), (68, false), (60, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w84, w92, w68, w60, and_self]⟩ hs ha
      | false =>
        cases w92 : c 92 with
        | true =>
          cases w188 : c 188 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, and_self]⟩ hs ha
          | false =>
            cases w220 : c 220 with
            | true =>
              exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w220, and_self]⟩ hs ha
            | false =>
              cases w204 : c 204 with
              | true =>
                exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w220, w204, and_self]⟩ hs ha
              | false =>
                cases w196 : c 196 with
                | true =>
                  exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, false), (196, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w220, w204, w196, and_self]⟩ hs ha
                | false =>
                  exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, true), (188, false), (220, false), (204, false), (196, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w220, w204, w196, and_self]⟩ hs ha
        | false =>
          cases w188 : c 188 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, and_self]⟩ hs ha
          | false =>
            cases w84 : c 84 with
            | true =>
              cases w196 : c 196 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, true), (196, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w84, w196, and_self]⟩ hs ha
              | false =>
                exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, true), (196, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w84, w196, and_self]⟩ hs ha
            | false =>
              exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, false), (148, false), (180, false), (92, false), (188, false), (84, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w148, w180, w92, w188, w84, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
