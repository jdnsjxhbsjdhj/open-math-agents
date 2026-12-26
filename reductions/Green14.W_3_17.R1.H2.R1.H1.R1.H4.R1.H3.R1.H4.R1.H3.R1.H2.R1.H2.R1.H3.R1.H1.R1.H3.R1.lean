import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 6, 139 + 6) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, false)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, true)],
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true), (130, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true), (130, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 6 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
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
    have w151 : c 151 = true := hq (151, true) (by decide)
    cases w111 : c 111 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, and_self]⟩ hs ha
    | false =>
      cases w118 : c 118 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, and_self]⟩ hs ha
      | false =>
        cases w160 : c 160 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, w160, and_self]⟩ hs ha
        | false =>
          cases w104 : c 104 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, w160, w104, and_self]⟩ hs ha
          | false =>
            cases w97 : c 97 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, w160, w104, w97, and_self]⟩ hs ha
            | false =>
              cases w181 : c 181 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, w160, w104, w97, w181, and_self]⟩ hs ha
              | false =>
                exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w111, w118, w160, w104, w97, w181, and_self]⟩ hs ha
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
    have w124 : c 124 = true := hq (124, true) (by decide)
    cases w121 : c 121 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w121, and_self]⟩ hs ha
    | false =>
      cases w131 : c 131 with
      | true =>
        exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w121, w131, and_self]⟩ hs ha
      | false =>
        cases w161 : c 161 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w121, w131, w161, and_self]⟩ hs ha
        | false =>
          cases w111 : c 111 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w121, w131, w161, w111, and_self]⟩ hs ha
          | false =>
            exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w121, w131, w161, w111, and_self]⟩ hs ha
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
    have w108 : c 108 = true := hq (108, true) (by decide)
    exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, and_self]⟩ hs ha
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
    have w100 : c 100 = true := hq (100, true) (by decide)
    cases w130 : c 130 with
    | true =>
      exact k3 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w130, and_self]⟩ hs ha
    | false =>
      exact k4 c ⟨[(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true), (130, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w133, w145, w132, w146, w153, w125, w156, w164, w151, w124, w108, w100, w130, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
