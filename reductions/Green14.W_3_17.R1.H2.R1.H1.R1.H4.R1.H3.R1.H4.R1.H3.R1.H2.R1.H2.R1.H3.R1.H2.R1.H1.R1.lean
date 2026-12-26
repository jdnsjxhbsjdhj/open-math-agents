import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 5, 139 + 5) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    cases w114 : c 114 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, and_self]⟩ hs ha
    | false =>
      cases w110 : c 110 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, and_self]⟩ hs ha
      | false =>
        cases w116 : c 116 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, and_self]⟩ hs ha
        | false =>
          cases w112 : c 112 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w112, and_self]⟩ hs ha
          | false =>
            exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w112, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = true := hq (124, true) (by decide)
    cases w164 : c 164 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, and_self]⟩ hs ha
    | false =>
      cases w168 : c 168 with
      | true =>
        exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, and_self]⟩ hs ha
      | false =>
        cases w156 : c 156 with
        | true =>
          exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, and_self]⟩ hs ha
        | false =>
          cases w152 : c 152 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, w152, and_self]⟩ hs ha
          | false =>
            cases w160 : c 160 with
            | true =>
              exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, w152, w160, and_self]⟩ hs ha
            | false =>
              cases w180 : c 180 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, w152, w160, w180, and_self]⟩ hs ha
              | false =>
                cases w184 : c 184 with
                | true =>
                  exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, w152, w160, w180, w184, and_self]⟩ hs ha
                | false =>
                  exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w164, w168, w156, w152, w160, w180, w184, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w156 : c 156 = true := hq (156, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w164 : c 164 = true := hq (164, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w164 : c 164 = false := hq (164, false) (by decide)
    have w116 : c 116 = true := hq (116, true) (by decide)
    exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
