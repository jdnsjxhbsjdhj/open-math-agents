import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, true)],
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, true)],
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, false), (131, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, false), (131, false)],
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, true)],
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, true)],
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, false), (136, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, false), (136, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro k1 k2 k3 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = true := hq (140, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    cases w166 : c 166 with
    | true =>
      exact k1 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, and_self]⟩ ha
    | false =>
      cases w154 : c 154 with
      | true =>
        cases w151 : c 151 with
        | true =>
          exact k1 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w151, and_self]⟩ ha
        | false =>
          cases w131 : c 131 with
          | true =>
            exact k1 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, false), (131, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w151, w131, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, true), (151, false), (131, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w151, w131, and_self]⟩ ha
      | false =>
        cases w142 : c 142 with
        | true =>
          exact k2 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w142, and_self]⟩ ha
        | false =>
          cases w148 : c 148 with
          | true =>
            exact k2 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w142, w148, and_self]⟩ ha
          | false =>
            cases w136 : c 136 with
            | true =>
              exact k2 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w142, w148, w136, and_self]⟩ ha
            | false =>
              exact k3 c ⟨[(128, true), (138, false), (139, false), (140, true), (150, true), (278, false), (166, false), (154, false), (142, false), (148, false), (136, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w138, w139, w140, w150, w278, w166, w154, w142, w148, w136, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
