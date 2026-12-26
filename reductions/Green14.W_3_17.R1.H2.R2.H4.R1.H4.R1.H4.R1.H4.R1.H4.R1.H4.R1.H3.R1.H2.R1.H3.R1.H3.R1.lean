import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro k1 k2 k3 c hc ha hw hf
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    cases w127 : c 127 with
    | true =>
      exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, and_self]⟩ ha
    | false =>
      cases w151 : c 151 with
      | true =>
        cases w117 : c 117 with
        | true =>
          exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, and_self]⟩ ha
        | false =>
          cases w109 : c 109 with
          | true =>
            cases w157 : c 157 with
            | true =>
              exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w157, and_self]⟩ ha
            | false =>
              exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w157, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, and_self]⟩ ha
      | false =>
        cases w145 : c 145 with
        | true =>
          exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, and_self]⟩ ha
        | false =>
          cases w121 : c 121 with
          | true =>
            exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, and_self]⟩ ha
          | false =>
            cases w115 : c 115 with
            | true =>
              cases w157 : c 157 with
              | true =>
                exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w115, w157, and_self]⟩ ha
              | false =>
                exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w115, w157, and_self]⟩ ha
            | false =>
              exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w115, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
