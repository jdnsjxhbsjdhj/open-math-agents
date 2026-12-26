import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, false), (141, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, false), (141, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, false), (107, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, false), (107, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true), (147, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true), (147, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = false := hq (127, false) (by decide)
    have w151 : c 151 = true := hq (151, true) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w109 : c 109 = true := hq (109, true) (by decide)
    have w157 : c 157 = false := hq (157, false) (by decide)
    exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w157, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = false := hq (127, false) (by decide)
    have w151 : c 151 = true := hq (151, true) (by decide)
    have w117 : c 117 = false := hq (117, false) (by decide)
    have w109 : c 109 = false := hq (109, false) (by decide)
    cases w121 : c 121 with
    | true =>
      exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w121, and_self]⟩ ha
    | false =>
      cases w129 : c 129 with
      | true =>
        exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w121, w129, and_self]⟩ ha
      | false =>
        cases w113 : c 113 with
        | true =>
          exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w121, w129, w113, and_self]⟩ ha
        | false =>
          cases w141 : c 141 with
          | true =>
            exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, false), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w121, w129, w113, w141, and_self]⟩ ha
          | false =>
            exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, false), (121, false), (129, false), (113, false), (141, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w121, w129, w113, w141, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = false := hq (127, false) (by decide)
    have w151 : c 151 = false := hq (151, false) (by decide)
    have w145 : c 145 = true := hq (145, true) (by decide)
    cases w167 : c 167 with
    | true =>
      exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w167, and_self]⟩ ha
    | false =>
      cases w147 : c 147 with
      | true =>
        exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w167, w147, and_self]⟩ ha
      | false =>
        cases w107 : c 107 with
        | true =>
          exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, false), (107, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w167, w147, w107, and_self]⟩ ha
        | false =>
          exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, true), (167, false), (147, false), (107, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w167, w147, w107, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = false := hq (127, false) (by decide)
    have w151 : c 151 = false := hq (151, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w121 : c 121 = true := hq (121, true) (by decide)
    cases w147 : c 147 with
    | true =>
      exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true), (147, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w147, and_self]⟩ ha
    | false =>
      exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, true), (147, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w147, and_self]⟩ ha
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = false := hq (127, false) (by decide)
    have w151 : c 151 = false := hq (151, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w121 : c 121 = false := hq (121, false) (by decide)
    have w115 : c 115 = true := hq (115, true) (by decide)
    have w157 : c 157 = true := hq (157, true) (by decide)
    exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, false), (145, false), (121, false), (115, true), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w145, w121, w115, w157, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
