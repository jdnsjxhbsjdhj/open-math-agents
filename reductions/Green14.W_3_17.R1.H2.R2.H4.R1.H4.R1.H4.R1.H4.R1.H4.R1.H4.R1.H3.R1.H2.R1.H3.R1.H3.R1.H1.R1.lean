import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, true), (109, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, true), (109, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, false)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, true)],
      [(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have w126 : c 126 = false := hq (126, false) (by decide)
    have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = true := hq (138, true) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w278 : c 278 = false := hq (278, false) (by decide)
    have w127 : c 127 = true := hq (127, true) (by decide)
    cases w161 : c 161 with
    | true =>
      exact k1 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, and_self]⟩ ha
    | false =>
      cases w169 : c 169 with
      | true =>
        exact k2 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, and_self]⟩ ha
      | false =>
        cases w153 : c 153 with
        | true =>
          exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, and_self]⟩ ha
        | false =>
          cases w157 : c 157 with
          | true =>
            exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, and_self]⟩ ha
          | false =>
            cases w145 : c 145 with
            | true =>
              exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, and_self]⟩ ha
            | false =>
              cases w165 : c 165 with
              | true =>
                exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, w165, and_self]⟩ ha
              | false =>
                cases w141 : c 141 with
                | true =>
                  exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, w165, w141, and_self]⟩ ha
                | false =>
                  cases w177 : c 177 with
                  | true =>
                    cases w109 : c 109 with
                    | true =>
                      exact k3 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, true), (109, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, w165, w141, w177, w109, and_self]⟩ ha
                    | false =>
                      exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, true), (109, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, w165, w141, w177, w109, and_self]⟩ ha
                  | false =>
                    exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, true), (161, false), (169, false), (153, false), (157, false), (145, false), (165, false), (141, false), (177, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w161, w169, w153, w157, w145, w165, w141, w177, and_self]⟩ ha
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
    have w117 : c 117 = true := hq (117, true) (by decide)
    exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, and_self]⟩ ha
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
    have w157 : c 157 = true := hq (157, true) (by decide)
    exact k4 c ⟨[(126, false), (128, true), (137, false), (138, true), (139, false), (140, false), (150, true), (278, false), (127, false), (151, true), (117, false), (109, true), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w126, w128, w137, w138, w139, w140, w150, w278, w127, w151, w117, w109, w157, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
