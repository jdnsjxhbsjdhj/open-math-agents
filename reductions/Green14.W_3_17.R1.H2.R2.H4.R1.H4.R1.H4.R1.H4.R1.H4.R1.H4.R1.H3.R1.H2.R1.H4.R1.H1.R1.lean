import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, true)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, true)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, true)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, true), (163, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, true), (163, false)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, false)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, false)],
      [(128, true), (137, true), (138, false), (139, false), (140, false), (141, true), (150, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, true), (150, true)],
      [(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, true), (150, true)],
      [(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, true), (150, true)],
      [(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, true), (150, true)],
      [(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, true), (150, true)],
      [(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, true), (150, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro k1 k2 k3 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    cases w151 : c 151 with
    | true =>
      exact k1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, and_self]⟩ ha
    | false =>
      cases w127 : c 127 with
      | true =>
        exact k1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, and_self]⟩ ha
      | false =>
        cases w133 : c 133 with
        | true =>
          cases w147 : c 147 with
          | true =>
            exact k1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, w133, w147, and_self]⟩ ha
          | false =>
            cases w111 : c 111 with
            | true =>
              cases w163 : c 163 with
              | true =>
                exact k1 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, true), (163, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, w133, w147, w111, w163, and_self]⟩ ha
              | false =>
                exact k2 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, true), (163, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, w133, w147, w111, w163, and_self]⟩ ha
            | false =>
              exact k2 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, true), (147, false), (111, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, w133, w147, w111, and_self]⟩ ha
        | false =>
          exact k2 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (150, true), (151, false), (127, false), (133, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, w151, w127, w133, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w137 : c 137 = true := hq (137, true) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = true := hq (141, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k2 c ⟨[(128, true), (137, true), (138, false), (139, false), (140, false), (141, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w137, w138, w139, w140, w141, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w136 : c 136 = true := hq (136, true) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = true := hq (142, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w135 : c 135 = true := hq (135, true) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = true := hq (143, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (135, true), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w135, w136, w137, w138, w139, w140, w141, w142, w143, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w144 : c 144 = true := hq (144, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (134, true), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w133 : c 133 = true := hq (133, true) (by decide)
    have w134 : c 134 = false := hq (134, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w145 : c 145 = true := hq (145, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (133, true), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w132 : c 132 = true := hq (132, true) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w134 : c 134 = false := hq (134, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w146 : c 146 = true := hq (146, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (132, true), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w150, and_self]⟩ ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w131 : c 131 = true := hq (131, true) (by decide)
    have w132 : c 132 = false := hq (132, false) (by decide)
    have w133 : c 133 = false := hq (133, false) (by decide)
    have w134 : c 134 = false := hq (134, false) (by decide)
    have w135 : c 135 = false := hq (135, false) (by decide)
    have w136 : c 136 = false := hq (136, false) (by decide)
    have w137 : c 137 = false := hq (137, false) (by decide)
    have w138 : c 138 = false := hq (138, false) (by decide)
    have w139 : c 139 = false := hq (139, false) (by decide)
    have w140 : c 140 = false := hq (140, false) (by decide)
    have w141 : c 141 = false := hq (141, false) (by decide)
    have w142 : c 142 = false := hq (142, false) (by decide)
    have w143 : c 143 = false := hq (143, false) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w145 : c 145 = false := hq (145, false) (by decide)
    have w146 : c 146 = false := hq (146, false) (by decide)
    have w147 : c 147 = true := hq (147, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    exact k3 c ⟨[(128, true), (131, true), (132, false), (133, false), (134, false), (135, false), (136, false), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, true), (150, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w131, w132, w133, w134, w135, w136, w137, w138, w139, w140, w141, w142, w143, w144, w145, w146, w147, w150, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
