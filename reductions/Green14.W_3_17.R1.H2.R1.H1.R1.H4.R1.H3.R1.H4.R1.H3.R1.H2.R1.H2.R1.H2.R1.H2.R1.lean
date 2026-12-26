import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree; the pairs inside (139 - 9, 139 + 9) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (130, true), (148, false), (136, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, false), (160, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 9 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, false), (160, false)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, true)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, false), (204, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 9 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, false), (204, false)],
      [(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 9 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro k1 k2 k3 c q hlo hhi w128 w150 w130 w148 hs ha
  have hq : q = 9 := by
    have h5 : 9 ≤ q := hlo
    have h6 : q ≤ 9 := hhi
    omega
  subst hq
  change c 130 = true at w130
  change c 148 = false at w148
  cases w136 : c 136 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, and_self]⟩ hs ha
  | false =>
    cases w156 : c 156 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, and_self]⟩ hs ha
    | false =>
      cases w158 : c 158 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, and_self]⟩ hs ha
      | false =>
        cases w116 : c 116 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, and_self]⟩ hs ha
        | false =>
          cases w164 : c 164 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, and_self]⟩ hs ha
          | false =>
            cases w108 : c 108 with
            | true =>
              cases w176 : c 176 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w176, and_self]⟩ hs ha
              | false =>
                cases w196 : c 196 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w176, w196, and_self]⟩ hs ha
                | false =>
                  cases w160 : c 160 with
                  | true =>
                    exact k1 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w176, w196, w160, and_self]⟩ hs ha
                  | false =>
                    exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, true), (176, false), (196, false), (160, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w176, w196, w160, and_self]⟩ hs ha
            | false =>
              cases w124 : c 124 with
              | true =>
                exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, and_self]⟩ hs ha
              | false =>
                cases w100 : c 100 with
                | true =>
                  exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, and_self]⟩ hs ha
                | false =>
                  cases w180 : c 180 with
                  | true =>
                    exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, w180, and_self]⟩ hs ha
                  | false =>
                    cases w92 : c 92 with
                    | true =>
                      cases w188 : c 188 with
                      | true =>
                        exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, w180, w92, w188, and_self]⟩ hs ha
                      | false =>
                        cases w204 : c 204 with
                        | true =>
                          exact k2 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, false), (204, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, w180, w92, w188, w204, and_self]⟩ hs ha
                        | false =>
                          exact k3 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, true), (188, false), (204, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, w180, w92, w188, w204, and_self]⟩ hs ha
                    | false =>
                      exact k3 c ⟨[(128, true), (150, true), (130, true), (148, false), (136, false), (156, false), (158, false), (116, false), (164, false), (108, false), (124, false), (100, false), (180, false), (92, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w130, w148, w136, w156, w158, w116, w164, w108, w124, w100, w180, w92, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
