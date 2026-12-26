import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 5, 139 + 5) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, true), (244, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, true), (244, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, false), (252, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, false), (252, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = true := hq (130, true) (by decide)
    have w156 : c 156 = false := hq (156, false) (by decide)
    have w164 : c 164 = false := hq (164, false) (by decide)
    have w116 : c 116 = false := hq (116, false) (by decide)
    cases w108 : c 108 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, and_self]⟩ hs ha
    | false =>
      cases w100 : c 100 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, and_self]⟩ hs ha
      | false =>
        cases w180 : c 180 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, and_self]⟩ hs ha
        | false =>
          cases w92 : c 92 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, and_self]⟩ hs ha
          | false =>
            cases w188 : c 188 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, and_self]⟩ hs ha
            | false =>
              cases w84 : c 84 with
              | true =>
                exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, and_self]⟩ hs ha
              | false =>
                cases w192 : c 192 with
                | true =>
                  exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, and_self]⟩ hs ha
                | false =>
                  cases w220 : c 220 with
                  | true =>
                    exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, and_self]⟩ hs ha
                  | false =>
                    cases w228 : c 228 with
                    | true =>
                      exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, and_self]⟩ hs ha
                    | false =>
                      cases w236 : c 236 with
                      | true =>
                        exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, and_self]⟩ hs ha
                      | false =>
                        cases w260 : c 260 with
                        | true =>
                          exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, and_self]⟩ hs ha
                        | false =>
                          cases w268 : c 268 with
                          | true =>
                            cases w244 : c 244 with
                            | true =>
                              exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, true), (244, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, w268, w244, and_self]⟩ hs ha
                            | false =>
                              exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, true), (244, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, w268, w244, and_self]⟩ hs ha
                          | false =>
                            cases w244 : c 244 with
                            | true =>
                              exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, w268, w244, and_self]⟩ hs ha
                            | false =>
                              cases w252 : c 252 with
                              | true =>
                                exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, false), (252, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, w268, w244, w252, and_self]⟩ hs ha
                              | false =>
                                exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false), (108, false), (100, false), (180, false), (92, false), (188, false), (84, false), (192, false), (220, false), (228, false), (236, false), (260, false), (268, false), (244, false), (252, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, w108, w100, w180, w92, w188, w84, w192, w220, w228, w236, w260, w268, w244, w252, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
