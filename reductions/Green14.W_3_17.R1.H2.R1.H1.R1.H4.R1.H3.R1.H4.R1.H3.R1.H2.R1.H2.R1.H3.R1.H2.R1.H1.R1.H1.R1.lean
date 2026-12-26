import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 3 groups of cubes of one refutation tree; the pairs inside (139 - 5, 139 + 5) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro k1 k2 k3 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w114 : c 114 = true := hq (114, true) (by decide)
    exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w110 : c 110 = true := hq (110, true) (by decide)
    cases w178 : c 178 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w178, and_self]⟩ hs ha
    | false =>
      cases w154 : c 154 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w178, w154, and_self]⟩ hs ha
      | false =>
        exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w178, w154, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w110 : c 110 = false := hq (110, false) (by decide)
    have w116 : c 116 = true := hq (116, true) (by decide)
    cases w90 : c 90 with
    | true =>
      exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w90, and_self]⟩ hs ha
    | false =>
      cases w130 : c 130 with
      | true =>
        exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w90, w130, and_self]⟩ hs ha
      | false =>
        cases w154 : c 154 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w90, w130, w154, and_self]⟩ hs ha
        | false =>
          cases w170 : c 170 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w90, w130, w154, w170, and_self]⟩ hs ha
          | false =>
            exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w90, w130, w154, w170, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = true := hq (148, true) (by decide)
    have w114 : c 114 = false := hq (114, false) (by decide)
    have w110 : c 110 = false := hq (110, false) (by decide)
    have w116 : c 116 = false := hq (116, false) (by decide)
    have w112 : c 112 = true := hq (112, true) (by decide)
    exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w114, w110, w116, w112, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
