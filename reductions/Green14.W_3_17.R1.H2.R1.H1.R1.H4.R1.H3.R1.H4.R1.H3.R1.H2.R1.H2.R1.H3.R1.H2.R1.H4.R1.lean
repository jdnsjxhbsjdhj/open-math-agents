import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 5, 139 + 5) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, false), (157, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, false), (157, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, false), (88, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, false), (88, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, false), (100, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, false), (100, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro k1 k2 k3 k4 c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w160 : c 160 = false := hq (160, false) (by decide)
    have w112 : c 112 = true := hq (112, true) (by decide)
    have w151 : c 151 = false := hq (151, false) (by decide)
    cases w145 : c 145 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, w145, and_self]⟩ hs ha
    | false =>
      cases w133 : c 133 with
      | true =>
        exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, w145, w133, and_self]⟩ hs ha
      | false =>
        cases w157 : c 157 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, false), (157, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, w145, w133, w157, and_self]⟩ hs ha
        | false =>
          exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, false), (157, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, w145, w133, w157, and_self]⟩ hs ha
  · have w128 : c 128 = true := hq (128, true) (by decide)
    have w150 : c 150 = true := hq (150, true) (by decide)
    have w134 : c 134 = true := hq (134, true) (by decide)
    have w144 : c 144 = false := hq (144, false) (by decide)
    have w148 : c 148 = false := hq (148, false) (by decide)
    have w124 : c 124 = false := hq (124, false) (by decide)
    have w130 : c 130 = false := hq (130, false) (by decide)
    have w154 : c 154 = false := hq (154, false) (by decide)
    have w160 : c 160 = false := hq (160, false) (by decide)
    have w112 : c 112 = false := hq (112, false) (by decide)
    cases w178 : c 178 with
    | true =>
      cases w100 : c 100 with
      | true =>
        exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, and_self]⟩ hs ha
      | false =>
        cases w94 : c 94 with
        | true =>
          exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, w94, and_self]⟩ hs ha
        | false =>
          cases w88 : c 88 with
          | true =>
            exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, false), (88, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, w94, w88, and_self]⟩ hs ha
          | false =>
            exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, false), (88, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, w94, w88, and_self]⟩ hs ha
    | false =>
      cases w100 : c 100 with
      | true =>
        exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, false), (100, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, and_self]⟩ hs ha
      | false =>
        exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, false), (100, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w178, w100, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
