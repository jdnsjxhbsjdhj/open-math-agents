import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split into 4 groups of cubes of one refutation tree; the pairs inside (139 - 5, 139 + 5) are equal. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, true)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false)],
      [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false)]] : List (List (ℕ × Bool))),
      ∀ p ∈ F, c p.1 = p.2) →
    (∀ i : ℕ, i < 5 → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro k1 k2 k3 k4 c q hlo hhi w128 w150 w134 w144 hs ha
  have hq : q = 5 := by
    have h5 : 5 ≤ q := hlo
    have h6 : q ≤ 5 := hhi
    omega
  subst hq
  change c 134 = true at w134
  change c 144 = false at w144
  cases w148 : c 148 with
  | true =>
    exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, and_self]⟩ hs ha
  | false =>
    cases w124 : c 124 with
    | true =>
      exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, and_self]⟩ hs ha
    | false =>
      cases w130 : c 130 with
      | true =>
        cases w156 : c 156 with
        | true =>
          exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, and_self]⟩ hs ha
        | false =>
          cases w164 : c 164 with
          | true =>
            exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, and_self]⟩ hs ha
          | false =>
            cases w116 : c 116 with
            | true =>
              exact k1 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, and_self]⟩ hs ha
            | false =>
              exact k2 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w156, w164, w116, and_self]⟩ hs ha
      | false =>
        cases w154 : c 154 with
        | true =>
          exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, and_self]⟩ hs ha
        | false =>
          cases w160 : c 160 with
          | true =>
            exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, and_self]⟩ hs ha
          | false =>
            cases w112 : c 112 with
            | true =>
              cases w151 : c 151 with
              | true =>
                exact k3 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, and_self]⟩ hs ha
              | false =>
                exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, w151, and_self]⟩ hs ha
            | false =>
              exact k4 c ⟨[(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w150, w134, w144, w148, w124, w130, w154, w160, w112, and_self]⟩ hs ha

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
