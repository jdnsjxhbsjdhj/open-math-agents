import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
Splits `OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1` into 4 disjoint sub-cubes by branching on central positions
`126` and then `158` (when `c 126 = true`) / `148` (when `c 126 = false`).
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-- Part 1: `c 126 = true, c 158 = true`. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, true), (158, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 2: `c 126 = true, c 158 = false`. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, true), (158, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 3: `c 126 = false, c 148 = true`. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, false), (148, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Part 4: `c 126 = false, c 148 = false`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, false), (148, false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro k1 k2 k3 k4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have w128 : c 128 = true := hq (128, true) (by decide)
  have w136 : c 136 = true := hq (136, true) (by decide)
  have w137 : c 137 = false := hq (137, false) (by decide)
  have w138 : c 138 = false := hq (138, false) (by decide)
  have w139 : c 139 = false := hq (139, false) (by decide)
  have w140 : c 140 = false := hq (140, false) (by decide)
  have w141 : c 141 = false := hq (141, false) (by decide)
  have w142 : c 142 = false := hq (142, false) (by decide)
  have w150 : c 150 = true := hq (150, true) (by decide)
  cases w126 : c 126 with
  | true =>
    cases w158 : c 158 with
    | true =>
      exact k1 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, true), (158, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, w126, w158, and_self]⟩ ha
    | false =>
      exact k2 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, true), (158, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, w126, w158, and_self]⟩ ha
  | false =>
    cases w148 : c 148 with
    | true =>
      exact k3 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, false), (148, true)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, w126, w148, and_self]⟩ ha
    | false =>
      exact k4 c ⟨[(128, true), (136, true), (137, false), (138, false), (139, false), (140, false), (141, false), (142, false), (150, true), (126, false), (148, false)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, w128, w136, w137, w138, w139, w140, w141, w142, w150, w126, w148, and_self]⟩ ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
