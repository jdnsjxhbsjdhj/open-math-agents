import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Three sets of seven numbers with many solutions of a*b*c = 1: four positive numbers in two sets

Let A, B, C have seven nonzero numbers each. Suppose that each number is in at least three solutions
of a*b*c = 1 and that the defects are at most 9. Let A and B have four positive numbers each, and let
C have three or four. The claim is that at most three points are on five lines of solutions.

* H1: C has four positive numbers.
* H2: C has three positive numbers.

The two cases are separate finite searches. Each is stated in full, with the same text as the target.
The statement of the problem is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Finset
open scoped Classical

/-- Four of the numbers are positive in each set. -/
def H1 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (A.filter (0 < ·)).card = 4 → (B.filter (0 < ·)).card = 4 → (C.filter (0 < ·)).card = 4 →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3

/-- Four of the numbers are positive in two sets, three in the last set. -/
def H2 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (A.filter (0 < ·)).card = 4 → (B.filter (0 < ·)).card = 4 → (C.filter (0 < ·)).card = 3 →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro four three A B C Q a0 b0 c0 p q r
  rcases r with r | r
  · exact three A B C Q a0 b0 c0 p q r
  · exact four A B C Q a0 b0 c0 p q r

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
