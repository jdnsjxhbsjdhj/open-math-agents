import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Detecting dependence of two binary vectors

For n = 2 in the question, any two distinct vectors in {-1,1}² that have
an integer linear dependence are opposite. Consequently the single
coefficient vector (1,1) detects every dependence in this case.

Source: https://mathoverflow.net/questions/115479
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_115479

namespace Tests

/-- Boolean entries encode signs. Rows are indexed by coordinates, columns
by the ordered input vectors. Coefficients are integers throughout. -/
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Test (n : ℕ) := Fin n → ℤ
variable {n : ℕ}

def signs (u : Row n) (i : Fin n) : ℚ := if u i then 1 else -1

def zeros (k : Test n) : Set (Row n) :=
  {u | ∑ i, (k i : ℚ) * signs u i = 0}

def Separates (S : Set (Row n)) : Prop :=
  ∀ i j : Fin n, (∀ u ∈ S, u i = u j) → i = j

def Universal (F : Finset (Test n)) : Prop :=
  (∀ k ∈ F, k ≠ 0) ∧ ∀ M : Fin n → Row n, Function.Injective (fun i r => M r i) →
    (∃ k : Test n, k ≠ 0 ∧ Set.range M ⊆ zeros k) →
    ∃ k ∈ F, Set.range M ⊆ zeros k

/-- Nonempty maximal zero sets on the sign cube. -/
def Section (S : Set (Row n)) : Prop :=
  S.Nonempty ∧ (∃ k : Test n, k ≠ 0 ∧ zeros k = S) ∧
  ∀ k : Test n, k ≠ 0 → S ⊆ zeros k → zeros k ⊆ S

noncomputable def sections (n : ℕ) : Finset (Set (Row n)) := by
  classical
  exact Finset.univ.filter Section

noncomputable def eligible (n : ℕ) : Finset (Set (Row n)) := by
  classical
  exact (sections n).filter Separates

/-- Count cube sections in the affine chart with leading coordinate +1.
Each such section is the zero set of an integer affine form on a d-cube. -/
noncomputable def h (d : ℕ) : ℕ := by
  classical
  exact ((sections (d+1)).image fun S => {u ∈ S | u 0 = true}).card

end Tests

theorem main : ∀ a b c d k l : ℤ,
    (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) →
    (a ≠ c ∨ b ≠ d) → (k ≠ 0 ∨ l ≠ 0) →
    k * a + l * c = 0 → k * b + l * d = 0 →
    a + c = 0 ∧ b + d = 0 := by sorry

end OMA.S_mo_115479
