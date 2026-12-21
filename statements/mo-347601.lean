import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Roots of a two-term polynomial

In the original polynomial from the question, take n = 2 with α₁ = α₂ = a
and β₁ = β₂ = b. This identifies all roots in that special case, for the
question's positive real x. The original displayed polynomial is used here.

Source: https://mathoverflow.net/questions/347601
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_347601

namespace Inverse

open Polynomial
variable {n : ℕ}
noncomputable section

def poles (b : Fin n → ℝ) : ℝ[X] := ∏ j, (X - C (b j))

def cofactor (b : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (b j))

/-- The monic normalization of the polynomial in the question. -/
def normalized (a b : Fin n → ℝ) (x : ℝ) : ℝ[X] :=
  poles b + ∑ i, C (a i / (n*x)) * cofactor b i

def original (a b : Fin n → ℝ) (x t : ℝ) : ℝ :=
  ∑ i, (b i - a i / x - t) * ∏ j ∈ Finset.univ.erase i, (b j - t)

def recover (F : ℝ[X]) (b : Fin n → ℝ) (x : ℝ) (i : Fin n) : ℝ :=
  n*x * F.eval (b i) / (cofactor b i).eval (b i)

end

end Inverse

theorem main : ∀ a b x t : ℝ, 0 < x →
    ((b - a / x - t) * (b - t) + (b - a / x - t) * (b - t) = 0 ↔
      t = b ∨ t = b - a / x) := by sorry

end OMA.S_mo_347601
