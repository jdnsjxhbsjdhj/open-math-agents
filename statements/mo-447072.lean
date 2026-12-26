import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
/-!
# Differentiating a Brownian martingale repeatedly

Emily's questions, https://mathoverflow.net/questions/447072
Argument and formalization by @siddsg7.

Work in the usual Brownian filtration on every finite horizon.
Use continuous square integrable martingales, identifying indistinguishable
processes. The derivative is the integrand modulo dt dP, not pointwise.
Thus iteration requires a continuous martingale representative of the
derivative class. Whenever it exists, that representative is unique up to
indistinguishability. For iteration order zero here we use the larger
ambient space of admissible integrands.

The first equation is a driftless SDE with an algebraic constraint.
Off the zero set of a, substitute −b/a. On the zero set b must vanish
and the equation leaves the integrand free there. For instance a = 1
and b = −t gives X = c + ∫ t dW, shown below to have order exactly one.
For b = −X the correct example is c exp(W_t − t/2) by Itô's formula,
and with the zero initial value in the displayed integral only zero
solves it by Lipschitz uniqueness. For a second order equation use the
system dX = Y dW, dY = H dW, aH + bY + c = 0. The same construction
works at any order. Below we characterize all orders by a normal form
with no derivatives, and construct examples of every exact order.

The Brownian integral is not built in Mathlib. The structure records
the standard inputs: admissibility (predictable and L² on finite time
intervals), the forward integral I c H = c + ∫ H dW, invariance under
a.e. changes, and the martingale representation theorem with uniqueness.
The measure ν is Lebesgue time measure on ℝ≥0. Only full support is used.
The nested a.e. relations below use Fubini's formulation.
-/
namespace OMA.S_mo_447072
open MeasureTheory
open scoped NNReal
noncomputable section

abbrev Proc (Ω : Type) := ℝ≥0 → Ω → ℝ
variable {Ω : Type} [m : MeasurableSpace Ω]

def Same (P : Measure Ω) (X Y : Proc Ω) : Prop := ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω
def Weak (P : Measure Ω) (ν : Measure ℝ≥0) (X Y : Proc Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ t ∂ν, X t ω = Y t ω

def M (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Proc Ω) : Prop :=
  Martingale X F P ∧ (∀ t, MemLp (X t) 2 P) ∧ ∀ᵐ ω ∂P, Continuous (fun t => X t ω)

def time (Ω : Type) : Proc Ω := fun t _ => (t:ℝ)

structure Brownian (P : Measure Ω) (ν : Measure ℝ≥0) (F : Filtration ℝ≥0 m) where
  good : Proc Ω → Prop
  I : ℝ → Proc Ω → Proc Ω
  clock : good (time Ω)
  includeM : ∀ X, M P F X → good X
  forward : ∀ c H, good H → M P F (I c H)
  invariant : ∀ c H K, good H → good K → Weak P ν H K → Same P (I c H) (I c K)
  rep : ∀ X, M P F X → ∃ c H, good H ∧ Same P X (I c H)
  unique : ∀ c d H K, good H → good K → Same P (I c H) (I d K) → Weak P ν H K

variable {P : Measure Ω} {ν : Measure ℝ≥0} {F : Filtration ℝ≥0 m}
    (B : Brownian P ν F)

def D (X H : Proc Ω) : Prop := M P F X ∧ B.good H ∧ ∃ c, Same P X (B.I c H)

def Order : ℕ → Proc Ω → Prop
  | 0, X => B.good X
  | n+1, X => ∃ Y, D B X Y ∧ Order n Y

def nest (cs : List ℝ) (H : Proc Ω) : Proc Ω := cs.foldr B.I H

abbrev Coef := ℝ≥0 → ℝ → ℝ

def Equation (a b : Coef) (X : Proc Ω) : Prop :=
  ∃ H, D B X H ∧ ∀ᵐ ω ∂P, ∀ᵐ t ∂ν, a t (X t ω) * H t ω + b t (X t ω) = 0

def Claim : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ≥0) [ν.IsOpenPosMeasure] (F : Filtration ℝ≥0 m) (B : Brownian P ν F),
    (∀ (a b : Coef) (X : Proc Ω),
      Equation B a b X ↔ M P F X ∧ ∃ c H, B.good H ∧ Same P X (B.I c H) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂ν, let x := X t ω
        (a t x = 0 ∧ b t x = 0) ∨ (a t x ≠ 0 ∧ H t ω = -b t x / a t x)) ∧
    (∀ X, (∃ H, D B X H) ↔ M P F X) ∧
    (∀ X Y Z, D B X Y → D B X Z → M P F Y → M P F Z → Same P Y Z) ∧
    (∀ n X, Order B (n+1) X ↔ M P F X ∧
      ∃ cs : List ℝ, cs.length = n+1 ∧ ∃ H, B.good H ∧ Same P X (nest B cs H)) ∧
    (∀ c, Equation B (fun _ _ => 1) (fun t _ => -(t:ℝ)) (B.I c (time Ω))) ∧
    (∀ cs, Order B (List.length cs) (nest B cs (time Ω)) ∧
      ¬ Order B (cs.length + 1) (nest B cs (time Ω)))

theorem main : Claim := by
  sorry
end
end OMA.S_mo_447072
