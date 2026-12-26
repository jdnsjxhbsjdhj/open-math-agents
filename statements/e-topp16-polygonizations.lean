import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting simple polygonizations in polynomial time

Source: https://topp.openproblem.net/p16
Credit: @winsid96

TOPP 16 asks for a polynomial-time algorithm. The input is a set of planar
points, presented in an arbitrary order. No general-position assumption is made.

The source does not fix a machine model. We use unit-cost exact real arithmetic
with square root, comparisons and no floor, as in the real RAM convention of
Erickson, van der Hoog and Miltzow (https://jeffe.cs.illinois.edu/pubs/pdf/realram.pdf).
We use a sequential tape for storage. At polynomial time scales this suffices
to simulate logarithmic-word addressing by polynomial scans, and conversely a
RAM can store the visited tape cells in an array.
-/

namespace OMA.S_e_topp16_polygonizations

open scoped Classical

abbrev Point := ℝ × ℝ

/-- A connected 2-regular graph is one undirected cycle through the entire set.
The interior of each edge must miss every other closed edge. This allows a
shared endpoint but excludes crossings, overlaps and vertices inside edges. -/
def IsPolygonization {n : ℕ} (p : Fin n → Point) (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ G.Connected ∧ G.IsRegularOfDegree 2 ∧
    ∀ i j k l, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
      Disjoint (openSegment ℝ (p i) (p j)) (segment ℝ (p k) (p l))

/-- Graphs identify all choices of starting vertex and direction of travel. -/
noncomputable def polygonCount {n : ℕ} (p : Fin n → Point) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // IsPolygonization p G}

/-- A transition costs one step. Register indices and branch destinations
are literals, so a finite program uses only finitely many working registers. -/
inductive Instr where
  | left | right
  | load (dst : ℕ)
  | store (src : ℕ)
  | zero (dst : ℕ)
  | one (dst : ℕ)
  | add (dst x y : ℕ)
  | sub (dst x y : ℕ)
  | mul (dst x y : ℕ)
  | div (dst x y : ℕ)
  | sqrt (dst x : ℕ)
  | branch (x y lt ge : ℕ)
  | halt

structure State where
  pc : ℕ
  pos : ℕ
  tape : ℕ → ℝ
  reg : ℕ → ℝ

/-- Initially the tape holds n, x₀, y₀, …, xₙ₋₁, yₙ₋₁ followed by zeros. -/
noncomputable def start {n : ℕ} (p : Fin n → Point) : State :=
  let input := (n : ℝ) :: (List.ofFn fun i => [(p i).1, (p i).2]).flatten
  ⟨0, 0, fun i => input.getD i 0, fun _ => 0⟩

/-- Missing instructions and undefined operations fail permanently. Moving
left at the first cell stays there. A branch compares the contents of registers x and y. -/
noncomputable def step (code : List Instr) (current : Option State) : Option State := do
  let s ← current
  let op ← code[s.pc]?
  let next := { s with pc := s.pc + 1 }
  let put := fun i v => some { next with reg := Function.update s.reg i v }
  match op with
  | .left => some { next with pos := s.pos - 1 }
  | .right => some { next with pos := s.pos + 1 }
  | .load i => put i (s.tape s.pos)
  | .store i => some { next with tape := Function.update s.tape s.pos (s.reg i) }
  | .zero i => put i 0
  | .one i => put i 1
  | .add i x y => put i (s.reg x + s.reg y)
  | .sub i x y => put i (s.reg x - s.reg y)
  | .mul i x y => put i (s.reg x * s.reg y)
  | .div i x y => if s.reg y = 0 then none else put i (s.reg x / s.reg y)
  | .sqrt i x => if s.reg x < 0 then none else put i (Real.sqrt (s.reg x))
  | .branch x y lt ge => some { s with pc := if s.reg x < s.reg y then lt else ge }
  | .halt => some s

/-- One fixed program and polynomial work for all sizes and all enumerations
of distinct points. At halt, register zero must hold the exact integer count. -/
theorem main :
    ∃ (code : List Instr) (c d : ℕ), ∀ (n : ℕ) (p : Fin n → Point), Function.Injective p →
      ∃ (t : ℕ) (s : State), t ≤ c * (n + 1) ^ d ∧
        (step code)^[t] (some (start p)) = some s ∧
        code[s.pc]? = some Instr.halt ∧ s.reg 0 = (polygonCount p : ℝ) := by
  sorry

end OMA.S_e_topp16_polygonizations
