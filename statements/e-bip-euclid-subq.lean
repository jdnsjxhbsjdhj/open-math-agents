import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Truly subquadratic exact Euclidean bipartite matching in the plane

Source: https://lefttosolve.com/cs/p/e-bip-euclid-subq
Formal reference: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/RealPrograms.lean#L89
Credit: @winsid96

We follow TCS-7377, including its randomized real RAM with rational constants,
square root and ordinary signed integer arithmetic. The input consists of two
indexed families of real points. Neither distinctness nor a grid is required.
A run succeeds if its output describes any one of the optimal matchings.
-/

namespace OMA.S_e_bip_euclid_subq

open scoped Classical

abbrev Point := ℝ × ℝ

/-- Red point i is paired with blue point σ(i). Take the square root before summing. -/
noncomputable def cost {n : ℕ} (red blue : Fin n → Point) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, Real.sqrt (((red i).1 - (blue (σ i)).1) ^ 2 + ((red i).2 - (blue (σ i)).2) ^ 2)

/-- Output exactly the zero-based blue indices, in order of the red indices. -/
def Optimal {n : ℕ} (red blue : Fin n → Point) (out : Option (List ℝ)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    out = some (List.ofFn fun i => ((σ i).val : ℝ)) ∧ ∀ τ, cost red blue σ ≤ cost red blue τ

/-- Each right hand side is a single operation on registers. The operands
are register numbers, except for literal constants. -/
inductive RealOp where
  | const (q : ℚ)
  | copy (i : ℕ)
  | fromInt (i : ℕ)
  | input (addr : ℕ)
  | load (addr : ℕ)
  | coin
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | sqrt (i : ℕ)

/-- There is no conversion from real data to an integer address. -/
inductive IntOp where
  | const (z : ℤ)
  | load (addr : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | mod (i j : ℕ)

inductive Instruction where
  | setReal (dst : ℕ) (op : RealOp)
  | setInt (dst : ℕ) (op : IntOp)
  | storeReal (addr src : ℕ)
  | storeInt (addr src : ℕ)
  | ifRealLt (i j yes no : ℕ)
  | ifIntLt (i j yes no : ℕ)
  | jump (label : ℕ)
  | emit (src : ℕ)
  | halt

structure State where
  pc : ℕ := 0
  r : ℕ → ℝ := fun _ => 0
  z : ℕ → ℤ := fun _ => 0
  realMem : ℕ → ℝ := fun _ => 0
  intMem : ℕ → ℤ := fun _ => 0
  emittedRev : List ℝ := []

def address (s : State) (i : ℕ) : Option ℕ :=
  if s.z i < 0 then none else some (s.z i).toNat

noncomputable def evalReal (s : State) (input : List ℝ) (bit : Bool) : RealOp → Option ℝ
  | .const q => some (q : ℝ)
  | .copy i => some (s.r i)
  | .fromInt i => some (s.z i : ℝ)
  | .input a => (address s a).bind fun k => input[k]?
  | .load a => (address s a).map s.realMem
  | .coin => some (if bit then 1 else 0)
  | .add i j => some (s.r i + s.r j)
  | .sub i j => some (s.r i - s.r j)
  | .mul i j => some (s.r i * s.r j)
  | .div i j => if s.r j = 0 then none else some (s.r i / s.r j)
  | .sqrt i => if s.r i < 0 then none else some (Real.sqrt (s.r i))

def evalInt (s : State) : IntOp → Option ℤ
  | .const x => some x
  | .load a => (address s a).map s.intMem
  | .add i j => some (s.z i + s.z j)
  | .sub i j => some (s.z i - s.z j)
  | .mul i j => some (s.z i * s.z j)
  | .div i j => if s.z j = 0 then none else some (s.z i / s.z j)
  | .mod i j => if s.z j = 0 then none else some (s.z i % s.z j)

/-- One bit per instruction, ignored unless the instruction samples a coin.
Running out of steps, leaving the program or an invalid operation gives no result. -/
noncomputable def run (code : List Instruction) (input : List ℝ) :
    List Bool → State → Option (List ℝ)
  | [], _ => none
  | bit :: rest, s => do
    let instr ← code[s.pc]?
    let next := { s with pc := s.pc + 1 }
    match instr with
    | .halt => return s.emittedRev.reverse
    | .setReal i op =>
      let x ← evalReal s input bit op
      run code input rest { next with r := Function.update s.r i x }
    | .setInt i op =>
      let x ← evalInt s op
      run code input rest { next with z := Function.update s.z i x }
    | .storeReal a i =>
      let k ← address s a
      run code input rest { next with realMem := Function.update s.realMem k (s.r i) }
    | .storeInt a i =>
      let k ← address s a
      run code input rest { next with intMem := Function.update s.intMem k (s.z i) }
    | .ifRealLt i j yes no =>
      run code input rest { s with pc := if s.r i < s.r j then yes else no }
    | .ifIntLt i j yes no =>
      run code input rest { s with pc := if s.z i < s.z j then yes else no }
    | .jump label => run code input rest { s with pc := label }
    | .emit i => run code input rest { next with emittedRev := s.r i :: s.emittedRev }

def coords {n : ℕ} (p : Fin n → Point) : List ℝ :=
  (List.ofFn fun i => [(p i).1, (p i).2]).flatten

/-- The first integer register holds n. The read-only input is n followed by
all red coordinate pairs and then all blue pairs. Every bit tape must halt.
Count successful tapes directly to express probability at least 2/3. -/
def SolvesWithin {n : ℕ} (code : List Instruction) (red blue : Fin n → Point) (t : ℕ) : Prop :=
  let initial : State := { z := fun i => if i = 0 then (n : ℤ) else 0 }
  let input := (n : ℝ) :: (coords red ++ coords blue)
  let result := fun bits : Fin t → Bool => run code input (List.ofFn bits) initial
  (∀ bits, (result bits).isSome = true) ∧
    2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun bits => Optimal red blue (result bits)).card

/-- One finite program and one fixed improvement in the exponent work for all inputs. -/
theorem main :
    ∃ (code : List Instruction) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ red blue : Fin n → Point,
        SolvesWithin code red blue ⌊C * (n : ℝ) ^ (2 - δ)⌋₊ := by
  sorry

end OMA.S_e_bip_euclid_subq
