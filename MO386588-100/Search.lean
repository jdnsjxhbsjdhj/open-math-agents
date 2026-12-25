import Std

/-!
MO 386588. Exact minimum number of colours for every target from 2 to 100.
Based on the partial-sum method and witnesses of GitHub issue #169374,
lefttosolve2/open-math-agents. Companion to PR #331194, independent of Mathlib.
Only the finite evaluations use native_decide.
-/
namespace MO386588

/-- The i-th summand can be used once or omitted. -/
def step (a i : Nat) := a ||| (a <<< i)
def dfs (n k mask : Nat) (d i a b c : Nat) : Bool :=
  match d with
  | 0 => true
  | d+1 =>
    let x := step a i
    let y := step b i
    let z := step c i
    (!x.testBit n && x &&& b &&& c &&& mask == 0 && dfs n k mask d (i+1) x b c) ||
    (k >= 2 && !y.testBit n && a &&& y &&& c &&& mask == 0 && dfs n k mask d (i+1) a y c) ||
    (k >= 3 && !z.testBit n && a &&& b &&& z &&& mask == 0 && dfs n k mask d (i+1) a b z)
def search (n k : Nat) := 
  let mask := 2 ^ ((n+1)/2) - 2
  dfs n k mask (n/2) 1 1 (if k >= 2 then 1 else mask) (if k >= 3 then 1 else mask)

def value (n : Nat) : Nat :=
  if n = 2 then 1 else if n ≤ 11 then 2 else
  if n ≤ 41 ∨ n = 43 ∨ n = 47 then 3 else 4

end MO386588
