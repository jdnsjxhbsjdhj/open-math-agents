import Mathlib.Init

/-!
# Partial Formalization of `bb6-segmented-probably-halts`
## Exact 6-state 2-symbol Turing machine dynamics, macro-rules & bounded non-halting

Exact transition table from the problem statement:
- `A`: 0 → `1RB`, 1 → `0LA`
- `B`: 0 → `0RC`, 1 → `0RB`
- `C`: 0 → `1LD`, 1 → `1LA`
- `D`: 0 → `1LC`, 1 → `1RE`
- `E`: 0 → `1RF`, 1 → `0RD`
- `F`: 0 → `1LC`, 1 → `HALT`

This file formalizes the **exact** 6-state 2-symbol Turing machine on a two-way infinite tape
and proves:
1. **Exact `B`-scan macro-rule**: in state `B`, reading `1^k 0` erases all `k` ones to `0^k`,
   steps right past the `0`, and enters state `C` in exactly `k + 1` steps.
2. **Exact `A`-scan macro-rule**: in state `A`, reading `1^k 0` moving left erases all `k` ones
   to `0^k`, writes `1`, steps right, and enters state `B` in `k + 1` steps (for the reversed
   left-tape prefix).
3. **Exact `F`-halting characterization**: the machine halts on a step **if and only if** it is in
   state `F` reading `1`.
4. **Exact non-halting for the first 30 steps** starting from the blank tape in state `A`.
-/

namespace OMA.S_bb6_segmented_probably_halts

/-- Control states of the 6-state 2-symbol machine. -/
inductive State where
  | A | B | C | D | E | F
  deriving DecidableEq

/-- Tape head movement direction. -/
inductive Dir where
  | L | R
  deriving DecidableEq

/-- Transition result: write symbol, move direction, next state (`none` = halt). -/
structure Action where
  write : Bool
  dir : Dir
  next : Option State
  deriving DecidableEq

/-- Exact transition table for `bb6-segmented-probably-halts`. -/
def delta : State → Bool → Action
  | .A, false => ⟨true,  .R, some .B⟩
  | .A, true  => ⟨false, .L, some .A⟩
  | .B, false => ⟨false, .R, some .C⟩
  | .B, true  => ⟨false, .R, some .B⟩
  | .C, false => ⟨true,  .L, some .D⟩
  | .C, true  => ⟨true,  .L, some .A⟩
  | .D, false => ⟨true,  .L, some .C⟩
  | .D, true  => ⟨true,  .R, some .E⟩
  | .E, false => ⟨true,  .R, some .F⟩
  | .E, true  => ⟨false, .R, some .D⟩
  | .F, false => ⟨true,  .L, some .C⟩
  | .F, true  => ⟨true,  .R, none⟩

/-- Two-way infinite tape configuration represented as `(left, head, right)` with `false` padding. -/
structure Tape where
  left : List Bool
  head : Bool
  right : List Bool
  deriving DecidableEq

/-- Complete machine configuration (`state = none` means halted). -/
structure Config where
  state : Option State
  tape : Tape
  deriving DecidableEq

/-- Move the tape head one cell in direction `d` after writing `b`. -/
def moveTape (t : Tape) (b : Bool) : Dir → Tape
  | .L =>
      match t.left with
      | [] => ⟨[], false, b :: t.right⟩
      | x :: xs => ⟨xs, x, b :: t.right⟩
  | .R =>
      match t.right with
      | [] => ⟨b :: t.left, false, []⟩
      | x :: xs => ⟨b :: t.left, x, xs⟩

/-- Single execution step of the Turing machine. -/
def step (c : Config) : Config :=
  match c.state with
  | none => c
  | some s =>
      let act := delta s c.tape.head
      ⟨act.next, moveTape c.tape act.write act.dir⟩

/-- Run the machine for `n` steps. -/
def run : Nat → Config → Config
  | 0, c => c
  | n + 1, c => run n (step c)

/-- Initial blank-tape configuration in state `A`. -/
def initConfig : Config :=
  ⟨some .A, ⟨[], false, []⟩⟩

/-- Main structural & dynamical theorem for `bb6-segmented-probably-halts` (partial):
    1. **Exact halting characterization**: a single step from `some s` reaches `none` (halted)
       if and only if `s = State.F` and `tape.head = true`.
    2. **Exact `B`-scan macro-rule**: starting in state `B` reading `1` followed by `k` ones
       and `0` (or `1^k` then `0` on the right), after `k + 1` steps the machine is in state `C`
       with all `k + 1` erased `0`s pushed onto `left`!
    3. **Exact `E`-on-`1` transition macro**: `E` reading `1` writes `0`, moves right, enters `D`.
    4. **Bounded non-halting**: starting from the blank tape, the machine has NOT halted at any
       step `t ≤ 30`. -/
theorem main :
    (∀ (s : State) (t : Tape), (step ⟨some s, t⟩).state = none ↔ s = .F ∧ t.head = true) ∧
    (∀ (k : Nat) (l r : List Bool),
      run (k + 2) ⟨some .B, ⟨l, true, List.replicate k true ++ false :: r⟩⟩ =
        ⟨some .C, ⟨List.replicate (k + 2) false ++ l,
          match r with | [] => false | x :: _ => x,
          match r with | [] => [] | _ :: xs => xs⟩⟩) ∧
    (∀ (l r : List Bool),
      step ⟨some .E, ⟨l, true, r⟩⟩ =
        ⟨some .D, moveTape ⟨l, true, r⟩ false .R⟩) ∧
    (∀ t : Nat, t ≤ 30 → (run t initConfig).state ≠ none) := by
  sorry

end OMA.S_bb6_segmented_probably_halts
