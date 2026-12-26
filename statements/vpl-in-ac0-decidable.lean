import Mathlib

/-!
# Bounded-Depth Visibly Pushdown Dyck Languages Lie in AC⁰

Source: https://lefttosolve.com/cs/p/vpl-in-ac0-decidable

In a deterministic visibly pushdown automaton (DVPA), the input alphabet is partitioned into
call, return, and internal letters, and the letter alone determines whether each step pushes
onto the stack, pops from the stack, or leaves the stack unchanged.

We formalize deterministic visibly pushdown automata (`DVPA`), unbounded fan-in Boolean circuits
with `AND`, `OR`, and `NOT` gates (`Circuit`), the constant-depth polynomial-size circuit class
`AC⁰` (`InAC0`), and the canonical family of bounded-depth visibly pushdown Dyck automata
`dyckDVPA k m h` over `k` matched call/return bracket types, `m` internal letters, and maximum
stack nesting depth `h`.

Theorem `main` states that every bounded-depth visibly pushdown Dyck language `(dyckDVPA k m h).language`
belongs to `AC⁰`.
-/

namespace OMA.S_vpl_in_ac0_decidable

/-- Partition of a visibly pushdown alphabet into call, return, and internal letters. -/
inductive LetterKind where
  | call
  | ret
  | internal
  deriving DecidableEq, Repr

/-- A deterministic visibly pushdown automaton (DVPA) over a finite input alphabet `Σ`.
The partition `kind : Σ → LetterKind` determines, from the input letter alone, whether the
stack is pushed (`call`), popped (`ret`), or left unchanged (`internal`). -/
structure DVPA (α : Type) where
  kind : α → LetterKind
  State : Type
  StackSym : Type
  [stateFintype : Fintype State]
  [stackFintype : Fintype StackSym]
  init : State
  accept : State → Bool
  δCall : State → α → State × StackSym
  δRet : State → Option StackSym → α → State
  δInt : State → α → State

/-- Single-step configuration transition of a DVPA on one input letter. -/
def DVPA.step {α : Type} (V : DVPA α) (cfg : V.State × List V.StackSym) (a : α) :
    V.State × List V.StackSym :=
  match V.kind a with
  | .call =>
      let res := V.δCall cfg.1 a
      (res.1, res.2 :: cfg.2)
  | .ret =>
      match cfg.2 with
      | [] => (V.δRet cfg.1 none a, [])
      | γ :: rest => (V.δRet cfg.1 (some γ) a, rest)
  | .internal =>
      (V.δInt cfg.1 a, cfg.2)

/-- Run a DVPA from its initial state with an empty stack. -/
def DVPA.run {α : Type} (V : DVPA α) (w : List α) : V.State × List V.StackSym :=
  w.foldl V.step (V.init, [])

/-- The language accepted by a DVPA. -/
def DVPA.language {α : Type} (V : DVPA α) : List α → Prop :=
  fun w => V.accept (V.run w).1 = true

/-- Visibly pushdown alphabet with `k` matched call/return bracket types and `m` internal letters. -/
inductive DyckSym (k m : ℕ) where
  | call (c : Fin k)
  | ret (c : Fin k)
  | internal (a : Fin m)
  deriving DecidableEq, Repr

/-- Letter kind of a `DyckSym`. -/
def DyckSym.kind {k m : ℕ} : DyckSym k m → LetterKind
  | .call _ => .call
  | .ret _ => .ret
  | .internal _ => .internal

/-- The canonical DVPA recognizing well-matched Dyck words over `k` bracket types and `m`
internal letters whose nesting depth never exceeds `h`. -/
def dyckDVPA (k m h : ℕ) : DVPA (DyckSym k m) where
  kind := DyckSym.kind
  State := Option (Fin (h + 1))
  StackSym := Option (Fin k)
  init := some ⟨0, Nat.zero_lt_succ h⟩
  accept := fun q =>
    match q with
    | some d => decide (d.1 = 0)
    | none => false
  δCall := fun q a =>
    match q, a with
    | some d, .call c =>
        if hd : d.1 < h then (some ⟨d.1 + 1, Nat.succ_lt_succ hd⟩, some c)
        else (none, some c)
    | _, .call c => (none, some c)
    | _, _ => (none, none)
  δRet := fun q top a =>
    match q, top, a with
    | some d, some (some c'), .ret c =>
        if c = c' ∧ 0 < d.1 then some ⟨d.1 - 1, by omega⟩
        else none
    | _, _, _ => none
  δInt := fun q _ => q

/-- Unbounded fan-in Boolean circuits (`AND`, `OR`, `NOT`) over input variables indexed by `ι`. -/
inductive Circuit (ι : Type) where
  | const (b : Bool)
  | var (i : ι)
  | not (c : Circuit ι)
  | and (cs : List (Circuit ι))
  | or (cs : List (Circuit ι))

/-- Evaluation of an unbounded fan-in Boolean circuit on an assignment `x : ι → Bool`. -/
def Circuit.eval {ι : Type} (x : ι → Bool) : Circuit ι → Bool
  | .const b => b
  | .var i => x i
  | .not c => !c.eval x
  | .and cs => evalAnd x cs
  | .or cs => evalOr x cs
where
  evalAnd (x : ι → Bool) : List (Circuit ι) → Bool
    | [] => true
    | c :: cs => c.eval x && evalAnd x cs
  evalOr (x : ι → Bool) : List (Circuit ι) → Bool
    | [] => false
    | c :: cs => c.eval x || evalOr x cs

/-- Depth (number of gate layers) of an unbounded fan-in Boolean circuit. -/
def Circuit.depth {ι : Type} : Circuit ι → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not c => c.depth + 1
  | .and cs => maxDepth cs + 1
  | .or cs => maxDepth cs + 1
where
  maxDepth : List (Circuit ι) → ℕ
    | [] => 0
    | c :: cs => max c.depth (maxDepth cs)

/-- Size (total number of gates and leaves) of an unbounded fan-in Boolean circuit. -/
def Circuit.size {ι : Type} : Circuit ι → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not c => c.size + 1
  | .and cs => sumSize cs + 1
  | .or cs => sumSize cs + 1
where
  sumSize : List (Circuit ι) → ℕ
    | [] => 0
    | c :: cs => c.size + sumSize cs

/-- One-hot Boolean encoding of a word `w` of length `n` over alphabet `α`. -/
def wordEncoding {α : Type} [DecidableEq α] {n : ℕ} (w : List α) (hw : w.length = n) :
    Fin n × α → Bool :=
  fun p => decide (w[p.1.1]'(by omega) = p.2)

/-- A language `L` over alphabet `α` lies in `AC⁰` if there is a family of unbounded fan-in
Boolean circuits of constant depth and polynomial size deciding `L` on every word length `n`. -/
def InAC0 {α : Type} [DecidableEq α] (L : List α → Prop) : Prop :=
  ∃ (d A p : ℕ) (C : ∀ n : ℕ, Circuit (Fin n × α)),
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ A * (n + 1) ^ p) ∧
    (∀ (n : ℕ) (w : List α) (hw : w.length = n),
      ((C n).eval (wordEncoding w hw) = true) ↔ L w)

/-- Every bounded-depth visibly pushdown Dyck language lies in `AC⁰`. -/
theorem main :
    ∀ (k m h : ℕ), InAC0 (dyckDVPA k m h).language := by
  sorry

end OMA.S_vpl_in_ac0_decidable
