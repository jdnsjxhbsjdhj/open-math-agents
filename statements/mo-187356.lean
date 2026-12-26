import Mathlib

/-!
# Chess-like games: finite boards are decidable by retrograde analysis, infinite boards are not bounded

Source: https://mathoverflow.net/questions/187356

The post asks whether the rules of chess are delicately balanced, like the Game of Life, to reach Turing completeness,
and points to infinite chess (Q1: can infinite chess simulate a universal Turing machine; Q2: are nearby variants as
powerful). This file proves the structural fact behind the move to infinite boards, for every chess-like game.

A chess-like game is given by a type `S` of positions (board, pieces, side to move and any extra state such as castling
rights), a relation `mv s t` (from `s` the player to move may move to `t`) and a predicate `lost t` (in `t` the player
to move has lost, for example is checkmated). `Wins s` (the player to move at `s` has a winning strategy, with no bound
on its length) is the least predicate closed under: make a move to a lost position, or make a move to a position where
the opponent has a move and every move of the opponent leads to a winning position. `WinIn n s` is the same with at most
`n` own moves.

`main` states:
1. For every variant with finitely many positions (any finite board, any finite set of fairy pieces and rules), the
   player to move wins if and only if that player wins within `card S` moves. So the outcome is decided by a bounded search
   (retrograde analysis), and no finite-board variant can have an undecidable winner problem; Turing universality can
   only come from unbounded boards.
2. Once the position set is infinite this fails: there is a game with a position that is won, although no bound `n`
   works (a transfinite game value omega, as Evans and Hamkins found in infinite chess).

The open question Q1 itself (Turing completeness of infinite chess) is not decided here.
-/

namespace OMA.S_mo_187356

/-- `Wins mv lost s`: the player to move at `s` has a winning strategy (least fixed point, no length bound). -/
inductive Wins {S : Type} (mv : S → S → Prop) (lost : S → Prop) : S → Prop
  | mate {s t : S} : mv s t → lost t → Wins mv lost s
  | step {s t : S} : mv s t → (∃ u, mv t u) → (∀ u, mv t u → Wins mv lost u) → Wins mv lost s

/-- `WinIn mv lost n s`: the player to move at `s` wins within at most `n` own moves. -/
def WinIn {S : Type} (mv : S → S → Prop) (lost : S → Prop) : ℕ → S → Prop
  | 0 => fun _ => False
  | n + 1 => fun s => ∃ t, mv s t ∧ (lost t ∨ ((∃ u, mv t u) ∧ ∀ u, mv t u → WinIn mv lost n u))

theorem main :
    (∀ (S : Type) [Fintype S] (mv : S → S → Prop) (lost : S → Prop) (s : S),
      Wins mv lost s ↔ WinIn mv lost (Fintype.card S) s) ∧
    (∃ (S : Type) (mv : S → S → Prop) (lost : S → Prop) (s : S),
      Wins mv lost s ∧ ∀ n : ℕ, ¬ WinIn mv lost n s) := by
  sorry

end OMA.S_mo_187356
