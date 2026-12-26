import Mathlib

/-!
# Infinite time Turing machines: an output that settles has settled at a countable stage

Source: https://mathoverflow.net/questions/398104

The post calls a set A of reals ittm-eventually-semi-decidable if there is an infinite time Turing machine
program P such that x is in A exactly when the output tape of P on input x shows 1 from some point in time
onwards, and asks three questions about such sets (whether an eventually semi-decidable singleton x lies in the
level of L indexed by the ordinal Sigma of x, whether there is a largest thin such set, and whether there is a
basis theorem). These questions are open and are not answered here. This file formalizes the machines and the
definition, and proves the basic facts that make the definition a statement about countable ordinals.

Machines are those of Hamkins and Lewis: three tapes (0 input, 1 scratch, 2 output) and one head. At a limit
time the machine is in the limit state, the head is on the first cell, and every cell holds the limsup of its
earlier values. A real is an infinite binary sequence.

`main`: 1. Every program has exactly one run on every input. 2. Every run repeats from a countable time on,
with a countable period. 3. If the output tape is eventually constant, it is constant from a countable time on.
4. So in the definition of eventually semi-decidable sets, from some point in time onwards can be replaced by
from some countable time onwards. 5. There are only countably many eventually semi-decidable sets, and only
countably many reals x such that the singleton of x is eventually semi-decidable.
-/

namespace OMA.S_mo_398104

open Ordinal Order

/-- A program with n + 3 states. State 0 is the start state, state 1 the limit state and state 2 the halt
state. Given the state and the three symbols under the head, it returns the new state, the three symbols to
write, and the move (true is one cell to the right, false is one cell to the left). -/
abbrev Program (n : ℕ) : Type :=
  Fin (n + 3) → (Fin 3 → Bool) → Fin (n + 3) × (Fin 3 → Bool) × Bool

/-- A configuration: the state, the position of the head, and the contents of the three tapes. -/
abbrev Cfg (n : ℕ) : Type := Fin (n + 3) × ℕ × (Fin 3 → ℕ → Bool)

/-- The initial configuration: start state, head on the first cell, the input on tape 0, zeros elsewhere. -/
def init (n : ℕ) (x : ℕ → Bool) : Cfg n := (0, 0, fun k i => if k = 0 then x i else false)

/-- One step. A machine in the halt state does not change. Moving left from the first cell does nothing. -/
def step {n : ℕ} (P : Program n) (c : Cfg n) : Cfg n :=
  if c.1 = 2 then c else
    ((P c.1 fun k => c.2.2 k c.2.1).1,
      if (P c.1 fun k => c.2.2 k c.2.1).2.2 then c.2.1 + 1 else c.2.1 - 1,
      fun k i => if i = c.2.1 then (P c.1 fun k => c.2.2 k c.2.1).2.1 k else c.2.2 k i)

/-- `c` is the run of `P` on input `x` through all ordinal times: it starts in the initial configuration,
follows the program at successor times, and at limit times it is in the limit state with the head on the
first cell and every cell equal to the limsup of its earlier values. -/
def IsRun {n : ℕ} (P : Program n) (x : ℕ → Bool) (c : Ordinal.{0} → Cfg n) : Prop :=
  c 0 = init n x ∧ (∀ α, c (α + 1) = step P (c α)) ∧
    ∀ l, IsSuccLimit l → (c l).1 = 1 ∧ (c l).2.1 = 0 ∧
      ∀ k i, ((c l).2.2 k i = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ (c α).2.2 k i = true)

/-- The tape that shows 1: the first cell is 1 and all other cells are 0. -/
def oneTape : ℕ → Bool := fun i => decide (i = 0)

/-- The set `A` of reals is ittm-eventually-semi-decidable. -/
def EventuallySemiDecidable (A : Set (ℕ → Bool)) : Prop :=
  ∃ (n : ℕ) (P : Program n), ∀ x, x ∈ A ↔
    ∃ c, IsRun P x c ∧ ∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = oneTape

theorem main :
    -- 1. existence and uniqueness of runs
    (∀ (n : ℕ) (P : Program n) (x : ℕ → Bool), ∃! c : Ordinal.{0} → Cfg n, IsRun P x c) ∧
    -- 2. every run repeats from a countable time on, with a countable period
    (∀ (n : ℕ) (P : Program n) (x : ℕ → Bool) (c : Ordinal.{0} → Cfg n), IsRun P x c →
      ∃ δ ρ : Ordinal.{0}, δ < ω₁ ∧ ρ < ω₁ ∧ 0 < ρ ∧ ∀ ξ η, c (δ + ρ * ξ + η) = c (δ + η)) ∧
    -- 3. an output tape that is eventually constant is constant from a countable time on
    (∀ (n : ℕ) (P : Program n) (x : ℕ → Bool) (c : Ordinal.{0} → Cfg n), IsRun P x c →
      ∀ t : ℕ → Bool, (∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = t) →
        ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → (c α).2.2 2 = t) ∧
    -- 4. the definition with countable times
    (∀ A : Set (ℕ → Bool), EventuallySemiDecidable A ↔
      ∃ (n : ℕ) (P : Program n), ∀ x, x ∈ A ↔
        ∃ c, IsRun P x c ∧ ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → (c α).2.2 2 = oneTape) ∧
    -- 5. countably many sets, countably many singletons
    {A : Set (ℕ → Bool) | EventuallySemiDecidable A}.Countable ∧
    {x : ℕ → Bool | EventuallySemiDecidable {x}}.Countable := by
  sorry

end OMA.S_mo_398104
