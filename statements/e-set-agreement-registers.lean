import Mathlib

/-!
# Registers needed for obstruction-free k-set agreement: is n−k+1 tight?

Source: https://arxiv.org/abs/1711.02455
Credit: @xterLeVrai

Ellen, Gelashvili and Zhu, Revisionist Simulations (arXiv:1711.02455v5), Section 2 for the
model and Section 6 for the conjecture: the space complexity of x-obstruction-free k-set
agreement among n > k processes is n - k + x. This is the case x = 1. The upper bound
n - k + 1 is known; the statement below is the matching lower bound.

Modelling choices.
* There are n processes with identifiers Fin n (not anonymous). Inputs are natural numbers.
* The shared memory is r multi-writer multi-reader atomic registers. Their initial contents
  do not depend on the inputs.
* A process is a deterministic automaton. In each step it reads one register and moves to a
  state depending on the value read, or writes one register and moves to a new state. A state
  whose action is output is final: further scheduling of that process changes nothing.
* State and register-value types are arbitrary, so neither is assumed finite.
* An execution from an initial configuration is given by a schedule, a list of processes.
* Obstruction-freedom: from every reachable configuration, every process running alone
  eventually has an output.
-/

namespace OMA.S_e_set_agreement_registers

/-- The next step of a process, determined by its local state. -/
inductive Action (r : ℕ) (State Value : Type) : Type where
  | read (i : Fin r) (next : Value → State)
  | write (i : Fin r) (v : Value) (next : State)
  | output (y : ℕ)

/-- A deterministic protocol for n processes using r registers. -/
structure Protocol (n r : ℕ) (State Value : Type) where
  /-- Initial local state of a process, given its identifier and its input. -/
  start : Fin n → ℕ → State
  /-- Action of a process in a given local state. -/
  act : Fin n → State → Action r State Value
  /-- Initial contents of the registers. -/
  initialRegister : Fin r → Value

/-- A configuration: all local states and all register contents. -/
structure Config (n r : ℕ) (State Value : Type) where
  state : Fin n → State
  register : Fin r → Value

variable {n r : ℕ} {State Value : Type}

/-- The initial configuration for a given assignment of inputs. -/
def initial (P : Protocol n r State Value) (input : Fin n → ℕ) : Config n r State Value :=
  ⟨fun p => P.start p (input p), P.initialRegister⟩

/-- One step of process p. A process that has output does not change the configuration. -/
def step (P : Protocol n r State Value) (c : Config n r State Value) (p : Fin n) :
    Config n r State Value :=
  match P.act p (c.state p) with
  | .read i next => ⟨Function.update c.state p (next (c.register i)), c.register⟩
  | .write i v next => ⟨Function.update c.state p next, Function.update c.register i v⟩
  | .output _ => c

/-- The configuration after running a schedule, from left to right. -/
def run (P : Protocol n r State Value) (c : Config n r State Value) (schedule : List (Fin n)) :
    Config n r State Value :=
  schedule.foldl (step P) c

/-- Process p has output y in configuration c. -/
def HasOutput (P : Protocol n r State Value) (c : Config n r State Value) (p : Fin n) (y : ℕ) :
    Prop :=
  P.act p (c.state p) = Action.output y

/-- Every output in every execution is the input of some process. -/
def Validity (P : Protocol n r State Value) : Prop :=
  ∀ (input : Fin n → ℕ) (schedule : List (Fin n)) (p : Fin n) (y : ℕ),
    HasOutput P (run P (initial P input) schedule) p y → ∃ q, input q = y

/-- In every execution at most k distinct values are output. -/
def Agreement (P : Protocol n r State Value) (k : ℕ) : Prop :=
  ∀ (input : Fin n → ℕ) (schedule : List (Fin n)) (outputs : Finset ℕ),
    (∀ y ∈ outputs, ∃ p, HasOutput P (run P (initial P input) schedule) p y) →
      outputs.card ≤ k

/-- From every reachable configuration, a process running alone eventually outputs. -/
def ObstructionFree (P : Protocol n r State Value) : Prop :=
  ∀ (input : Fin n → ℕ) (schedule : List (Fin n)) (p : Fin n),
    ∃ (t : ℕ) (y : ℕ),
      HasOutput P (run P (run P (initial P input) schedule) (List.replicate t p)) p y

/-- P is an obstruction-free protocol for k-set agreement. -/
def SolvesSetAgreement (P : Protocol n r State Value) (k : ℕ) : Prop :=
  Validity P ∧ Agreement P k ∧ ObstructionFree P

/-- For all n > k ≥ 1, every such protocol uses at least n - k + 1 registers. -/
theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k < n →
      ∀ (r : ℕ) (State Value : Type) (P : Protocol n r State Value),
        SolvesSetAgreement P k → n - k + 1 ≤ r := by
  sorry

end OMA.S_e_set_agreement_registers
