import Mathlib

/-!
# Iterating the supremum of stabilization times of ordinal Turing machines

Source: https://mathoverflow.net/questions/426448
Credit: @Kay0k1

Ordinal Turing machines run through all ordinals on tapes of length Ord, with inferior limits at
limit times. The post defines sigma(b) as the supremum of the stabilization times of the machines
whose oracle tape marks exactly the cells sigma(c) for c < b, asks whether this can be continued
through all ordinals to give a class S, and then considers the supremum tau(0) of the countable
ordinals eventually writable with oracle S. The theorem proves that the recursion has exactly one
solution, that it is strictly increasing, that S is a proper class, that every machine with a
bounded oracle set O is outrun by the supremum of the stabilization times relative to O, and that
tau(0) is a countable ordinal.
-/

namespace OMA.S_mo_426448

open Classical

/-- Head movements. -/
inductive Move
  | left
  | stay
  | right

/-- Ordinal Turing machines: a number `n`, and a program with states `Fin (n + 1)`. The program
reads the state and the symbols on the output, work and oracle tapes. It returns the new state,
the symbols to write on the output and work tapes, and the moves of the three heads. -/
def Machine : Type :=
  (n : ℕ) × (Fin (n + 1) × Bool × Bool × Bool →
    Fin (n + 1) × Bool × Bool × Move × Move × Move)

/-- A configuration with states `Fin (n + 1)`. -/
structure Config (n : ℕ) where
  state : Fin (n + 1)
  out : Ordinal.{0} → Bool
  work : Ordinal.{0} → Bool
  headOut : Ordinal.{0}
  headWork : Ordinal.{0}
  headOracle : Ordinal.{0}

/-- Moving a head. A head on cell zero or on a limit cell that moves left goes to cell zero. -/
noncomputable def Move.apply : Move → Ordinal.{0} → Ordinal.{0}
  | .left, h => sInf {a | h = a + 1}
  | .stay, h => h
  | .right, h => h + 1

/-- The start: state zero, blank tapes, heads on cell zero. -/
noncomputable def start (n : ℕ) : Config n :=
  ⟨0, fun _ => false, fun _ => false, 0, 0, 0⟩

/-- One step of the machine `M` with oracle `O`. -/
noncomputable def next (M : Machine) (O : Set Ordinal.{0}) (c : Config M.1) : Config M.1 :=
  let r := M.2 (c.state, c.out c.headOut, c.work c.headWork, decide (c.headOracle ∈ O))
  ⟨r.1, Function.update c.out c.headOut r.2.1, Function.update c.work c.headWork r.2.2.1,
    r.2.2.2.1.apply c.headOut, r.2.2.2.2.1.apply c.headWork, r.2.2.2.2.2.apply c.headOracle⟩

/-- Inferior limit of symbols: one if and only if the symbol is eventually one. -/
noncomputable def limBit (t : Ordinal.{0}) (f : ∀ r < t, Bool) : Bool :=
  decide (∃ s < t, ∀ r, ∀ h : r < t, s ≤ r → f r h = true)

/-- Inferior limit of states: the least state that occurs cofinally often. -/
noncomputable def limState {n : ℕ} (t : Ordinal.{0}) (f : ∀ r < t, Fin (n + 1)) : Fin (n + 1) :=
  sInf {q | ∀ s < t, ∃ r, ∃ h : r < t, s ≤ r ∧ f r h = q}

/-- Inferior limit of head positions over the times at which the state is the limit state. -/
noncomputable def limHead {n : ℕ} (t : Ordinal.{0}) (f : ∀ r < t, Fin (n + 1))
    (g : ∀ r < t, Ordinal.{0}) : Ordinal.{0} :=
  ⨆ s : Set.Iio t, sInf {x | ∃ r, ∃ h : r < t, s.1 ≤ r ∧ f r h = limState t f ∧ x = g r h}

/-- The configuration at every time. -/
noncomputable def run (M : Machine) (O : Set Ordinal.{0}) (t : Ordinal.{0}) : Config M.1 :=
  Ordinal.limitRecOn t (start M.1) (fun _ c => next M O c) fun t _ f =>
    ⟨limState t fun r h => (f r h).state,
      fun x => limBit t fun r h => (f r h).out x,
      fun x => limBit t fun r h => (f r h).work x,
      limHead t (fun r h => (f r h).state) fun r h => (f r h).headOut,
      limHead t (fun r h => (f r h).state) fun r h => (f r h).headWork,
      limHead t (fun r h => (f r h).state) fun r h => (f r h).headOracle⟩

/-- From time `a` on, the first `ω` cells of the output tape do not change. -/
def Stable (M : Machine) (O : Set Ordinal.{0}) (a : Ordinal.{0}) : Prop :=
  ∀ b, a ≤ b → ∀ m : ℕ, (run M O b).out m = (run M O a).out m

/-- The stabilization time: the successor of the least stable time, or zero. -/
noncomputable def stabTime (M : Machine) (O : Set Ordinal.{0}) : Ordinal.{0} :=
  if ∃ a, Stable M O a then sInf {a | Stable M O a} + 1 else 0

/-- The supremum of the stabilization times of all machines with oracle `O`. -/
noncomputable def supStab (O : Set Ordinal.{0}) : Ordinal.{0} :=
  ⨆ M : Machine, stabTime M O

/-- The real `x` codes the ordinal `a` as a linear order on a set of natural numbers. -/
def Codes (x : ℕ → Bool) (a : Ordinal.{0}) : Prop :=
  ∃ g : {n : ℕ // x (Nat.pair n n) = true} ≃ Set.Iio a,
    ∀ m n, x (Nat.pair m.1 n.1) = true ↔ g m ≤ g n

/-- Some machine with oracle `O` has an output that stabilizes to a code of `a`. -/
def EventuallyWritable (O : Set Ordinal.{0}) (a : Ordinal.{0}) : Prop :=
  ∃ (M : Machine) (b : Ordinal.{0}), Stable M O b ∧ Codes (fun m => (run M O b).out m) a

/-- The recursion of the post. -/
def IsSigma (σ : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∀ b, σ b = supStab (σ '' Set.Iio b)

theorem main :
    (∃! σ : Ordinal.{0} → Ordinal.{0}, IsSigma σ) ∧
    (∀ O : Set Ordinal.{0}, BddAbove O → ∀ x ∈ O, x < supStab O) ∧
    (∀ σ : Ordinal.{0} → Ordinal.{0}, IsSigma σ →
      StrictMono σ ∧ ¬ BddAbove (Set.range σ) ∧
      sSup {a | a < Ordinal.omega 1 ∧ EventuallyWritable (Set.range σ) a} < Ordinal.omega 1) := by
  sorry

end OMA.S_mo_426448
