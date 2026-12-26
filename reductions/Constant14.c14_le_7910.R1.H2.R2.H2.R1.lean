import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2
import Mathlib.Tactic

/-!
# Reduction of `Constant14.c14_le_7910.R1.H2.R2.H2` to an interpreter and a program

The parent asks for a 7910-state machine `M` that halts if and only if `𝗭𝗙𝗖` proves that `M` does not
halt. This file removes the self-reference: no machine needs a description of its own table.

The tool is a small combinator language. A program is a list `D` of terms in `FreeMagma ℕ`. The leaf
`0` is the combinator `S`, the leaf `1` is `K`, and the leaf `i + 2` is a reference to the term
`D[i]`. The product is application. A configuration is a head term followed by its pending
arguments. One step is a head reduction, and the program stops when no step is possible. The start
configuration is `D[0]` without arguments.

* `H1` (interpreter): each program with at most 200 definitions and at most 4400 leaves is executed
  by a 7910-state binary machine that is not faster than the program. `𝗭𝗙𝗖` does not occur in `H1`.
* `H2` (search program): there is one such program that searches for a stage at which each 7910-state
  machine has stopped or has a `𝗭𝗙𝗖`-proof that it does not halt. The program contains no table of a
  7910-state machine.

Proof of `main` (Busy Beaver argument): suppose that no `M` satisfies `M halts ↔ 𝗭𝗙𝗖 ⊢ ∼halts M`. Then
each machine halts or is proved not to halt, and no halting machine is proved not to halt. So the
program of `H2` stops, and its machine `A` from `H1` halts. Let `n` be the exact halting time of `A`.
The program stops in at most `n` steps, so `H2` says that `A` halts in fewer than `n` steps. This is
a contradiction.

Design for `H1`. The tape holds the argument stack and then the definitions, in prefix code with
5-bit cells, and a reference `i` is `i` digits and then an end letter. An interpreter with 61
cell-level states does the steps: the end of a term is found with a unary tally to the left of the
stack, and copies are written to the left. In two-symbol form it has 843 states. The
program text is in the transition table: state `d i` walks over a unary counter, and its transition
at the end of the counter gives token number `i`.

Design for `H2`. For `s = 1, 2, …` the program lists all 7910-state tables, simulates each one for
`s` steps, and searches for a cut derivation of `∼halts M` with depth and formula size bounded by `s`.

Credit: @bigdegenenergy
-/

namespace OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory Constant14

/-- **Interpreter.** Each combinator program with at most 200 definitions and at most 4400 leaves is
executed by a 7910-state binary machine. The machine halts if the program stops, and the program
needs no more steps than the machine. -/
def H1 : Prop :=
  let step : List (FreeMagma ℕ) → List (FreeMagma ℕ) → Option (List (FreeMagma ℕ)) :=
    fun D c => match c with
      | .mul f a :: r => some (f :: a :: r)
      | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
      | .of 1 :: x :: _ :: r => some (x :: r)
      | .of (i + 2) :: r => (D[i]?).map (· :: r)
      | _ => none
  ∀ D : List (FreeMagma ℕ), D.length ≤ 200 → (D.map FreeMagma.length).sum ≤ 4400 →
    ∃ A : BusyBeaver.Machine (Fin 2) (Fin 7910),
      ((∃ n, (Option.bind · (step D))^[n + 1] (some [.of 2]) = none) → A.IsHalting) ∧
      ∀ n, A.HaltsAfter (Machine.init []) n →
        (Option.bind · (step D))^[n + 1] (some [.of 2]) = none

/-- **Search program.** There is a program with at most 200 definitions and at most 4400 leaves that
stops if each 7910-state machine halts or is proved in `𝗭𝗙𝗖` not to halt. If it stops in at most `n`
steps, then each 7910-state machine halts in fewer than `n` steps or is proved not to halt. -/
def H2 : Prop :=
  let step : List (FreeMagma ℕ) → List (FreeMagma ℕ) → Option (List (FreeMagma ℕ)) :=
    fun D c => match c with
      | .mul f a :: r => some (f :: a :: r)
      | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
      | .of 1 :: x :: _ :: r => some (x :: r)
      | .of (i + 2) :: r => (D[i]?).map (· :: r)
      | _ => none
  ∃ D : List (FreeMagma ℕ), D.length ≤ 200 ∧ (D.map FreeMagma.length).sum ≤ 4400 ∧
    ((∀ M : BusyBeaver.Machine (Fin 2) (Fin 7910),
      M.IsHalting ∨ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)) →
      ∃ n, (Option.bind · (step D))^[n + 1] (some [.of 2]) = none) ∧
    ∀ n, (Option.bind · (step D))^[n + 1] (some [.of 2]) = none →
      ∀ M : BusyBeaver.Machine (Fin 2) (Fin 7910),
        (∃ k < n, M.HaltsAfter (Machine.init []) k) ∨
          Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

theorem main : H1 → H2 → OMA.R_Constant14_c14_le_7910_R1_H2_R2.H2 := by
  classical
  rintro h1 ⟨D, hl, hD, hc, hs⟩
  by_contra hno
  have hall : ∀ M : BusyBeaver.Machine (Fin 2) (Fin 7910),
      ¬ (M.IsHalting ↔ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)) :=
    fun M hM => hno ⟨M, hM⟩
  obtain ⟨A, hA1, hA2⟩ := h1 D hl hD
  have hdec : ∀ M : BusyBeaver.Machine (Fin 2) (Fin 7910),
      M.IsHalting ∨ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := by
    intro M
    by_contra hM
    rw [not_or] at hM
    exact hall M ⟨fun h => absurd h hM.1, fun h => absurd h hM.2⟩
  have hAh : A.IsHalting := hA1 (hc hdec)
  have hex : ∃ n, A.HaltsAfter (Machine.init []) n := (Machine.isHalting_iff_exists_haltsAt A).mp hAh
  rcases hs _ (hA2 _ (Nat.find_spec hex)) A with ⟨k, hk, hkA⟩ | hp
  · exact Nat.find_min hex hk hkA
  · exact hall A ⟨fun _ => hp, fun _ => hAh⟩

end OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1
