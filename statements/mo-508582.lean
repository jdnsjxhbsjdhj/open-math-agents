import Mathlib

/-!
# Programs whose non-halting is unprovable, for one theory, for a sequence of theories, and for the busy beaver function

Source: https://mathoverflow.net/questions/508582
Credit: @Kay0k1

The post recalls that for a sound computable theory T there is a u such that T proves the value of BB(n) for no n ≥ u, and
that machines are known whose non-halting is not provable in a given strong theory.  These machines search for a contradiction
in the theory.  main proves the general facts behind this, with programs in place of Turing machines.

* A program is a code c : Nat.Partrec.Code of Mathlib, run on the input 0.
* A theory enters only through the set of its theorems of a given form, for example the set of programs that it proves not to
  halt.  For a computable theory such a set is recursively enumerable, which is REPred in Mathlib.
* encode c is the number of the program c.  It is used as the size of c in the busy beaver function BB.
-/

namespace OMA.S_mo_508582

open Nat.Partrec (Code)

/-- The program c halts on the input 0. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

/-- The least number of steps in which c halts on the input 0, and 0 if c does not halt. -/
noncomputable def time (c : Code) : ℕ := sInf {k | (Code.evaln k c 0).isSome}

/-- The largest running time of a halting program with number at most n. -/
noncomputable def BB (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun i => time (Denumerable.ofNat Code i)

theorem main :
    -- a computable construction.  If e enumerates the programs that a theory proves not to halt, then f e is a program
    -- that halts if and only if the theory proves that f e does not halt
    (∃ f : Code → Code, Computable f ∧
      ∀ e : Code, Halts (f e) ↔ (e.eval (Encodable.encode (f e))).Dom) ∧
    -- one theory.  Let N and H be the sets of programs that it proves not to halt and to halt.  If N is recursively
    -- enumerable, the theory proves all true halting statements and is consistent, then some program does not halt and the
    -- theory does not prove this
    (∀ N H : Set Code, REPred (fun c => c ∈ N) → (∀ c, Halts c → c ∈ H) → (∀ c, ¬ (c ∈ N ∧ c ∈ H)) →
      ∃ c, ¬ Halts c ∧ c ∉ N) ∧
    -- a sequence of stronger and stronger theories.  If the theorems are uniformly enumerable and all theories are correct
    -- about non-halting, then one program works for all of them
    (∀ N : ℕ → Set Code, REPred (fun p : ℕ × Code => p.2 ∈ N p.1) → (∀ i, ∀ c ∈ N i, ¬ Halts c) →
      ∃ c, ¬ Halts c ∧ ∀ i, c ∉ N i) ∧
    -- the busy beaver function.  If a theory proves only true upper bounds BB n ≤ k, then from some u on it proves none
    (∀ B : Set (ℕ × ℕ), REPred (fun p => p ∈ B) → (∀ p ∈ B, BB p.1 ≤ p.2) → ∃ u, ∀ n, u ≤ n → ∀ k, (n, k) ∉ B) := by
  sorry

end OMA.S_mo_508582
