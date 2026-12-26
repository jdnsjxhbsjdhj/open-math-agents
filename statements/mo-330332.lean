import Mathlib

/-!
# Incompleteness obstruction to settling all questions by strong infinity axioms

Source: https://mathoverflow.net/questions/330332
Credit: @Kay0k1

The arithmetic sentence attached to a program code c says that c does not halt on input 0.
A set P of codes models the non-halting sentences certified by a theory. When the theory has a
computably enumerable list of axioms, P is computably enumerable. We prove that a sound such P
misses a true sentence, and that the same holds for the union of any computably enumerable
indexed hierarchy of sound theories, such as a scheme of stronger and stronger infinity axioms.
The statement does not formalize Ultimate L, large cardinals or provability in set theory.
-/

namespace OMA.S_mo_330332

theorem main :
    -- (1) one computably enumerable sound theory misses a true non-halting sentence
    (∀ P : Nat.Partrec.Code → Prop, REPred P →
      (∀ c, P c → ¬ (Nat.Partrec.Code.eval c 0).Dom) →
      ∃ c, ¬ (Nat.Partrec.Code.eval c 0).Dom ∧ ¬ P c) ∧
    -- (2) so does a whole computably enumerable hierarchy of sound theories
    (∀ P : ℕ → Nat.Partrec.Code → Prop,
      REPred (fun p : ℕ × Nat.Partrec.Code => P p.1 p.2) →
      (∀ n c, P n c → ¬ (Nat.Partrec.Code.eval c 0).Dom) →
      ∃ c, ¬ (Nat.Partrec.Code.eval c 0).Dom ∧ ∀ n, ¬ P n c) := by
  sorry

end OMA.S_mo_330332
