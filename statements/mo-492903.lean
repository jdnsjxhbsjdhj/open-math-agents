import Mathlib

/-!
# Two natural ordinal measures give different ordinals to the same class of functions

Source: https://mathoverflow.net/questions/492903
Credit: @Kay0k1

The post asks about an assignment of ordinals to theories, announced for the second volume of the book of Girard, which
differs from the usual one, and about the critique of the usual notion.  One usual way to attach an ordinal to a theory is to find the
least level of a hierarchy of functions which dominates all provably total functions of the theory.  The result depends on the
hierarchy.  main proves this for the class of functions of elementary growth, that is the functions which are eventually bounded by an
iterate of the function 2 ^ n.  By Parikh this is the growth of the provably total functions of elementary arithmetic.
Both hierarchies below use the same fundamental sequences, namely those of Mathlib for ordinal notations below epsilon_0.
1. The class consists exactly of the functions which are eventually bounded by a slow growing function of level below epsilon_0.
2. In the fast growing hierarchy the levels 0, 1, 2 do not dominate the class, and level 3 does.
3. In the slow growing hierarchy no level below epsilon_0 dominates the class, and level epsilon_0 does.
So the same class gets the ordinal 3 from one hierarchy and the ordinal epsilon_0 from the other one.

Scope: main is about classes of functions, and the text of Girard is not formalized.
-/

namespace OMA.S_mo_492903

open ONote

/-- The slow growing hierarchy: G 0 n = 0, G (a + 1) n = G a n + 1, and G a n = G (a[n]) n for a limit a with fundamental
sequence a[n].  The fast growing hierarchy ONote.fastGrowing of Mathlib has the same recursion pattern. -/
def slowGrowing : ONote → ℕ → ℕ
  | o =>
    match fundamentalSequence o, fundamentalSequence_has_prop o with
    | Sum.inl none, _ => fun _ => 0
    | Sum.inl (some a), h =>
      have : a < o := by rw [lt_def, h.1]; apply Order.lt_succ
      fun i => slowGrowing a i + 1
    | Sum.inr f, h => fun i =>
      have : f i < o := (h.2.1 i).2.1
      slowGrowing (f i) i
  termination_by o => o

/-- Level epsilon_0 of the slow growing hierarchy, with the towers of omegas as fundamental sequence, as in
ONote.fastGrowingε₀. -/
def slowGrowingEps (i : ℕ) : ℕ := slowGrowing ((fun a => a.oadd 1 0)^[i] 0) i

/-- Functions of elementary growth: those which are eventually bounded by an iterate of 2 ^ n. -/
def Elementary (f : ℕ → ℕ) : Prop := ∃ k : ℕ, ∀ᶠ n in Filter.atTop, f n ≤ (fun m => 2 ^ m)^[k] n

/-- H eventually bounds each function of elementary growth. -/
def Dominates (H : ℕ → ℕ) : Prop := ∀ f, Elementary f → ∀ᶠ n in Filter.atTop, f n ≤ H n

theorem main :
    (∀ f : ℕ → ℕ, Elementary f ↔ ∃ o : ONote, o.NF ∧ ∀ᶠ n in Filter.atTop, f n ≤ slowGrowing o n) ∧
    (¬ Dominates (fastGrowing 0) ∧ ¬ Dominates (fastGrowing 1) ∧ ¬ Dominates (fastGrowing 2) ∧
      Dominates (fastGrowing 3)) ∧
    ((∀ o : ONote, o.NF → ¬ Dominates (slowGrowing o)) ∧ Dominates slowGrowingEps) := by
  sorry

end OMA.S_mo_492903
