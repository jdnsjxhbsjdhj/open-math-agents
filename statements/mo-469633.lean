import Mathlib

/-!
# Under V = HOD(Ord^omega) an elementary embedding is determined by its action on ordinals

Source: https://mathoverflow.net/questions/469633
Credit: @Kay0k1

The post asks if Reinhardt and Berkeley cardinals are consistent with V = HOD(Ord^omega), that is, with the statement that
every set is definable from a countable sequence of ordinals.  main gives necessary conditions on the embeddings.

Let M be a transitive class or set that contains omega and is closed under pairs, and such that every member of M is
definable over M from an omega-sequence of ordinals that belongs to M.  For M = V this is V = HOD(Ord^omega), and j : V → V
is the embedding of a Reinhardt cardinal; for a transitive set M, j : M → M is an embedding as in the definition of a
Berkeley cardinal.

1. Two elementary embeddings of M into itself that agree on the ordinals of M are equal.
2. j is computed from its action on ordinals by an explicit rule: if x is the set defined by the formula p from the
   sequence s, then j(x) is the set defined by p from the sequence n ↦ j(s(n)).
3. A set that is definable from an omega-sequence of fixed ordinals of j is fixed by j.  So if j is not the identity, then
   some member of M is not definable over M from any omega-sequence of fixed ordinals of j, and j moves an ordinal.

By item 3 a nontrivial embedding is incompatible with V = HOD(F^omega), F the class of its fixed ordinals, although F is a
proper class for a Reinhardt embedding.

Conventions.  A sequence is a set of ordered pairs (n, a) with n a natural number.  Dfn M s x says that x is the only solution in
M of some formula with the only parameter s, evaluated in (M, membership).

Scope: the question whether such an embedding exists is not decided.
-/

namespace OMA.S_mo_469633

/-- Formulas of the language of set theory in de Bruijn style: all binds the variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment v shifted by one, with the value x for the variable 0. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure (M, membership). -/
def Sat (M : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat M p v
  | .and p q, v => Sat M p v ∧ Sat M q v
  | .all p, v => ∀ x ∈ M, Sat M p (cons x v)

/-- M is transitive, contains omega and is closed under pairs. -/
structure Dom (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  omega : Ordinal.omega0.toZFSet ∈ M

/-- x is a von Neumann ordinal. -/
def IsOrd (x : ZFSet.{0}) : Prop := ∃ a : Ordinal.{0}, x = a.toZFSet

/-- s is an omega-sequence of members of F. -/
def Seq (F : Set ZFSet.{0}) (s : ZFSet.{0}) : Prop :=
  (∀ z ∈ s, ∃ n ∈ Ordinal.omega0.toZFSet, ∃ a ∈ F, z = ZFSet.pair n a) ∧
    ∀ n ∈ Ordinal.omega0.toZFSet, ∃! a, ZFSet.pair n a ∈ s

/-- The formula p defines x in M from the parameter s. -/
def Defines (M : Set ZFSet.{0}) (p : Fm) (s x : ZFSet.{0}) : Prop :=
  x ∈ M ∧ ∀ y ∈ M, (Sat M p (cons y fun _ => s) ↔ y = x)

/-- x is definable in M from the parameter s. -/
def Dfn (M : Set ZFSet.{0}) (s x : ZFSet.{0}) : Prop := ∃ p : Fm, Defines M p s x

/-- Each member of M is definable in M from an omega-sequence in M of ordinals: V = HOD(Ord^omega) holds in M. -/
def VHod (M : Set ZFSet.{0}) : Prop := ∀ x ∈ M, ∃ s ∈ M, Seq {a | IsOrd a} s ∧ Dfn M s x

/-- j is an elementary embedding of M into itself. -/
def Elem (M : Set ZFSet.{0}) (j : ZFSet.{0} → ZFSet.{0}) : Prop :=
  (∀ x ∈ M, j x ∈ M) ∧ ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ Sat M p fun n => j (v n))

theorem main :
    ∀ M : Set ZFSet.{0}, Dom M → VHod M →
      -- an elementary embedding is determined by its action on ordinals
      (∀ j k, Elem M j → Elem M k → (∀ a ∈ M, IsOrd a → j a = k a) → ∀ x ∈ M, j x = k x) ∧
      -- it is computed from this action
      (∀ j, Elem M j → ∀ s ∈ M, Seq {a | IsOrd a} s →
        (∀ z, z ∈ j s ↔ ∃ n a, ZFSet.pair n a ∈ s ∧ z = ZFSet.pair n (j a)) ∧
        ∀ p x, Defines M p s x → Defines M p (j s) (j x)) ∧
      -- sets definable from omega-sequences of fixed ordinals are fixed, and a nontrivial embedding moves an ordinal
      ∀ j, Elem M j →
        (∀ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s → ∀ x, Dfn M s x → j x = x) ∧
        ((∃ x ∈ M, j x ≠ x) →
          (∃ x ∈ M, ¬ ∃ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s ∧ Dfn M s x) ∧ ∃ a ∈ M, IsOrd a ∧ j a ≠ a) := by
  sorry

end OMA.S_mo_469633
