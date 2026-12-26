import Mathlib

/-!
# A slow version of 0-sharp needs closure ordinals that are unbounded on every cone

Source: https://mathoverflow.net/questions/510864
Credit: @Kay0k1

For a theory A the post defines the set S_A of the reals r that compute a code of an end extension of L_a, where a is the least ordinal above w with
L_a[r] ⊨ A.  For A = KP the determinacy of S_A is equivalent to the existence of 0-sharp.  The post asks for a weaker theory A such that the determinacy of
S_A is strictly between ZFC and 0-sharp.

main is a partial result which excludes a class of theories.  Write a(r) for the least ordinal above w with L_a[r] ⊨ A.

* If there are a real c and a countable ordinal b such that a(r) exists and is at most b for all r in the cone above c, then player I
  has a winning strategy for S_A.  So in this case the determinacy of S_A is provable in ZFC.
* If a(r) does not exist for any r in some cone, then player II has a winning strategy.

So a theory A with the required strength must have the property that a(r) is unbounded in the countable ordinals, or undefined for some r, on every cone,
and that a(r) exists for some r on every cone.  The first item covers the remark of the post on closure under primitive recursive set functions, where one fixed
countable ordinal b works for all r.

Conventions.
* Reals are functions from the natural numbers to Bool.  Turing reducibility is the one of Mathlib.
* Lev r a is the level a of the constructible hierarchy relative to r, as a set of sets.  Its elements are the sets that are definable with parameters over
  an earlier level, with membership and a predicate for the set of natural numbers given by r.  L_a is the case where r is empty.
* A real s codes the relation m E n if and only if s(pair m n) = true on the natural numbers.  Codes s a says that the structure of s is an end extension of an
  isomorphic copy of L_a.  It need not be well-founded.
* In the game the players choose bits in turn, player I first, and player I wins if the resulting real is in the set.
-/

namespace OMA.S_mo_510864

/-- Formulas of set theory with a predicate, with variables 0, 1, 2, ... -/
inductive Fml : Type
  | mem (i j : ℕ) : Fml
  | eq (i j : ℕ) : Fml
  | pred (i : ℕ) : Fml
  | neg (p : Fml) : Fml
  | and (p q : Fml) : Fml
  | all (i : ℕ) (p : Fml) : Fml

/-- The von Neumann numeral n. -/
noncomputable def numeral : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (numeral n) (numeral n)

/-- Satisfaction in the structure with domain D, membership, and the predicate given by r. -/
def Fml.sat (r : ℕ → Bool) (D : Set ZFSet.{0}) : Fml → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .pred i, e => ∃ n, r n = true ∧ e i = numeral n
  | .neg p, e => ¬ p.sat r D e
  | .and p q, e => p.sat r D e ∧ q.sat r D e
  | .all i p, e => ∀ x ∈ D, p.sat r D (Function.update e i x)

/-- The assignment given by a finite list. -/
noncomputable def env (l : List ZFSet.{0}) : ℕ → ZFSet.{0} := fun n => l.getD n ∅

/-- The set x is definable over D, with parameters in the list l. -/
def IsDef (r : ℕ → Bool) (D : Set ZFSet.{0}) (x : ZFSet.{0}) : Prop :=
  ∃ (p : Fml) (l : List ZFSet.{0}), (∀ a ∈ l, a ∈ D) ∧ ∀ y, y ∈ x ↔ (y ∈ D ∧ p.sat r D (env (y :: l)))

/-- The level a of the hierarchy of the sets constructible from r. -/
def Lev (r : ℕ → Bool) (a : Ordinal.{0}) : Set ZFSet.{0} :=
  {x | ∃ b, ∃ _ : b < a, IsDef r (Lev r b) x}
termination_by a

/-- L_a[r] is a model of the theory A. -/
def Models (A : Set Fml) (r : ℕ → Bool) (a : Ordinal.{0}) : Prop := ∀ p ∈ A, p.sat r (Lev r a) (env [])

/-- a is the least ordinal above w such that L_a[r] is a model of A. -/
def IsHeight (A : Set Fml) (r : ℕ → Bool) (a : Ordinal.{0}) : Prop :=
  IsLeast {a | Ordinal.omega0 < a ∧ Models A r a} a

/-- The structure coded by s is an end extension of a copy of L_a. -/
def Codes (s : ℕ → Bool) (a : Ordinal.{0}) : Prop :=
  ∃ j : ZFSet.{0} → ℕ, Set.InjOn j (Lev (fun _ => false) a) ∧
    (∀ x ∈ Lev (fun _ => false) a, ∀ y ∈ Lev (fun _ => false) a, (s (Nat.pair (j x) (j y)) = true ↔ x ∈ y)) ∧
    ∀ y ∈ Lev (fun _ => false) a, ∀ m, s (Nat.pair m (j y)) = true → ∃ x ∈ Lev (fun _ => false) a, m = j x

/-- s is Turing reducible to r. -/
def TLe (s r : ℕ → Bool) : Prop :=
  TuringReducible (fun n => Part.some (s n).toNat) (fun n => Part.some (r n).toNat)

/-- The set S_A of the post. -/
def SA (A : Set Fml) : Set (ℕ → Bool) := {r | ∃ a, IsHeight A r a ∧ ∃ s, TLe s r ∧ Codes s a}

/-- The first n values of x. -/
def first (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

/-- Player I has a winning strategy in the game for S. -/
def WinsI (S : Set (ℕ → Bool)) : Prop :=
  ∃ σ : List Bool → Bool, ∀ r : ℕ → Bool, (∀ n, r (2 * n) = σ (first (fun i => r (2 * i + 1)) n)) → r ∈ S

/-- Player II has a winning strategy in the game for S. -/
def WinsII (S : Set (ℕ → Bool)) : Prop :=
  ∃ τ : List Bool → Bool, ∀ r : ℕ → Bool, (∀ n, r (2 * n + 1) = τ (first (fun i => r (2 * i)) (n + 1))) → r ∉ S

theorem main : ∀ A : Set Fml,
    ((∃ (c : ℕ → Bool) (b : Ordinal.{0}), (Set.Iio b).Countable ∧ ∀ r, TLe c r → ∃ a ≤ b, IsHeight A r a) → WinsI (SA A)) ∧
    ((∃ c : ℕ → Bool, ∀ r, TLe c r → ¬ ∃ a, IsHeight A r a) → WinsII (SA A)) ∧
    -- a theory for which the game is not determined
    (¬ (WinsI (SA A) ∨ WinsII (SA A)) →
      (∀ (c : ℕ → Bool) (b : Ordinal.{0}), (Set.Iio b).Countable → ∃ r, TLe c r ∧ ∀ a, IsHeight A r a → b < a) ∧
      ∀ c : ℕ → Bool, ∃ r, TLe c r ∧ ∃ a, IsHeight A r a) := by
  sorry

end OMA.S_mo_510864
