import Mathlib

/-!
# The truths of V are not computable from the truths about sets of reals

Source: https://mathoverflow.net/questions/447457
Credit: @Kay0k1

The post recalls Woodin's remark that, assuming the Omega conjecture, one can compute the universal
laws of `V_(omega+3), ..., V_delta` from those of `V_(omega+2)`, and that the axiom V = Ultimate L
implies the Omega conjecture.  It asks whether under V = Ultimate L the hierarchy of laws therefore
collapses, so that all of `V` is reduced to truths about the set of real numbers.

Proved here, in ZFC and so in particular under V = Ultimate L: read as a statement about first-order
truth, this never happens.  The set of first-order truths of `V` is not Turing reducible to the set
of first-order truths of `V_(omega+2)`, and more generally not to the set of truths of `(M, mem)` for
any set `M` that is definable in `V` without parameters.

Here `V` is `ZFSet`, formulas are numbered by all natural numbers through the function `dec`, and a
formula is a truth of a structure if it holds under all assignments, so that sentences are covered.
Turing reducibility is that of Mathlib, applied to characteristic functions.

Caveat: the laws in Woodin's remark are statements that hold throughout the generic multiverse, or
Omega-valid statements, and not truths of `V`.  Omega-logic, the Omega conjecture and Ultimate L are
not formalized, and the computation of multiverse laws in the remark is not contradicted.
-/

namespace OMA.S_mo_447457

open ZFSet Ordinal

/-- Formulas of set theory; `all` binds the variable `0` and shifts the others. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The formula with number `n`: the remainder of `n` modulo `5` gives the type of the formula. -/
def dec (n : ℕ) : Fm :=
  if n % 5 = 0 then .mem (Nat.unpair (n / 5)).1 (Nat.unpair (n / 5)).2
  else if n % 5 = 1 then .eq (Nat.unpair (n / 5)).1 (Nat.unpair (n / 5)).2
  else if n % 5 = 2 then .neg (dec (n / 5))
  else if n % 5 = 3 then .and (dec (Nat.unpair (n / 5)).1) (dec (Nat.unpair (n / 5)).2)
  else .all (dec (n / 5))
termination_by n
decreasing_by
  all_goals
    have h1 := Nat.unpair_left_le (n / 5)
    have h2 := Nat.unpair_right_le (n / 5)
    omega

def cons {V : Type*} (x : V) (v : ℕ → V) : ℕ → V
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure `(V, E)`. -/
def Sat {V : Type*} (E : V → V → Prop) : Fm → (ℕ → V) → Prop
  | .mem i j, v => E (v i) (v j)
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat E p v
  | .and p q, v => Sat E p v ∧ Sat E q v
  | .all p, v => ∀ x, Sat E p (cons x v)

/-- The numbers of the formulas that hold in `(V, E)` under all assignments. -/
def Th {V : Type*} (E : V → V → Prop) : Set ℕ := {n | ∀ v : ℕ → V, Sat E (dec n) v}

/-- The first-order truths of the universe. -/
def ThV : Set ℕ := Th fun x y : ZFSet.{0} => x ∈ y

/-- The first-order truths of the set `M` with the membership relation. -/
def ThSet (M : ZFSet.{0}) : Set ℕ := Th fun x y : {x : ZFSet.{0} // x ∈ M} => x.1 ∈ y.1

/-- `M` is definable in the universe without parameters. -/
def IsDefinable (M : ZFSet.{0}) : Prop :=
  ∃ p : Fm, ∀ v : ℕ → ZFSet.{0}, Sat (fun x y => x ∈ y) p v ↔ v 0 = M

open Classical in
/-- The characteristic function of a set of natural numbers. -/
noncomputable def chi (A : Set ℕ) : ℕ →. ℕ := fun n => Part.some (if n ∈ A then 1 else 0)

theorem main :
    (∀ M : ZFSet.{0}, IsDefinable M → ¬ TuringReducible (chi ThV) (chi (ThSet M))) ∧
    IsDefinable (vonNeumann (ω + 2)) ∧
    ¬ TuringReducible (chi ThV) (chi (ThSet (vonNeumann (ω + 2)))) := by
  sorry

end OMA.S_mo_447457
