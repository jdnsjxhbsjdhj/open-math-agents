import Mathlib

/-!
# The ideal inner model theory of a logic does not depend on the coding and is realized on one cone

Source: https://mathoverflow.net/questions/434670
Credit: @Kay0k1

For a logic whose sentences in each finite language are coded by natural numbers through an injection i, and for a real s, the post defines
the model M(i, s) = L[satisfaction relation coded by i, s] and the theory IIMT of all statements that hold in M(i, s) for all s above some real in the
Turing order.  The post asks if the square principle at omega_1 can be missing from IIMT for some good logic.  It remarks that the choice of i plays no role.

main proves this remark and the basic facts that make the question well posed.

1. For two codings i and i' the models M(i, s) and M(i', s) are equal for all s above some real.  So the theory IIMT is the same.
2. There is one real r such that every M(i, s) with s above r satisfies all of IIMT.
3. IIMT is closed under logical consequence and is consistent.

By items 1 and 2 the statement `square at omega_1 is not in IIMT' means that for some, equivalently for every, coding and above each real there is a real s such that
the principle fails in M(i, s), and all of IIMT holds in this model if s is above r.

Conventions.  Finite languages are numbered by natural numbers, S l is the type of sentences of the language l, and sat l B f says that the
structure for l coded by the set B satisfies the sentence f.  A structure together with its language is the pair (l, B).  Red x y is Turing reducibility.
Inner A s K says that K is a transitive class model of ZF with all ordinals that contains all reals recursive in s and is
amenable to A; Mod A s is the smallest such class, which is the usual model L[A, s].  A formula with free variables
is read as its universal closure.

Scope: main holds for every logic with countably many sentences in each language, and does not use the other conditions on a good logic.
The question about the square principle is not decided.
-/

namespace OMA.S_mo_434670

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

/-- M is a transitive model of ZF. -/
structure InnerZF (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  omega : Ordinal.omega0.toZFSet ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ⊆ x → z ∈ y
  sep : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat M p (cons x v)
  coll : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃ y ∈ M, Sat M p (cons y (cons x v))) →
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, Sat M p (cons y (cons x v))

/-- Turing reducibility of functions on the natural numbers. -/
def Red (x y : ℕ → ℕ) : Prop := TuringReducible (fun n => Part.some (x n)) (fun n => Part.some (y n))

/-- The graph of the function x belongs to K. -/
def Has (K : Set ZFSet.{0}) (x : ℕ → ℕ) : Prop :=
  ∃ g ∈ K, ∀ z, z ∈ g ↔ ∃ n : ℕ, z = ZFSet.pair (n : Ordinal.{0}).toZFSet (x n : Ordinal.{0}).toZFSet

/-- The satisfaction relation of a logic, coded by i: the set of the pairs ((l, B), number of f) such that B satisfies f. -/
def Code {S : ℕ → Type} (sat : (l : ℕ) → ZFSet.{0} → S l → Prop) (i : (l : ℕ) → S l → ℕ) : Set ZFSet.{0} :=
  {z | ∃ (l : ℕ) (B : ZFSet.{0}) (f : S l), sat l B f ∧
    z = ZFSet.pair (ZFSet.pair (l : Ordinal.{0}).toZFSet B) (i l f : Ordinal.{0}).toZFSet}

/-- K is an inner model of ZF that contains the reals recursive in s and is amenable to the class A. -/
structure Inner (A : Set ZFSet.{0}) (s : ℕ → ℕ) (K : Set ZFSet.{0}) : Prop where
  zf : InnerZF K
  ord : ∀ a : Ordinal.{0}, a.toZFSet ∈ K
  real : ∀ x, Red x s → Has K x
  amen : ∀ x ∈ K, ∃ y ∈ K, ∀ z, z ∈ y ↔ z ∈ x ∧ z ∈ A

/-- The model L[A, s]. -/
def Mod (A : Set ZFSet.{0}) (s : ℕ → ℕ) : Set ZFSet.{0} := {x | ∀ K, Inner A s K → x ∈ K}

/-- The universal closure of p holds in M. -/
def Valid (M : Set ZFSet.{0}) (p : Fm) : Prop := ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → Sat M p v

/-- The ideal inner model theory: the statements that hold in L[A, s] for all s above some real. -/
def IIMT (A : Set ZFSet.{0}) : Set Fm := {p | ∃ r, ∀ s, Red r s → Valid (Mod A s) p}

theorem main :
    ∀ (S : ℕ → Type) (sat : (l : ℕ) → ZFSet.{0} → S l → Prop),
      -- the coding plays no role
      (∀ i i' : (l : ℕ) → S l → ℕ, (∀ l, Function.Injective (i l)) → (∀ l, Function.Injective (i' l)) →
        (∃ r, ∀ s, Red r s → Mod (Code sat i) s = Mod (Code sat i') s) ∧ IIMT (Code sat i) = IIMT (Code sat i')) ∧
      ∀ i : (l : ℕ) → S l → ℕ,
        -- the whole theory holds in all models above one real
        (∃ r, ∀ s, Red r s → ∀ p ∈ IIMT (Code sat i), Valid (Mod (Code sat i) s) p) ∧
        -- it is closed under logical consequence and consistent
        (∀ p, (∀ N : Set ZFSet.{0}, N.Nonempty → (∀ q ∈ IIMT (Code sat i), Valid N q) → Valid N p) →
          p ∈ IIMT (Code sat i)) ∧
        ∀ p, ¬ (p ∈ IIMT (Code sat i) ∧ Fm.neg p ∈ IIMT (Code sat i)) := by
  sorry

end OMA.S_mo_434670
