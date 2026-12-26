import Mathlib

/-!
# Dichotomy for certain answers of conjunctive queries under primary keys

Source: https://dl.acm.org/doi/pdf/10.1145/3651137
(Padmanabha, Segoufin, Sirangelo, PODS 2024, arXiv:2309.12059, Section 2) and
https://doi.org/10.46298/lmcs-21(1:18)2025 (Figueira, Padmanabha, Segoufin, Sirangelo,
Section 2, Conjecture 2.1).
Credit: @Nyovelt

Conjecture (dichotomy conjecture for consistent query answering under primary keys).
For every relational signature with a primary key for each relation symbol and every
boolean conjunctive query `q` (self-joins allowed), the problem `certain(q)`, given a
database `D`, decide whether `q` holds in every repair of `D`, is either in polynomial
time or coNP-complete (data complexity: `q` and the keys are fixed, `D` is the input).

Conventions, following the sources.
* A signature has `n` relation symbols `Fin n`; symbol `R` has arity `ar R` and its primary
  key is an arbitrary set `key R` of its positions (the LMCS paper; the PODS paper takes
  the first `l` positions, which is the same up to reordering columns).
* Constants (elements of the domain) and variables are natural numbers. A fact is a symbol
  with a tuple of constants of the right length, an atom a symbol with a tuple of variables
  of the right length. A database is a finite set of facts.
* Two facts are key-equal if they have the same symbol and agree on the key positions; a
  block is a class of key-equal facts. A repair of `D` is a subset of `D` containing
  exactly one fact of each block of `D`.
* A boolean conjunctive query is a finite list of atoms (the same symbol may occur in
  several atoms). A database satisfies it if some map `μ` from variables to constants
  sends every atom to a fact of the database.
* The input database is given as a binary string: a list of its facts, in any order
  (repetitions allowed), with a self-delimiting binary code (`encFactList`). Strings that
  are not such a code are not in the language.
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` (multi-stack Turing
  machines, binary input alphabet). NP is defined by polynomial-time verifiers with
  certificates of polynomial length, coNP as the complements of NP languages, and
  coNP-hardness by polynomial-time many-one reductions.
-/

namespace OMA.S_cqa_primary_key_dichotomy

open Turing Computability

/-! ### Binary encoding of databases -/

/-- Self-delimiting code of a natural number: every bit `b` of its binary expansion
(`Nat.bits`, least significant bit first, no trailing zero) becomes `true, b`, and the code
ends with `false`. -/
def encNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- Self-delimiting code of a list of natural numbers: each entry is preceded by `true`,
the list ends with `false`. -/
def encNatList (l : List ℕ) : List Bool :=
  l.flatMap (fun m => true :: encNat m) ++ [false]

/-- A fact (or an atom): a relation symbol and a tuple of constants (or of variables). -/
abbrev Term (n : ℕ) := Fin n × List ℕ

/-- Code of a fact: the index of its symbol, then its tuple of constants. -/
def encFact {n : ℕ} (f : Term n) : List Bool :=
  encNat f.1.val ++ encNatList f.2

/-- Code of a list of facts: each fact is preceded by `true`, the list ends with `false`. -/
def encFactList {n : ℕ} (l : List (Term n)) : List Bool :=
  l.flatMap (fun f => true :: encFact f) ++ [false]

/-! ### Repairs and certain answers -/

/-- Two facts are key-equal: same relation symbol, and the same constant at every key
position of that symbol. -/
def KeyEqual {n : ℕ} (key : Fin n → Finset ℕ) (u v : Term n) : Prop :=
  u.1 = v.1 ∧ ∀ i ∈ key u.1, u.2[i]? = v.2[i]?

/-- `r` is a repair of the database `D`: a subset of `D` with exactly one fact in each block
of `D`. -/
def IsRepair {n : ℕ} (key : Fin n → Finset ℕ) (D r : Finset (Term n)) : Prop :=
  r ⊆ D ∧ ∀ u ∈ D, ∃! v, v ∈ r ∧ KeyEqual key u v

/-- The database `r` satisfies the boolean conjunctive query `q` (a list of atoms): some map
`μ` from variables to constants sends every atom of `q` to a fact of `r`. -/
def Satisfies {n : ℕ} (q : List (Term n)) (r : Finset (Term n)) : Prop :=
  ∃ μ : ℕ → ℕ, ∀ A ∈ q, (A.1, A.2.map μ) ∈ r

/-- `q` is certain for `D`: every repair of `D` satisfies `q`. -/
def Certain {n : ℕ} (key : Fin n → Finset ℕ) (q : List (Term n)) (D : Finset (Term n)) :
    Prop :=
  ∀ r, IsRepair key D r → Satisfies q r

/-- The decision problem `certain(q)` as a language of binary strings: the codes of the
lists of well-formed facts (each tuple has the arity of its symbol) whose database makes
`q` certain. -/
def CertainLang {n : ℕ} (ar : Fin n → ℕ) (key : Fin n → Finset ℕ) (q : List (Term n)) :
    Set (List Bool) :=
  {w | ∃ l : List (Term n), (∀ u ∈ l, u.2.length = ar u.1) ∧ encFactList l = w ∧
    Certain key q l.toFinset}

/-! ### Complexity classes of languages of binary strings -/

/-- `L` is decidable in polynomial time. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) ∧
    ∀ w, w ∈ L ↔ f w = true

/-- The pair of an input `w` and a certificate `c`, as one binary string: every bit `b` of
`w` becomes `true, b`, then `false`, then `c`. -/
def pairEnc (w c : List Bool) : List Bool :=
  w.flatMap (fun b => [true, b]) ++ false :: c

/-- `L` is in NP: a polynomial-time verifier accepts `w` with some certificate of length
polynomial in the length of `w` exactly when `w ∈ L`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode V) ∧
    ∀ w, w ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval w.length ∧ V (pairEnc w c) = true

/-- `L` is in coNP: its complement is in NP. -/
def InCoNP (L : Set (List Bool)) : Prop :=
  InNP Lᶜ

/-- Polynomial-time many-one reduction from `L₁` to `L₂`. -/
def PolyReduces (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f) ∧
    ∀ w, w ∈ L₁ ↔ f w ∈ L₂

/-- `L` is coNP-complete: in coNP, and every coNP language reduces to it. -/
def CoNPComplete (L : Set (List Bool)) : Prop :=
  InCoNP L ∧ ∀ L' : Set (List Bool), InCoNP L' → PolyReduces L' L

/-- The dichotomy conjecture: for every signature (`n` symbols, arities `ar`), every choice of
primary keys (`key R` a set of positions of `R`) and every boolean conjunctive query `q`
whose atoms have the right arities, `certain(q)` is in polynomial time or coNP-complete. -/
theorem main :
    ∀ (n : ℕ) (ar : Fin n → ℕ) (key : Fin n → Finset ℕ),
      (∀ R : Fin n, ∀ i ∈ key R, i < ar R) →
      ∀ q : List (Term n), (∀ A ∈ q, A.2.length = ar A.1) →
        InP (CertainLang ar key q) ∨ CoNPComplete (CertainLang ar key q) := by
  sorry

end OMA.S_cqa_primary_key_dichotomy
