import Mathlib

/-!
# Two limits for ordinal analyses which name all ordinals of a theory

Source: https://mathoverflow.net/questions/314171
Credit: @Kay0k1

The post asks for the strongest natural theory T with an ordinal analysis of the following kind: a recursive set of terms, a
recursive well-ordering of the terms, and a formula phi which T proves to be a partial order-preserving function from terms to
ordinals, such that T together with the axiom that every ordinal is phi(t) for a term t is Pi^1_1 conservative over T.

main proves:
1. such an analysis does not exist for ZF and its consistent extensions in the same language.  If every model of T is a
   model of ZF in which phi is a partial function from terms (natural numbers of the model) to ordinals, then in no model
   of T is every ordinal named.  So if the naming axiom is conservative over T for a class C of sentences, every sentence
   of C is true in every model of T.  When C contains a refutable sentence, as the Pi^1_1 sentences do, T is
   inconsistent.  This proves that for such theories it is necessary to pass to an extension in a richer language, as the
   post suggests;
2. let M be any structure in which every natural number is standard, phi order-preserving on a recursive well-ordering of
   a recursive set of terms, and suppose every ordinal of M is named.  Then the ordinals below each ordinal a of M are
   well-ordered in a recursive order type.  So as soon as M has a nonrecursive ordinal, the naming axiom fails in M: the
   nonrecursive ordinals can only be named by nonstandard terms, as the post says for its construction for NBG.

Conventions.  Theories are sets of formulas and are treated semantically, through their models (M, E) with M in Type,
which by the completeness theorem is the same as provability for these countable theories.  Models need not be well-founded.  In
part 1 the terms are all natural numbers of the model.  This includes smaller sets of terms, since phi is partial.
Ordinals are transitive sets of transitive sets.  Replacement is stated in the form of collection.
Scope: no analysis is carried out for a specific theory, so the question which natural theory is the strongest treated in
the literature is not answered, and nothing is proved about Pi^1_1-CA_0 or NBG.
-/

namespace OMA.S_mo_314171

/-- Formulas in the language of set theory; variables are natural numbers and all binds the variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment v shifted by one, with the value x for the variable 0. -/
def cons {M : Type} (x : M) (v : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure (M, E). -/
def Sat {M : Type} (E : M → M → Prop) : (ℕ → M) → Fm → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | v, .neg p => ¬ Sat E v p
  | v, .and p q => Sat E v p ∧ Sat E v q
  | v, .all p => ∀ x, Sat E (cons x v) p

/-- The universal closure of p is true in (M, E). -/
def True' {M : Type} (E : M → M → Prop) (p : Fm) : Prop := ∀ v, Sat E v p

/-- (M, E) is a model of ZF, with replacement in the form of collection.  It need not be well-founded. -/
structure IsZF {M : Type} (E : M → M → Prop) : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  foundation : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x
  pair : ∀ x y, ∃ z, ∀ w, E w z ↔ w = x ∨ w = y
  union : ∀ x, ∃ u, ∀ w, E w u ↔ ∃ y, E y x ∧ E w y
  power : ∀ x, ∃ u, ∀ w, E w u ↔ ∀ z, E z w → E z x
  infinity : ∃ x, (∃ e, E e x ∧ ∀ z, ¬ E z e) ∧ ∀ y, E y x → ∃ s, E s x ∧ ∀ z, E z s ↔ E z y ∨ z = y
  separation : ∀ (p : Fm) (v : ℕ → M) (a : M), ∃ b, ∀ x, E x b ↔ E x a ∧ Sat E (cons x v) p
  replacement : ∀ (p : Fm) (v : ℕ → M) (a : M), (∀ x, E x a → ∃ y, Sat E (cons y (cons x v)) p) →
    ∃ b, ∀ x, E x a → ∃ y, E y b ∧ Sat E (cons y (cons x v)) p

/-- x is an ordinal of (M, E): a transitive set of transitive sets. -/
def Ord {M : Type} (E : M → M → Prop) (x : M) : Prop :=
  (∀ y, E y x → ∀ z, E z y → E z x) ∧ ∀ y, E y x → ∀ z, E z y → ∀ w, E w z → E w y

/-- x is a natural number of (M, E): an ordinal such that it and each of its elements is empty or a successor. -/
def Nat' {M : Type} (E : M → M → Prop) (x : M) : Prop :=
  Ord E x ∧ ∀ y, (y = x ∨ E y x) → (∀ z, ¬ E z y) ∨ ∃ k, ∀ z, E z y ↔ E z k ∨ z = k

/-- The formula phi, with the variable 1 for a term (a natural number) and the variable 0 for its value, is a partial
function from terms to ordinals. -/
def Functional {M : Type} (E : M → M → Prop) (phi : Fm) : Prop :=
  ∀ v t a b, Nat' E t → Ord E a → Ord E b → Sat E (cons a (cons t v)) phi → Sat E (cons b (cons t v)) phi → a = b

/-- Every ordinal is the value of a term. -/
def AllNamed {M : Type} (E : M → M → Prop) (phi : Fm) : Prop :=
  ∀ v a, Ord E a → ∃ t, Nat' E t ∧ Sat E (cons a (cons t v)) phi

/-- (M, E) is a model of the set T of sentences. -/
def Models {M : Type} (E : M → M → Prop) (T : Set Fm) : Prop := ∀ p ∈ T, True' E p

/-- T with the axiom that all ordinals are named by phi is conservative over T for the sentences in C. -/
def Conservative (T : Set Fm) (phi : Fm) (C : Set Fm) : Prop :=
  ∀ p ∈ C, (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → AllNamed E phi → True' E p) →
    ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → True' E p

/-- The ordinal o is the order type of a recursive well-ordering of a recursive set of natural numbers. -/
def Recursive (o : Ordinal.{0}) : Prop :=
  ∃ (D : ℕ → Prop) (r : ℕ → ℕ → Prop), ComputablePred D ∧ ComputablePred (fun p : ℕ × ℕ => r p.1 p.2) ∧
    ∃ _ : IsWellOrder {n // D n} (fun a b => r a.1 b.1), Ordinal.type (fun a b : {n // D n} => r a.1 b.1) = o

theorem main :     (∀ (T : Set Fm) (phi : Fm),
      (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → IsZF E ∧ Functional E phi) →
      (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → ¬ AllNamed E phi) ∧
      ∀ C : Set Fm, Conservative T phi C →
        ∀ p ∈ C, ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → True' E p) ∧
    (∀ (M : Type) (E : M → M → Prop), (∀ x y, E x y → ¬ E y x) →
      ∀ phi : Fm, Functional E phi → AllNamed E phi →
      ∀ num : ℕ → M, (∀ t, Nat' E t ↔ ∃ n, t = num n) →
      ∀ (D : ℕ → Prop) (r : ℕ → ℕ → Prop), ComputablePred D → ComputablePred (fun p : ℕ × ℕ => r p.1 p.2) →
      IsWellOrder {n // D n} (fun a b => r a.1 b.1) →
      (∀ v n a, Ord E a → Sat E (cons a (cons (num n) v)) phi → D n) →
      (∀ v m n a b, D m → D n → r m n → Ord E a → Ord E b → Sat E (cons a (cons (num m) v)) phi →
        Sat E (cons b (cons (num n) v)) phi → E a b) →
      ∀ a, Ord E a → ∃ _ : IsWellOrder {b // E b a} (fun b c => E b.1 c.1),
        Recursive (Ordinal.type fun b c : {b // E b a} => E b.1 c.1)) := by
  sorry

end OMA.S_mo_314171
