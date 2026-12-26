import Mathlib

/-!
# Iterated classes with full comprehension are weaker than one inaccessible cardinal

Source: https://mathoverflow.net/questions/371877
Credit: @Kay0k1

ZFC_(alpha,beta) has gamma-sets for all gamma < alpha (sets, classes, hyperclasses, ...) and full comprehension for the
levels below beta.  The post asks whether some ZFC_(alpha,beta) reaches the consistency strength of a large
cardinal axiom, or whether all of them are weaker than a single inaccessible.

main proves the second alternative.  Model describes the strongest version for a given alpha > 0: ZFC for the
0-sets, with replacement for all formulas of the full language, global choice at all levels, and at every level
full comprehension for formulas which quantify over all levels.  It contains ZFC_(alpha,beta) for every beta.
For kappa inaccessible and every alpha > 0:
1. the sets of rank below kappa + gamma, as gamma-sets for gamma < alpha, form a model;
2. there is a model whose domain has at most max(aleph_0, |alpha|) elements.  In particular, for alpha < kappa
   there is a model of size less than kappa, so a copy of it lies in V_kappa, itself a model of ZFC.
Hence ZFC with an inaccessible cardinal proves the consistency of these theories, already inside V_kappa.

Conventions.  The index type is the well-order of ordinals below alpha, with least element o.  Formulas are a
data type with atoms for membership, equality and being an i-set.  S i x reads that x is an i-set.
Scope: the comparison is semantic, through models.  The second question, on axioms equiconsistent with a given
ZFC_(alpha,beta), is not treated.
-/

namespace OMA.S_mo_371877

open Cardinal ZFSet

universe u

/-- Formulas with membership, equality, and a predicate for each level i in I. -/
inductive Fm (I : Type u) : Type u
  | mem (m n : ℕ) : Fm I
  | eq (m n : ℕ) : Fm I
  | lev (i : I) (n : ℕ) : Fm I
  | neg (p : Fm I) : Fm I
  | and (p q : Fm I) : Fm I
  | all (n : ℕ) (p : Fm I) : Fm I

/-- Satisfaction in the structure N with membership E and levels S. -/
def Sat {I N : Type u} (E : N → N → Prop) (S : I → N → Prop) : (ℕ → N) → Fm I → Prop
  | s, .mem m n => E (s m) (s n)
  | s, .eq m n => s m = s n
  | s, .lev i n => S i (s n)
  | s, .neg p => ¬ Sat E S s p
  | s, .and p q => Sat E S s p ∧ Sat E S s q
  | s, .all n p => ∀ x, Sat E S (Function.update s n x) p

/-- ZFC with iterated classes along the linear order I with least element o, and full comprehension at all
levels.  The o-sets are the sets of ZFC. -/
structure Model (I : Type u) [LinearOrder I] (o : I) (N : Type u) (E : N → N → Prop)
    (S : I → N → Prop) : Prop where
  least : ∀ i, o ≤ i
  -- the levels are cumulative, exhaust N, and members of i-sets have lower level
  mono : ∀ i j x, i ≤ j → S i x → S j x
  cover : ∀ x, ∃ i, S i x
  elem : ∀ i x y, S i x → E y x → S o y ∨ ∃ j < i, S j y
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  foundation : ∀ (p : Fm I) (s : ℕ → N), (∃ y, Sat E S (Function.update s 0 y) p) →
    ∃ y, Sat E S (Function.update s 0 y) p ∧ ∀ z, E z y → ¬ Sat E S (Function.update s 0 z) p
  -- full comprehension: a definable collection of i-sets is a j-set for every j above i
  comprehension : ∀ (p : Fm I) (s : ℕ → N) (i j : I), i < j →
    ∃ x, S j x ∧ ∀ y, E y x ↔ S i y ∧ Sat E S (Function.update s 0 y) p
  separation : ∀ (p : Fm I) (s : ℕ → N) (i : I) (a : N), S i a →
    ∃ x, S i x ∧ ∀ y, E y x ↔ E y a ∧ Sat E S (Function.update s 0 y) p
  -- the axioms of ZFC for the o-sets
  pairing : ∀ x y, S o x → S o y → ∃ z, S o z ∧ ∀ w, E w z ↔ w = x ∨ w = y
  union : ∀ i x, S i x → ∃ z, S i z ∧ ∀ w, E w z ↔ ∃ y, E y x ∧ E w y
  power : ∀ x, S o x → ∃ z, S o z ∧ ∀ y, E y z ↔ ∀ w, E w y → E w x
  infinity : ∃ x, S o x ∧ (∃ e, E e x ∧ ∀ z, ¬ E z e) ∧
    ∀ y, E y x → ∃ w, E w x ∧ ∀ z, E z w ↔ E z y ∨ z = y
  replacement : ∀ (p : Fm I) (s : ℕ → N) (a : N), S o a →
    (∀ x, E x a → ∀ y z, Sat E S (Function.update (Function.update s 0 x) 1 y) p →
      Sat E S (Function.update (Function.update s 0 x) 1 z) p → y = z) →
    (∀ x, E x a → ∀ y, Sat E S (Function.update (Function.update s 0 x) 1 y) p → S o y) →
    ∃ b, S o b ∧ ∀ y, E y b ↔ ∃ x, E x a ∧ Sat E S (Function.update (Function.update s 0 x) 1 y) p
  -- choice at every level: a family of disjoint nonempty members has a transversal
  choice : ∀ i x, S i x → (∀ y, E y x → ∃ z, E z y) →
    (∀ y w z, E y x → E w x → E z y → E z w → y = w) →
    ∃ c, S i c ∧ ∀ y, E y x → ∃ z, E z c ∧ E z y ∧ ∀ w, E w c → E w y → w = z

/-- The ordinals below a, as a type. -/
abbrev Below (a : Ordinal.{u}) : Type u := a.ToType

theorem main : ∀ (k : Cardinal.{u}) (a : Ordinal.{u}), k.IsInaccessible → 0 < a → ∃ o : Below a,
    -- 1. the sets of rank below kappa + i, for i < a, form a model
    (∃ (N : Type u) (v : N → ZFSet.{u}), Function.Injective v ∧
      (∀ x, x ∈ Set.range v ↔ ∃ i : Below a, rank x < k.ord + (Ordinal.ToType.toOrd i : Ordinal.{u})) ∧
      Model (Below a) o N (fun x y => v x ∈ v y)
        (fun i x => rank (v x) < k.ord + (Ordinal.ToType.toOrd i : Ordinal.{u}))) ∧
    -- 2. there is a small model, of size less than kappa if a is less than kappa
    ∃ (N : Type u) (E : N → N → Prop) (S : Below a → N → Prop), Model (Below a) o N E S ∧
      #N ≤ max ℵ₀ a.card ∧ (a < k.ord → #N < k) := by
  sorry

end OMA.S_mo_371877
