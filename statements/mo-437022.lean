import Mathlib

/-!
# New Foundations as a type theory with a shift of types, over any complete Heyting algebra

Source: https://mathoverflow.net/questions/437022
Credit: @Kay0k1

The post asks for a theory equiconsistent with New Foundations which has the style of a modern type theory, homotopical or
intuitionistic.  It also recalls that evaluation maps can fail to exist in NF.

main gives a typed presentation at the level of models, for a logic of truth values in an arbitrary complete Heyting algebra H, so
that both the intuitionistic and the classical theory (H = Prop) are covered.  The typed theory has a family of types T 0, T 1, ...,
where T (n+1) is a type of sets of members of T n.  Its formulas are well typed by construction, and its axioms are extensionality and
comprehension for all formulas.  A shift is an equivalence between T n and T (n+1) for each n which preserves equality and
membership, so that all types are the same up to a structure-preserving equivalence.
1. If T is an H-valued model of the typed theory with a shift, then T 0 is an H-valued model of NF, where x is
   a member of y if x is a member of the shift of y in the typed sense.
2. Each H-valued model M of NF gives a model of the typed theory with a shift, where all types are M.
   So one theory has an H-valued model iff the other one does.
3. In an H-valued model of NF there is no set e which codes membership, that is the truth value of the statement that for all x, y the
   Kuratowski pair (x, y) is in e iff x is in y, is the bottom element.  So the evaluation map for sets of members of the universe
   does not exist, and a typed version of NF cannot have function types with evaluation for all sets.

Conventions.  A formula in F s has free variables k of type s k, in de Bruijn style.  The formulas of NF are the same formulas read with
the types forgotten; these are exactly the stratified formulas, with their types as annotations.  Equality is an H-valued
equality which is respected by membership.
Scope: this is a statement about models.  The passage from ambiguity of the typed theory to a shift (Specker) is not
formalized, no dependent type theory with identity types is constructed, and consistency of NF is not proved here.
-/

namespace OMA.S_mo_437022

universe u v

/-- Extend a list of types by the type n for the variable 0. -/
def scons (n : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => s k

/-- Well typed formulas with variables k of type s k. -/
inductive F : (ℕ → ℕ) → Type
  | mem {s : ℕ → ℕ} (i j : ℕ) (h : s j = s i + 1) : F s
  | eq {s : ℕ → ℕ} (i j : ℕ) (h : s j = s i) : F s
  | bot {s : ℕ → ℕ} : F s
  | and {s : ℕ → ℕ} (p q : F s) : F s
  | or {s : ℕ → ℕ} (p q : F s) : F s
  | imp {s : ℕ → ℕ} (p q : F s) : F s
  | all {s : ℕ → ℕ} (n : ℕ) (p : F (scons n s)) : F s
  | ex {s : ℕ → ℕ} (n : ℕ) (p : F (scons n s)) : F s

/-- Assignments extended by the value x for the variable 0. -/
def cons {T : ℕ → Type u} {s : ℕ → ℕ} {n : ℕ} (x : T n) (w : ∀ k, T (s k)) : ∀ k, T (scons n s k)
  | 0 => x
  | k + 1 => w k

/-- The same without types. -/
def cons0 {M : Type u} (x : M) (w : ℕ → M) : ℕ → M
  | 0 => x
  | k + 1 => w k

section
variable {H : Type v} [Order.Frame H]

/-- Equivalence of truth values. -/
def eqv (a b : H) : H := (a ⇨ b) ⊓ (b ⇨ a)

/-- Truth values of typed formulas, for membership E and equality Q. -/
def tval {T : ℕ → Type u} (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) :
    ∀ {s : ℕ → ℕ}, F s → (∀ k, T (s k)) → H
  | _, .mem i j h, w => E _ (w i) (cast (congrArg T h) (w j))
  | _, .eq i j h, w => Q _ (w i) (cast (congrArg T h) (w j))
  | _, .bot, _ => ⊥
  | _, .and p q, w => tval E Q p w ⊓ tval E Q q w
  | _, .or p q, w => tval E Q p w ⊔ tval E Q q w
  | _, .imp p q, w => tval E Q p w ⇨ tval E Q q w
  | _, .all n p, w => ⨅ x : T n, tval E Q p (cons x w)
  | _, .ex n p, w => ⨆ x : T n, tval E Q p (cons x w)

/-- Truth values with the types forgotten. -/
def val {M : Type u} (E Q : M → M → H) : ∀ {s : ℕ → ℕ}, F s → (ℕ → M) → H
  | _, .mem i j _, w => E (w i) (w j)
  | _, .eq i j _, w => Q (w i) (w j)
  | _, .bot, _ => ⊥
  | _, .and p q, w => val E Q p w ⊓ val E Q q w
  | _, .or p q, w => val E Q p w ⊔ val E Q q w
  | _, .imp p q, w => val E Q p w ⇨ val E Q q w
  | _, .all _ p, w => ⨅ x : M, val E Q p (cons0 x w)
  | _, .ex _ p, w => ⨆ x : M, val E Q p (cons0 x w)

/-- Q is an H-valued equality. -/
structure Equality {M : Type u} (Q : M → M → H) : Prop where
  refl : ∀ x, Q x x = ⊤
  symm : ∀ x y, Q x y ≤ Q y x
  trans : ∀ x y z, Q x y ⊓ Q y z ≤ Q x z

/-- H-valued models of the typed theory of sets. -/
structure Typed {T : ℕ → Type u} (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) : Prop where
  inh : ∀ n, Nonempty (T n)
  eq : ∀ n, Equality (Q n)
  cong : ∀ n x x' y y', Q n x x' ⊓ Q (n + 1) y y' ⊓ E n x y ≤ E n x' y'
  ext : ∀ n x y, ⨅ z, eqv (E n z x) (E n z y) ≤ Q (n + 1) x y
  comp : ∀ n (s : ℕ → ℕ) (p : F (scons n s)) (w : ∀ k, T (s k)),
    ⨆ y : T (n + 1), ⨅ x : T n, eqv (E n x y) (tval E Q p (cons x w)) = ⊤

/-- H-valued models of NF: extensionality and comprehension for stratified formulas. -/
structure NF {M : Type u} (E Q : M → M → H) : Prop where
  inh : Nonempty M
  eq : Equality Q
  cong : ∀ x x' y y', Q x x' ⊓ Q y y' ⊓ E x y ≤ E x' y'
  ext : ∀ x y, ⨅ z, eqv (E z x) (E z y) ≤ Q x y
  comp : ∀ n (s : ℕ → ℕ) (p : F (scons n s)) (w : ℕ → M),
    ⨆ y : M, ⨅ x : M, eqv (E x y) (val E Q p (cons0 x w)) = ⊤

/-- f is a shift of types: equivalences between consecutive types which preserve equality and membership. -/
def Shift {T : ℕ → Type u} (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) (f : ∀ n, T n ≃ T (n + 1)) : Prop :=
  (∀ n x y, Q (n + 1) (f n x) (f n y) = Q n x y) ∧ ∀ n x y, E (n + 1) (f n x) (f (n + 1) y) = E n x y

/-- The truth value of: z is the unordered pair of x and y. -/
def isUPair {M : Type u} (E Q : M → M → H) (z x y : M) : H := ⨅ w, eqv (E w z) (Q w x ⊔ Q w y)

/-- The truth value of: z is the Kuratowski pair of x and y. -/
def isPair {M : Type u} (E Q : M → M → H) (z x y : M) : H :=
  ⨅ w, eqv (E w z) (isUPair E Q w x x ⊔ isUPair E Q w x y)

end

theorem main : ∀ (H : Type v) [Order.Frame H],
    (∀ (T : ℕ → Type u) (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) (f : ∀ n, T n ≃ T (n + 1)),
      Typed E Q → Shift E Q f → NF (fun x y => E 0 x (f 0 y)) (Q 0)) ∧
    (∀ (M : Type u) (E Q : M → M → H), NF E Q →
      Typed (T := fun _ => M) (fun _ => E) (fun _ => Q) ∧
        Shift (T := fun _ => M) (fun _ => E) (fun _ => Q) (fun _ => Equiv.refl M)) ∧
    ((∃ (M : Type u) (E Q : M → M → H), NF E Q) ↔
      ∃ (T : ℕ → Type u) (E : ∀ n, T n → T (n + 1) → H) (Q : ∀ n, T n → T n → H) (f : ∀ n, T n ≃ T (n + 1)),
        Typed E Q ∧ Shift E Q f) ∧
    (∀ (M : Type u) (E Q : M → M → H), NF E Q →
      ∀ e : M, ⨅ x, ⨅ y, eqv (⨆ z, isPair E Q z x y ⊓ E z e) (E x y) = ⊥) := by
  sorry

end OMA.S_mo_437022
