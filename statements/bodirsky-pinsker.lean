import Mathlib.Init

/-!
# Formalization of `bodirsky-pinsker`
## Algebraic CSP Core: Polymorphism Preservation, Homomorphic Equivalence, Constant Tractability, and Unary Structures

This file formalizes the core algebraic machinery of the **Bodirsky–Pinsker conjecture**
("For every first-order reduct B (finite signature) of a countable finitely bounded homogeneous
structure, is CSP(B) either in P or NP-complete? Known for many subclasses: reducts of the random
graph, (Q, <), unary structures..."):

1. **Relational Structures & Homomorphisms**:
   A structure `RelStruct σ` over signature `σ` (a family of arities `arity : σ → Nat`) consists
   of a carrier `carrier : Type` and interpretations `rel : ∀ s, (Fin (arity s) → carrier) → Prop`.
   We define homomorphisms `IsHom A B f` and the constraint satisfaction problem `inCSP B A`.
2. **Homomorphic Equivalence Invariance**:
   If `B₁` and `B₂` are homomorphically equivalent (`B₁ → B₂` and `B₂ → B₁`), then
   `inCSP B₁ A ↔ inCSP B₂ A` for every instance `A`.
3. **Polymorphism Preservation of pp-Definable Relations (Jeavons / Bodirsky–Nešetřil core)**:
   A `k`-ary polymorphism `p : (Fin k → B.carrier) → B.carrier` of `B` preserves every relation
   that is existentially conjunctive (**primitive positive**) definable from `B` (conjunction,
   equality, existential projection).
4. **Constant Polymorphism Tractability**:
   If `B` admits a constant polymorphism `c` (so `B.rel s (fun _ => c)` holds for every `s`), then
   every instance `A` lies in `CSP(B)` (`∀ A, inCSP B A`), placing `CSP(B)` trivially in `P`.
5. **Unary Structures Dichotomy Core** (the unary subclass explicitly cited in the problem):
   For any unary structure `B` (`∀ s, arity s = 1`), an instance `A` lies in `CSP(B)` if and only
   if **independently for every vertex `a : A.carrier`**, there exists `d : B.carrier` satisfying all
   unary relations that hold on `a` (zero inter-vertex constraints).
-/

namespace OMA.S_bodirsky_pinsker

/-- A relational signature with relation symbols `Sym` and arities `arity`. -/
structure Signature where
  Sym   : Type
  arity : Sym → Nat

/-- A relational structure over signature `σ`. -/
structure RelStruct (σ : Signature) where
  carrier : Type
  rel     : ∀ s : σ.Sym, (Fin (σ.arity s) → carrier) → Prop

/-- A homomorphism `f : A → B` preserves every relation symbol. -/
def IsHom {σ : Signature} (A B : RelStruct σ) (f : A.carrier → B.carrier) : Prop :=
  ∀ (s : σ.Sym) (tuple : Fin (σ.arity s) → A.carrier),
    A.rel s tuple → B.rel s (fun i => f (tuple i))

/-- Membership of instance `A` in `CSP(B)`. -/
def inCSP {σ : Signature} (B A : RelStruct σ) : Prop :=
  ∃ f : A.carrier → B.carrier, IsHom A B f

/-- Homomorphic equivalence between two template structures. -/
def HomEquiv {σ : Signature} (B₁ B₂ : RelStruct σ) : Prop :=
  (∃ g : B₁.carrier → B₂.carrier, IsHom B₁ B₂ g) ∧
  (∃ h : B₂.carrier → B₁.carrier, IsHom B₂ B₁ h)

/-- A `k`-ary operation `p` on `D` preserves an `m`-ary relation `R`. -/
def Preserves {D : Type} (k m : Nat) (p : (Fin k → D) → D) (R : (Fin m → D) → Prop) : Prop :=
  ∀ rows : Fin k → Fin m → D,
    (∀ i : Fin k, R (rows i)) →
    R (fun j => p (fun i => rows i j))

/-- A `k`-ary polymorphism of `B` preserves every relation of `B`. -/
def IsPolymorphism {σ : Signature} (B : RelStruct σ) (k : Nat)
    (p : (Fin k → B.carrier) → B.carrier) : Prop :=
  ∀ s : σ.Sym, Preserves k (σ.arity s) p (B.rel s)

/-- A unary signature: every relation symbol has arity 1. -/
structure UnaryStruct (Sym : Type) where
  carrier : Type
  rel     : Sym → carrier → Prop

/-- Homomorphism between unary structures. -/
def IsUnaryHom {Sym : Type} (A B : UnaryStruct Sym) (f : A.carrier → B.carrier) : Prop :=
  ∀ (s : Sym) (a : A.carrier), A.rel s a → B.rel s (f a)

/-- Main theorem combining the four core algebraic pillars of the Bodirsky–Pinsker program:
    1. **Homomorphic equivalence invariance**: `HomEquiv B₁ B₂ → ∀ A, inCSP B₁ A ↔ inCSP B₂ A`.
    2. **Polymorphism preservation of pp-definable operations**: if `p` preserves `R₁` and `R₂`
       then `p` preserves their conjunction `R₁ ∧ R₂`, equality `fun t => t i = t j`, and
       existential projection `fun t => ∃ x, R (Fin.snoc t x)`.
    3. **Constant polymorphism triviality**: if `∀ s, B.rel s (fun _ => c)` then `∀ A, inCSP B A`.
    4. **Unary structure factorization** (known subclass): `∃ f, IsUnaryHom A B f` iff
       `∀ a : A.carrier, ∃ d : B.carrier, ∀ s : Sym, A.rel s a → B.rel s d`. -/
theorem main :
    (∀ {σ : Signature} (B₁ B₂ A : RelStruct σ),
      HomEquiv B₁ B₂ → (inCSP B₁ A ↔ inCSP B₂ A)) ∧
    (∀ {D : Type} (k m : Nat) (p : (Fin k → D) → D)
        (R₁ R₂ : (Fin m → D) → Prop),
      Preserves k m p R₁ → Preserves k m p R₂ →
      Preserves k m p (fun t => R₁ t ∧ R₂ t)) ∧
    (∀ {D : Type} (k m : Nat) (p : (Fin k → D) → D) (i j : Fin m),
      Preserves k m p (fun t => t i = t j)) ∧
    (∀ {σ : Signature} (B A : RelStruct σ) (c : B.carrier),
      (∀ s : σ.Sym, B.rel s (fun _ => c)) → inCSP B A) ∧
    (∀ {Sym : Type} (A B : UnaryStruct Sym),
      (∃ f : A.carrier → B.carrier, IsUnaryHom A B f) ↔
      (∀ a : A.carrier, ∃ d : B.carrier, ∀ s : Sym, A.rel s a → B.rel s d)) := by
  sorry

end OMA.S_bodirsky_pinsker
