import Mathlib.Logic.Basic

/-!
# Modal Definability Principle over Morse-Kelley Class Theory

MathOverflow question 428896 asks whether the modal definability principle (star) has any
nontrivial consistency strength over Morse-Kelley class theory MK:

(star) For every set-sized logic J whose semantics is definable over V and every infinite
cardinal kappa, there exists a set-sized logic K whose semantics is definable over V such
that J <= K and K is semantically equivalent both to its modalization M(K) (adding Box with
respect to substructure extensions) and to its infinitarization I_kappa(K) (closing under
Boolean combinations and quantification of size < kappa for regular kappa, and taking the
union over regular cardinals below lambda for singular lambda).

We formalize one-sorted Morse-Kelley class theory MK in the first-order language of set
membership, set-sized logics with V-definable semantics (via the first-order satisfaction
class over V), the infinitarization and modalization operators I_kappa and M, the principle
(star), and the internalized syntactic consistency statement Con(MK) asserting that
contradiction is not derivable in first-order predicate logic with equality from the axioms
of MK. That (star) has nontrivial consistency strength over MK means that MK + (star)
entails Con(MK).

Reference: https://mathoverflow.net/questions/428896
-/

namespace OMA.S_mo_428896

/-- First-order formulas in the language of membership with equality. -/
inductive Formula : Type
  | mem : Nat → Nat → Formula
  | eq : Nat → Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula

/-- Whether variable `v` occurs free in `φ`. -/
def FormulaOccursFree (v : Nat) : Formula → Prop
  | Formula.mem i j => v = i ∨ v = j
  | Formula.eq i j => v = i ∨ v = j
  | Formula.bot => False
  | Formula.imp φ ψ => FormulaOccursFree v φ ∨ FormulaOccursFree v ψ
  | Formula.all i φ => v ≠ i ∧ FormulaOccursFree v φ

/-- Pointwise update of a variable assignment. -/
def updateEnv {α : Type} (ρ : Nat → α) (i : Nat) (a : α) : Nat → α :=
  fun j => if j = i then a else ρ j

/-- Standard Tarski satisfaction of a first-order formula over `(U, R)`. -/
def EvalFormula {U : Type} (R : U → U → Prop) : Formula → (Nat → U) → Prop
  | Formula.mem i j, ρ => R (ρ i) (ρ j)
  | Formula.eq i j, ρ => ρ i = ρ j
  | Formula.bot, _ => False
  | Formula.imp φ ψ, ρ => EvalFormula R φ ρ → EvalFormula R ψ ρ
  | Formula.all i φ, ρ => ∀ a, EvalFormula R φ (updateEnv ρ i a)

/-- Derived propositional and quantifier connectives on `Formula`. -/
def fnot (φ : Formula) : Formula := Formula.imp φ Formula.bot
def for_ (φ ψ : Formula) : Formula := Formula.imp (fnot φ) ψ
def fand (φ ψ : Formula) : Formula := fnot (Formula.imp φ (fnot ψ))
def fiff (φ ψ : Formula) : Formula := fand (Formula.imp φ ψ) (Formula.imp ψ φ)
def fex (i : Nat) (φ : Formula) : Formula := fnot (Formula.all i (fnot φ))

/-- Syntactic abbreviations used in the axioms of one-sorted Morse-Kelley class theory. -/
def fIsSet (x w : Nat) : Formula := fex w (Formula.mem x w)

def fIsEmpty (e z : Nat) : Formula :=
  Formula.all z (fnot (Formula.mem z e))

def fIsUnordPair (a b p z : Nat) : Formula :=
  Formula.all z (fiff (Formula.mem z p) (for_ (Formula.eq z a) (Formula.eq z b)))

def fIsOrdPair (a b p s t z : Nat) : Formula :=
  fex s (fex t (fand (fIsUnordPair a a s z)
    (fand (fIsUnordPair a b t z) (fIsUnordPair s t p z))))

def fIsSucc (x y z : Nat) : Formula :=
  Formula.all z (fiff (Formula.mem z y) (for_ (Formula.mem z x) (Formula.eq z x)))

/-- Axiom of class extensionality. -/
def axExt : Formula :=
  Formula.all 0 (Formula.all 1
    (Formula.imp (Formula.all 2 (fiff (Formula.mem 2 0) (Formula.mem 2 1)))
      (Formula.eq 0 1)))

/-- Axiom of regularity (foundation) for nonempty classes. -/
def axReg : Formula :=
  Formula.all 0 (Formula.imp (fex 1 (Formula.mem 1 0))
    (fex 1 (fand (Formula.mem 1 0)
      (Formula.all 2 (Formula.imp (Formula.mem 2 1) (fnot (Formula.mem 2 0)))))))

/-- Axiom of pairing for sets. -/
def axPair : Formula :=
  Formula.all 0 (Formula.all 1
    (Formula.imp (fIsSet 0 4) (Formula.imp (fIsSet 1 4)
      (fex 2 (fand (fIsSet 2 4) (fIsUnordPair 0 1 2 3))))))

/-- Axiom of union for sets. -/
def axUnion : Formula :=
  Formula.all 0 (Formula.imp (fIsSet 0 4)
    (fex 1 (fand (fIsSet 1 4)
      (Formula.all 2 (fiff (Formula.mem 2 1)
        (fex 3 (fand (Formula.mem 3 0) (Formula.mem 2 3))))))))

/-- Axiom of powerset for sets. -/
def axPow : Formula :=
  Formula.all 0 (Formula.imp (fIsSet 0 4)
    (fex 1 (fand (fIsSet 1 4)
      (Formula.all 2 (fiff (Formula.mem 2 1)
        (fand (fIsSet 2 4)
          (Formula.all 3 (Formula.imp (Formula.mem 3 2) (Formula.mem 3 0)))))))))

/-- Axiom of infinity. -/
def axInf : Formula :=
  fex 0 (fand (fIsSet 0 4)
    (fand (fex 1 (fand (fIsEmpty 1 3) (Formula.mem 1 0)))
      (Formula.all 1 (Formula.imp (Formula.mem 1 0)
        (fex 2 (fand (fIsSucc 1 2 3) (Formula.mem 2 0)))))))

/-- Axiom of class replacement. -/
def axRepl : Formula :=
  Formula.all 0 (Formula.all 1 (Formula.imp (fIsSet 1 10)
    (Formula.imp
      (Formula.all 2 (Formula.all 3 (Formula.all 4 (Formula.all 5 (Formula.all 6
        (Formula.imp (Formula.mem 2 1)
          (Formula.imp (fIsOrdPair 2 3 5 7 8 9)
            (Formula.imp (Formula.mem 5 0)
              (Formula.imp (fIsOrdPair 2 4 6 7 8 9)
                (Formula.imp (Formula.mem 6 0) (Formula.eq 3 4)))))))))))
      (fex 2 (fand (fIsSet 2 10)
        (Formula.all 3 (fiff (Formula.mem 3 2)
          (fand (fIsSet 3 10)
            (fex 4 (fex 5 (fand (Formula.mem 4 1)
              (fand (fIsOrdPair 4 3 5 7 8 9) (Formula.mem 5 0)))))))))))))

/-- Axiom of global choice. -/
def axChoice : Formula :=
  fex 0 (Formula.all 1
    (Formula.imp (fand (fIsSet 1 8) (fex 2 (Formula.mem 2 1)))
      (fex 2 (fand (Formula.mem 2 1)
        (Formula.all 3 (Formula.all 4
          (Formula.imp (fIsOrdPair 1 3 4 5 6 7)
            (fiff (Formula.mem 4 0) (Formula.eq 3 2)))))))))

/-- The finite non-schematic axioms of Morse-Kelley class theory. -/
def finiteMKAxioms : List Formula :=
  [axExt, axReg, axPair, axUnion, axPow, axInf, axRepl, axChoice]

/-- Impredicative class comprehension instance `∃ c, ∀ x, x ∈ c ↔ (IsSet(x) ∧ ψ)`. -/
def fComp (c x w : Nat) (ψ : Formula) : Formula :=
  fex c (Formula.all x (fiff (Formula.mem x c) (fand (fIsSet x w) ψ)))

/-- `(U, R)` is a model of Morse-Kelley class theory MK. -/
def ModelsMK {U : Type} (R : U → U → Prop) : Prop :=
  (∀ θ, θ ∈ finiteMKAxioms → ∀ ρ : Nat → U, EvalFormula R θ ρ) ∧
  ∀ (ψ : Formula) (c x w : Nat) (ρ : Nat → U),
    c ≠ x → x ≠ w → c ≠ w → ¬ FormulaOccursFree c ψ →
    EvalFormula R (fComp c x w ψ) ρ

/-- Basic set-theoretic predicates inside a class structure `(U, R)`. -/
def IsSet {U : Type} (R : U → U → Prop) (x : U) : Prop := ∃ Y, R x Y

def IsEmpty {U : Type} (R : U → U → Prop) (e : U) : Prop := ∀ z, ¬ R z e

def IsSingleton {U : Type} (R : U → U → Prop) (a s : U) : Prop :=
  ∀ z, R z s ↔ z = a

def IsUnordPair {U : Type} (R : U → U → Prop) (a b p : U) : Prop :=
  ∀ z, R z p ↔ (z = a ∨ z = b)

def IsOrdPair {U : Type} (R : U → U → Prop) (a b p : U) : Prop :=
  ∃ s t, IsSingleton R a s ∧ IsUnordPair R a b t ∧ IsUnordPair R s t p

def IsSucc {U : Type} (R : U → U → Prop) (x y : U) : Prop :=
  ∀ z, R z y ↔ (R z x ∨ z = x)

def IsInductive {U : Type} (R : U → U → Prop) (w : U) : Prop :=
  (∃ e, IsEmpty R e ∧ R e w) ∧ ∀ x, R x w → ∃ y, IsSucc R x y ∧ R y w

def IsOmega {U : Type} (R : U → U → Prop) (w : U) : Prop :=
  IsSet R w ∧ IsInductive R w ∧
  ∀ w', IsSet R w' → IsInductive R w' → ∀ z, R z w → R z w'

def IsNat {U : Type} (R : U → U → Prop) (n : U) : Prop :=
  ∃ w, IsOmega R w ∧ R n w

def IsNum {U : Type} (R : U → U → Prop) : Nat → U → Prop
  | 0, x => IsEmpty R x
  | k + 1, x => ∃ y, IsNum R k y ∧ IsSucc R y x

def IsTagged {U : Type} (R : U → U → Prop) (k : Nat) (a t : U) : Prop :=
  ∃ nk, IsNum R k nk ∧ IsOrdPair R nk a t

def IsTagged2 {U : Type} (R : U → U → Prop) (k : Nat) (a b t : U) : Prop :=
  ∃ p, IsOrdPair R a b p ∧ IsTagged R k p t

def MapsTo {U : Type} (R : U → U → Prop) (f x y : U) : Prop :=
  ∃ p, IsOrdPair R x y p ∧ R p f

def IsFunc {U : Type} (R : U → U → Prop) (f a b : U) : Prop :=
  IsSet R f ∧
  (∀ p, R p f → ∃ x y, R x a ∧ R y b ∧ IsOrdPair R x y p) ∧
  ∀ x, R x a → ∃ y, R y b ∧ MapsTo R f x y ∧ ∀ y', MapsTo R f x y' → y' = y

def IsFuncRestrict {U : Type} (R : U → U → Prop) (f W g : U) : Prop :=
  IsSet R g ∧
  (∀ p, R p g → ∃ x y, R x W ∧ IsOrdPair R x y p ∧ R p f) ∧
  ∀ x y, R x W → MapsTo R f x y → MapsTo R g x y

def IsInjFunc {U : Type} (R : U → U → Prop) (f a b : U) : Prop :=
  IsFunc R f a b ∧
  ∀ x₁ x₂ y, R x₁ a → R x₂ a → MapsTo R f x₁ y → MapsTo R f x₂ y → x₁ = x₂

def IsBijFunc {U : Type} (R : U → U → Prop) (f a b : U) : Prop :=
  IsInjFunc R f a b ∧ ∀ y, R y b → ∃ x, R x a ∧ MapsTo R f x y

def CardLt {U : Type} (R : U → U → Prop) (a b : U) : Prop :=
  (∃ f, IsInjFunc R f a b) ∧ ¬ ∃ g, IsInjFunc R g b a

/-- Ordinals and infinite, regular, and singular cardinals inside `(U, R)`. -/
def IsTransitive {U : Type} (R : U → U → Prop) (x : U) : Prop :=
  ∀ y z, R y x → R z y → R z x

def IsOrdinal {U : Type} (R : U → U → Prop) (α : U) : Prop :=
  IsSet R α ∧ IsTransitive R α ∧ ∀ y, R y α → IsTransitive R y

def IsCardinal {U : Type} (R : U → U → Prop) (κ : U) : Prop :=
  IsOrdinal R κ ∧ ∀ α, R α κ → ¬ ∃ f, IsBijFunc R f α κ

def IsInfiniteCardinal {U : Type} (R : U → U → Prop) (κ : U) : Prop :=
  IsCardinal R κ ∧ ∃ w, IsOmega R w ∧ (w = κ ∨ R w κ)

def IsCofinalFunc {U : Type} (R : U → U → Prop) (f α κ : U) : Prop :=
  IsFunc R f α κ ∧
  ∀ β, R β κ → ∃ ξ γ, R ξ α ∧ MapsTo R f ξ γ ∧ (β = γ ∨ R β γ)

def IsRegularCardinal {U : Type} (R : U → U → Prop) (κ : U) : Prop :=
  IsInfiniteCardinal R κ ∧ ∀ α, R α κ → ¬ ∃ f, IsCofinalFunc R f α κ

def IsSingularCardinal {U : Type} (R : U → U → Prop) (κ : U) : Prop :=
  IsInfiniteCardinal R κ ∧ ¬ IsRegularCardinal R κ

/-- Internalized first-order membership formulas inside `(U, R)`. -/
def IsFormulaClosed {U : Type} (R : U → U → Prop) (C : U) : Prop :=
  (∀ i j t, IsNat R i → IsNat R j → IsTagged2 R 0 i j t → R t C) ∧
  (∀ i j t, IsNat R i → IsNat R j → IsTagged2 R 1 i j t → R t C) ∧
  (∀ e t, IsEmpty R e → IsTagged R 2 e t → R t C) ∧
  (∀ φ ψ t, R φ C → R ψ C → IsTagged2 R 3 φ ψ t → R t C) ∧
  (∀ i φ t, IsNat R i → R φ C → IsTagged2 R 4 i φ t → R t C)

def IsIntFormula {U : Type} (R : U → U → Prop) (φ : U) : Prop :=
  IsSet R φ ∧ ∀ C, IsFormulaClosed R C → R φ C

def IsIntMem {U : Type} (R : U → U → Prop) (i j t : U) : Prop := IsTagged2 R 0 i j t
def IsIntEq {U : Type} (R : U → U → Prop) (i j t : U) : Prop := IsTagged2 R 1 i j t
def IsIntBot {U : Type} (R : U → U → Prop) (t : U) : Prop := ∃ e, IsEmpty R e ∧ IsTagged R 2 e t
def IsIntImp {U : Type} (R : U → U → Prop) (φ ψ t : U) : Prop := IsTagged2 R 3 φ ψ t
def IsIntAll {U : Type} (R : U → U → Prop) (i φ t : U) : Prop := IsTagged2 R 4 i φ t

def IsIntNot {U : Type} (R : U → U → Prop) (φ t : U) : Prop :=
  ∃ b, IsIntBot R b ∧ IsIntImp R φ b t

def IsIntAnd {U : Type} (R : U → U → Prop) (φ ψ t : U) : Prop :=
  ∃ nψ imp1, IsIntNot R ψ nψ ∧ IsIntImp R φ nψ imp1 ∧ IsIntNot R imp1 t

def IsIntIff {U : Type} (R : U → U → Prop) (φ ψ t : U) : Prop :=
  ∃ i1 i2, IsIntImp R φ ψ i1 ∧ IsIntImp R ψ φ i2 ∧ IsIntAnd R i1 i2 t

def IsIntEx {U : Type} (R : U → U → Prop) (x φ t : U) : Prop :=
  ∃ nφ a1, IsIntNot R φ nφ ∧ IsIntAll R x nφ a1 ∧ IsIntNot R a1 t

/-- Internal free-variable occurrence predicate `OccursFree R v φ`. -/
def IsFreeVarClosed {U : Type} (R : U → U → Prop) (F : U) : Prop :=
  (∀ v i j t p, IsNat R i → IsNat R j → (v = i ∨ v = j) →
    IsIntMem R i j t → IsOrdPair R v t p → R p F) ∧
  (∀ v i j t p, IsNat R i → IsNat R j → (v = i ∨ v = j) →
    IsIntEq R i j t → IsOrdPair R v t p → R p F) ∧
  (∀ v φ ψ t p p1 p2, IsIntFormula R φ → IsIntFormula R ψ →
    IsOrdPair R v φ p1 → IsOrdPair R v ψ p2 → (R p1 F ∨ R p2 F) →
    IsIntImp R φ ψ t → IsOrdPair R v t p → R p F) ∧
  (∀ v i φ t p p1, IsNat R i → IsIntFormula R φ → v ≠ i →
    IsOrdPair R v φ p1 → R p1 F → IsIntAll R i φ t → IsOrdPair R v t p → R p F)

def OccursFree {U : Type} (R : U → U → Prop) (v φ : U) : Prop :=
  IsNat R v ∧ IsIntFormula R φ ∧
  ∀ F, IsFreeVarClosed R F → ∀ p, IsOrdPair R v φ p → R p F

/-- Canonical internal encoding of a meta-level `Formula` inside `(U, R)`. -/
def IsEncoding {U : Type} (R : U → U → Prop) : Formula → U → Prop
  | Formula.mem i j, t => ∃ ni nj, IsNum R i ni ∧ IsNum R j nj ∧ IsIntMem R ni nj t
  | Formula.eq i j, t => ∃ ni nj, IsNum R i ni ∧ IsNum R j nj ∧ IsIntEq R ni nj t
  | Formula.bot, t => IsIntBot R t
  | Formula.imp φ ψ, t => ∃ a b, IsEncoding R φ a ∧ IsEncoding R ψ b ∧ IsIntImp R a b t
  | Formula.all i φ, t => ∃ ni a, IsNum R i ni ∧ IsEncoding R φ a ∧ IsIntAll R ni a t

/-- Internalized class comprehension axiom `∃ c, ∀ x, x ∈ c ↔ ((∃ w, x ∈ w) ∧ ψ)`. -/
def IsIntComp {U : Type} (R : U → U → Prop) (c x w ψ t : U) : Prop :=
  ∃ mxc mxw sx conj iff1 all1,
    IsIntMem R x c mxc ∧ IsIntMem R x w mxw ∧ IsIntEx R w mxw sx ∧
    IsIntAnd R sx ψ conj ∧ IsIntIff R mxc conj iff1 ∧
    IsIntAll R x iff1 all1 ∧ IsIntEx R c all1 t

/-- Internalized axiom set of Morse-Kelley class theory inside `(U, R)`. -/
def IsIntMKAxiom {U : Type} (R : U → U → Prop) (φ : U) : Prop :=
  (∃ θ, θ ∈ finiteMKAxioms ∧ IsEncoding R θ φ) ∨
  (∃ ψ c x w,
    IsIntFormula R ψ ∧ IsNat R c ∧ IsNat R x ∧ IsNat R w ∧
    c ≠ x ∧ x ≠ w ∧ c ≠ w ∧ ¬ OccursFree R c ψ ∧ IsIntComp R c x w ψ φ)

/-- Logical axioms of Tarski's complete Hilbert calculus for first-order logic with equality. -/
def IsIntLogicalAxiom {U : Type} (R : U → U → Prop) (θ : U) : Prop :=
  (∃ φ ψ a, IsIntFormula R φ ∧ IsIntFormula R ψ ∧
    IsIntImp R ψ φ a ∧ IsIntImp R φ a θ) ∨
  (∃ φ ψ χ a b c d e, IsIntFormula R φ ∧ IsIntFormula R ψ ∧ IsIntFormula R χ ∧
    IsIntImp R ψ χ a ∧ IsIntImp R φ a b ∧ IsIntImp R φ ψ c ∧
    IsIntImp R φ χ d ∧ IsIntImp R c d e ∧ IsIntImp R b e θ) ∨
  (∃ φ nφ nnφ, IsIntFormula R φ ∧ IsIntNot R φ nφ ∧
    IsIntNot R nφ nnφ ∧ IsIntImp R nnφ φ θ) ∨
  (∃ x φ ψ i1 a1 a2 a3 i2, IsNat R x ∧ IsIntFormula R φ ∧ IsIntFormula R ψ ∧
    IsIntImp R φ ψ i1 ∧ IsIntAll R x i1 a1 ∧ IsIntAll R x φ a2 ∧
    IsIntAll R x ψ a3 ∧ IsIntImp R a2 a3 i2 ∧ IsIntImp R a1 i2 θ) ∨
  (∃ x φ a, IsNat R x ∧ IsIntFormula R φ ∧ ¬ OccursFree R x φ ∧
    IsIntAll R x φ a ∧ IsIntImp R φ a θ) ∨
  (∃ x y eq1, IsNat R x ∧ IsNat R y ∧ x ≠ y ∧
    IsIntEq R x y eq1 ∧ IsIntEx R x eq1 θ) ∨
  (∃ x, IsNat R x ∧ IsIntEq R x x θ) ∨
  (∃ x y z e1 e2 e3 i1, IsNat R x ∧ IsNat R y ∧ IsNat R z ∧
    IsIntEq R x y e1 ∧ IsIntEq R x z e2 ∧ IsIntEq R y z e3 ∧
    IsIntImp R e2 e3 i1 ∧ IsIntImp R e1 i1 θ) ∨
  (∃ x y z e1 e2 e3 i1, IsNat R x ∧ IsNat R y ∧ IsNat R z ∧
    IsIntEq R x y e1 ∧ IsIntEq R z x e2 ∧ IsIntEq R z y e3 ∧
    IsIntImp R e2 e3 i1 ∧ IsIntImp R e1 i1 θ) ∨
  (∃ x y z e1 m1 m2 i1, IsNat R x ∧ IsNat R y ∧ IsNat R z ∧
    IsIntEq R x y e1 ∧ IsIntMem R x z m1 ∧ IsIntMem R y z m2 ∧
    IsIntImp R m1 m2 i1 ∧ IsIntImp R e1 i1 θ) ∨
  (∃ x y z e1 m1 m2 i1, IsNat R x ∧ IsNat R y ∧ IsNat R z ∧
    IsIntEq R x y e1 ∧ IsIntMem R z x m1 ∧ IsIntMem R z y m2 ∧
    IsIntImp R m1 m2 i1 ∧ IsIntImp R e1 i1 θ)

/-- Closure under MK axioms, first-order logical axioms, Modus Ponens, and Generalization. -/
def IsMKTheoremClosed {U : Type} (R : U → U → Prop) (P : U) : Prop :=
  (∀ φ, IsIntFormula R φ → IsIntMKAxiom R φ → R φ P) ∧
  (∀ φ, IsIntFormula R φ → IsIntLogicalAxiom R φ → R φ P) ∧
  (∀ φ ψ i, R φ P → IsIntImp R φ ψ i → R i P → R ψ P) ∧
  (∀ x φ a, IsNat R x → R φ P → IsIntAll R x φ a → R a P)

/-- Internalized syntactic consistency `Con(MK)` inside `(U, R)`. -/
def InternalConMK {U : Type} (R : U → U → Prop) : Prop :=
  ¬ ∃ b, IsIntBot R b ∧ ∀ P, IsMKTheoremClosed R P → R b P

/-- First-order satisfaction class over `V` (the universe of sets) inside `(U, R)`. -/
def IsVEnv {U : Type} (R : U → U → Prop) (ρ : U) : Prop :=
  IsSet R ρ ∧ ∃ w, IsOmega R w ∧
    (∀ p, R p ρ → ∃ i a, R i w ∧ IsSet R a ∧ IsOrdPair R i a p) ∧
    ∀ i, R i w → ∃ a, IsSet R a ∧ MapsTo R ρ i a ∧ ∀ a', MapsTo R ρ i a' → a' = a

def IsVEnvUpdate {U : Type} (R : U → U → Prop) (ρ i a ρ' : U) : Prop :=
  IsVEnv R ρ' ∧ MapsTo R ρ' i a ∧
  ∀ j b, IsNat R j → j ≠ i → MapsTo R ρ j b → MapsTo R ρ' j b

def IsVTruthClass {U : Type} (R : U → U → Prop) (T : U) : Prop :=
  (∀ z, R z T → ∃ φ ρ, IsIntFormula R φ ∧ IsVEnv R ρ ∧ IsOrdPair R φ ρ z) ∧
  (∀ i j φ ρ p a b, IsNat R i → IsNat R j → IsIntMem R i j φ → IsVEnv R ρ →
    IsOrdPair R φ ρ p → MapsTo R ρ i a → MapsTo R ρ j b → (R p T ↔ R a b)) ∧
  (∀ i j φ ρ p a b, IsNat R i → IsNat R j → IsIntEq R i j φ → IsVEnv R ρ →
    IsOrdPair R φ ρ p → MapsTo R ρ i a → MapsTo R ρ j b → (R p T ↔ a = b)) ∧
  (∀ φ ρ p, IsIntBot R φ → IsVEnv R ρ → IsOrdPair R φ ρ p → ¬ R p T) ∧
  (∀ φ ψ χ ρ p p1 p2, IsIntFormula R φ → IsIntFormula R ψ → IsIntImp R φ ψ χ →
    IsVEnv R ρ → IsOrdPair R χ ρ p → IsOrdPair R φ ρ p1 → IsOrdPair R ψ ρ p2 →
    (R p T ↔ (R p1 T → R p2 T))) ∧
  (∀ i φ χ ρ p, IsNat R i → IsIntFormula R φ → IsIntAll R i φ χ →
    IsVEnv R ρ → IsOrdPair R χ ρ p →
    (R p T ↔ ∀ a ρ' p', IsSet R a → IsVEnvUpdate R ρ i a ρ' →
      IsOrdPair R φ ρ' p' → R p' T))

/-- First-order definability over `V`: evaluation of formula `φ` at 4-tuple `(a₀,a₁,a₂,a₃)`. -/
def SatV4 {U : Type} (R : U → U → Prop) (φ a₀ a₁ a₂ a₃ : U) : Prop :=
  ∃ T ρ p,
    IsVTruthClass R T ∧ IsVEnv R ρ ∧
    (∀ n, IsNum R 0 n → MapsTo R ρ n a₀) ∧
    (∀ n, IsNum R 1 n → MapsTo R ρ n a₁) ∧
    (∀ n, IsNum R 2 n → MapsTo R ρ n a₂) ∧
    (∀ n, IsNum R 3 n → MapsTo R ρ n a₃) ∧
    (∀ i e, IsNat R i → (∀ k, k < 4 → ¬ IsNum R k i) → IsEmpty R e → MapsTo R ρ i e) ∧
    IsOrdPair R φ ρ p ∧ R p T

/-- Signatures, structures, substructures, and isomorphisms in `V`. -/
def IsSignature {U : Type} (R : U → U → Prop) (σ : U) : Prop :=
  IsSet R σ ∧ ∃ relAr funAr rDom fDom w,
    IsOmega R w ∧ IsOrdPair R relAr funAr σ ∧
    IsSet R rDom ∧ IsFunc R relAr rDom w ∧
    IsSet R fDom ∧ IsFunc R funAr fDom w

def UnpackStruct {U : Type} (R : U → U → Prop) (𝔄 A relI funI : U) : Prop :=
  ∃ p, IsOrdPair R relI funI p ∧ IsOrdPair R A p 𝔄

def StructCarrier {U : Type} (R : U → U → Prop) (𝔄 A : U) : Prop :=
  ∃ relI funI, UnpackStruct R 𝔄 A relI funI

def IsStruct {U : Type} (R : U → U → Prop) (σ 𝔄 : U) : Prop :=
  IsSet R 𝔄 ∧ ∃ relAr funAr rDom fDom w A relI funI,
    IsOmega R w ∧ IsOrdPair R relAr funAr σ ∧
    IsSet R rDom ∧ IsFunc R relAr rDom w ∧
    IsSet R fDom ∧ IsFunc R funAr fDom w ∧
    IsSet R A ∧ (∃ a, R a A) ∧ UnpackStruct R 𝔄 A relI funI ∧
    (∃ rRng, IsSet R rRng ∧ IsFunc R relI rDom rRng) ∧
    (∀ r n S, R r rDom → MapsTo R relAr r n → MapsTo R relI r S →
      ∀ t, R t S → IsFunc R t n A) ∧
    (∃ fRng, IsSet R fRng ∧ IsFunc R funI fDom fRng) ∧
    (∀ f n F, R f fDom → MapsTo R funAr f n → MapsTo R funI f F →
      ∃ An, IsSet R An ∧ (∀ t, R t An ↔ IsFunc R t n A) ∧ IsFunc R F An A)

def IsSubstructure {U : Type} (R : U → U → Prop) (σ 𝔄 𝔅 : U) : Prop :=
  IsStruct R σ 𝔄 ∧ IsStruct R σ 𝔅 ∧
  ∀ relAr funAr A rA fA B rB fB,
    IsOrdPair R relAr funAr σ →
    UnpackStruct R 𝔄 A rA fA → UnpackStruct R 𝔅 B rB fB →
    (∀ a, R a A → R a B) ∧
    (∀ r n SA SB t, MapsTo R relAr r n → MapsTo R rA r SA → MapsTo R rB r SB →
      IsFunc R t n A → (R t SA ↔ R t SB)) ∧
    (∀ f n FA FB t y, MapsTo R funAr f n → MapsTo R fA f FA → MapsTo R fB f FB →
      IsFunc R t n A → MapsTo R FA t y → MapsTo R FB t y)

def IsFuncComp {U : Type} (R : U → U → Prop) (π dom g h : U) : Prop :=
  ∀ i a b, R i dom → MapsTo R g i a → MapsTo R π a b → MapsTo R h i b

def IsStructIsoVia {U : Type} (R : U → U → Prop) (σ 𝔄 𝔅 π : U) : Prop :=
  IsStruct R σ 𝔄 ∧ IsStruct R σ 𝔅 ∧
  ∀ relAr funAr A rA fA B rB fB,
    IsOrdPair R relAr funAr σ →
    UnpackStruct R 𝔄 A rA fA → UnpackStruct R 𝔅 B rB fB →
    IsBijFunc R π A B ∧
    (∀ r n SA SB t t', MapsTo R relAr r n → MapsTo R rA r SA → MapsTo R rB r SB →
      IsFunc R t n A → IsFunc R t' n B → IsFuncComp R π n t t' → (R t SA ↔ R t' SB)) ∧
    (∀ f n FA FB t t' y y', MapsTo R funAr f n → MapsTo R fA f FA → MapsTo R fB f FB →
      IsFunc R t n A → IsFunc R t' n B → IsFuncComp R π n t t' →
      MapsTo R FA t y → MapsTo R π y y' → MapsTo R FB t' y')

/-- A set-sized abstract logic over signature `σ` with semantics definable over `V`. -/
structure VLogic (U : Type) where
  formulas : U
  freeVars : U
  satCode : U
  param : U

def IsValidLogic {U : Type} (R : U → U → Prop) (σ : U) (J : VLogic U) : Prop :=
  IsSignature R σ ∧
  IsSet R J.formulas ∧
  (∃ rng, IsSet R rng ∧ IsFunc R J.freeVars J.formulas rng) ∧
  IsIntFormula R J.satCode ∧
  IsSet R J.param ∧
  ∀ φ W 𝔄 𝔅 A B π α β,
    R φ J.formulas → MapsTo R J.freeVars φ W →
    IsStructIsoVia R σ 𝔄 𝔅 π →
    StructCarrier R 𝔄 A → StructCarrier R 𝔅 B →
    IsFunc R α W A → IsFunc R β W B → IsFuncComp R π W α β →
    (SatV4 R J.satCode φ 𝔄 α J.param ↔ SatV4 R J.satCode φ 𝔅 β J.param)

def IsSentence {U : Type} (R : U → U → Prop) (J : VLogic U) (φ : U) : Prop :=
  R φ J.formulas ∧ ∃ e, IsEmpty R e ∧ MapsTo R J.freeVars φ e

def ModelsSentence {U : Type} (R : U → U → Prop) (J : VLogic U) (𝔄 φ : U) : Prop :=
  ∃ e, IsEmpty R e ∧ SatV4 R J.satCode φ 𝔄 e J.param

/-- Semantic reducibility `J <= K` and equivalence `J ≈ K` of logics over `σ`. -/
def LogicLe {U : Type} (R : U → U → Prop) (σ : U) (J K : VLogic U) : Prop :=
  ∀ φ, IsSentence R J φ → ∃ ψ, IsSentence R K ψ ∧
    ∀ 𝔄, IsStruct R σ 𝔄 → (ModelsSentence R J 𝔄 φ ↔ ModelsSentence R K 𝔄 ψ)

def LogicEquiv {U : Type} (R : U → U → Prop) (σ : U) (J K : VLogic U) : Prop :=
  LogicLe R σ J K ∧ LogicLe R σ K J

/-- Infinitarization `I_kappa(J)` for regular cardinals `kappa`, and union for singular `lambda`. -/
def IsInfClosed {U : Type} (R : U → U → Prop) (κ : U) (J : VLogic U) (fv C : U) : Prop :=
  (∀ φ t, R φ J.formulas → IsTagged R 0 φ t → R t C) ∧
  (∀ ψ t, R ψ C → IsTagged R 1 ψ t → R t C) ∧
  (∀ S t, IsSet R S → (∀ ψ, R ψ S → R ψ C) → CardLt R S κ → IsTagged R 2 S t → R t C) ∧
  (∀ ψ W Q t, R ψ C → MapsTo R fv ψ W → IsSet R Q → (∀ v, R v Q → R v W) →
    CardLt R Q κ → IsTagged2 R 3 Q ψ t → R t C)

def IsInfinitarizationReg {U : Type} (R : U → U → Prop) (σ κ : U)
    (J I : VLogic U) : Prop :=
  IsValidLogic R σ I ∧
  (∀ χ, R χ I.formulas ↔ (IsSet R χ ∧ ∀ C, IsInfClosed R κ J I.freeVars C → R χ C)) ∧
  (∀ φ W t, R φ J.formulas → MapsTo R J.freeVars φ W →
    IsTagged R 0 φ t → MapsTo R I.freeVars t W) ∧
  (∀ ψ W t, R ψ I.formulas → MapsTo R I.freeVars ψ W →
    IsTagged R 1 ψ t → MapsTo R I.freeVars t W) ∧
  (∀ S t W, IsSet R S → (∀ ψ, R ψ S → R ψ I.formulas) → CardLt R S κ →
    IsTagged R 2 S t → MapsTo R I.freeVars t W →
    ∀ v, R v W ↔ ∃ ψ Wψ, R ψ S ∧ MapsTo R I.freeVars ψ Wψ ∧ R v Wψ) ∧
  (∀ ψ W Q t W', R ψ I.formulas → MapsTo R I.freeVars ψ W → IsSet R Q →
    (∀ v, R v Q → R v W) → CardLt R Q κ → IsTagged2 R 3 Q ψ t →
    MapsTo R I.freeVars t W' → ∀ v, R v W' ↔ (R v W ∧ ¬ R v Q)) ∧
  (∀ 𝔄 A, IsStruct R σ 𝔄 → StructCarrier R 𝔄 A →
    (∀ φ W t α, R φ J.formulas → MapsTo R J.freeVars φ W → IsTagged R 0 φ t →
      IsFunc R α W A →
      (SatV4 R I.satCode t 𝔄 α I.param ↔ SatV4 R J.satCode φ 𝔄 α J.param)) ∧
    (∀ ψ W t α, R ψ I.formulas → MapsTo R I.freeVars ψ W → IsTagged R 1 ψ t →
      IsFunc R α W A →
      (SatV4 R I.satCode t 𝔄 α I.param ↔ ¬ SatV4 R I.satCode ψ 𝔄 α I.param)) ∧
    (∀ S t W α, IsSet R S → (∀ ψ, R ψ S → R ψ I.formulas) → CardLt R S κ →
      IsTagged R 2 S t → MapsTo R I.freeVars t W → IsFunc R α W A →
      (SatV4 R I.satCode t 𝔄 α I.param ↔
        ∀ ψ Wψ αψ, R ψ S → MapsTo R I.freeVars ψ Wψ → IsFuncRestrict R α Wψ αψ →
          SatV4 R I.satCode ψ 𝔄 αψ I.param)) ∧
    (∀ ψ W Q t W' α, R ψ I.formulas → MapsTo R I.freeVars ψ W → IsSet R Q →
      (∀ v, R v Q → R v W) → CardLt R Q κ → IsTagged2 R 3 Q ψ t →
      MapsTo R I.freeVars t W' → IsFunc R α W' A →
      (SatV4 R I.satCode t 𝔄 α I.param ↔
        ∃ β, IsFunc R β W A ∧ IsFuncRestrict R β W' α ∧
          SatV4 R I.satCode ψ 𝔄 β I.param)))

def IsInfinitarization {U : Type} (R : U → U → Prop) (σ lam : U)
    (J I : VLogic U) : Prop :=
  (IsRegularCardinal R lam ∧ IsInfinitarizationReg R σ lam J I) ∨
  (IsSingularCardinal R lam ∧ IsValidLogic R σ I ∧
    (∀ χ, R χ I.formulas ↔
      ∃ κ : U, ∃ Iκ : VLogic U,
        R κ lam ∧ IsRegularCardinal R κ ∧ IsInfinitarizationReg R σ κ J Iκ ∧
        R χ Iκ.formulas) ∧
    (∀ (κ : U) (Iκ : VLogic U) (χ W : U),
      R κ lam → IsRegularCardinal R κ → IsInfinitarizationReg R σ κ J Iκ →
      R χ Iκ.formulas → MapsTo R Iκ.freeVars χ W →
      MapsTo R I.freeVars χ W ∧
      ∀ 𝔄 A α, IsStruct R σ 𝔄 → StructCarrier R 𝔄 A → IsFunc R α W A →
        (SatV4 R I.satCode χ 𝔄 α I.param ↔ SatV4 R Iκ.satCode χ 𝔄 α Iκ.param)))

/-- Modalization `M(J)`: smallest logic extending `J` and closed under substructure `Box`. -/
def IsModClosed {U : Type} (R : U → U → Prop) (J : VLogic U) (C : U) : Prop :=
  (∀ φ t, R φ J.formulas → IsTagged R 0 φ t → R t C) ∧
  (∀ ψ s, R ψ C →
    ((∃ φ, IsSentence R J φ ∧ IsTagged R 0 φ ψ) ∨ (∃ χ, IsTagged R 1 χ ψ)) →
    IsTagged R 1 ψ s → R s C)

def IsModalization {U : Type} (R : U → U → Prop) (σ : U) (J M : VLogic U) : Prop :=
  IsValidLogic R σ M ∧
  (∀ χ, R χ M.formulas ↔ (IsSet R χ ∧ ∀ C, IsModClosed R J C → R χ C)) ∧
  (∀ φ W t, R φ J.formulas → MapsTo R J.freeVars φ W →
    IsTagged R 0 φ t → MapsTo R M.freeVars t W) ∧
  (∀ ψ s e, IsSentence R M ψ → IsTagged R 1 ψ s →
    IsEmpty R e → MapsTo R M.freeVars s e) ∧
  (∀ φ W t 𝔄 A α, R φ J.formulas → MapsTo R J.freeVars φ W → IsTagged R 0 φ t →
    IsStruct R σ 𝔄 → StructCarrier R 𝔄 A → IsFunc R α W A →
    (SatV4 R M.satCode t 𝔄 α M.param ↔ SatV4 R J.satCode φ 𝔄 α J.param)) ∧
  (∀ ψ s 𝔄, IsSentence R M ψ → IsTagged R 1 ψ s → IsStruct R σ 𝔄 →
    (ModelsSentence R M 𝔄 s ↔
      ∀ 𝔅, IsSubstructure R σ 𝔄 𝔅 → ModelsSentence R M 𝔅 ψ))

/-- The modal definability principle (star) inside a model `(U, R)` of MK. -/
def ModalDefinabilityPrinciple {U : Type} (R : U → U → Prop) : Prop :=
  ∀ (σ : U) (J : VLogic U) (κ : U),
    IsValidLogic R σ J →
    IsInfiniteCardinal R κ →
    ∃ (K M I : VLogic U),
      IsValidLogic R σ K ∧
      IsModalization R σ K M ∧
      IsInfinitarization R σ κ K I ∧
      LogicLe R σ J K ∧
      LogicEquiv R σ K M ∧
      LogicEquiv R σ K I

/-- Over MK, the modal definability principle (star) has nontrivial consistency strength:
every model of MK satisfying (star) satisfies the internalized consistency statement Con(MK). -/
theorem main :
    ∀ (U : Type) (R : U → U → Prop),
      ModelsMK R →
      ModalDefinabilityPrinciple R →
      InternalConMK R := by
  sorry

end OMA.S_mo_428896
