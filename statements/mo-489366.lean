import Mathlib

/-!
# Covering by functions of L(R), the sharp of the reals, CH and diamond

Source: https://mathoverflow.net/questions/489366
Credit: @Kay0k1

L(R)-covering says that for every stationary set S of countable ordinals and every function f from
S to omega_2 there is a function g in L(R) that agrees with f on a stationary subset of S. The
post asks for models where this fails, for its bearing on diamond, and whether together with the
existence of the sharp of the reals it has any bearing on CH. The theorem is a statement of ZFC.
If the sharp of the reals exists then L(R)-covering implies that the continuum is at least
aleph_2. So in every model of CH with a sharp of the reals covering fails, already for one function
from omega_1 to omega_1 that agrees with each function of L(R) on a bounded set only, and with a
sharp of the reals covering refutes diamond.
-/

namespace OMA.S_mo_489366

open FirstOrder Cardinal Ordinal

/-- The membership symbol. -/
inductive MemSymb : ℕ → Type
  | mem : MemSymb 2

/-- The language of set theory. -/
def setLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemSymb⟩

/-- A class of sets as a structure with the true membership relation. -/
instance (X : Set ZFSet.{0}) : setLang.Structure X where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => match r, v with
    | .mem, v => (v 0).1 ∈ (v 1).1

/-- The subsets of `X` that are definable over `X` with parameters. -/
def Def (X : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {x | ∃ (n : ℕ) (φ : setLang.Formula (Fin (n + 1))) (p : Fin n → X),
    ∀ y, y ∈ x ↔ ∃ h : y ∈ X, φ.Realize (Fin.cons ⟨y, h⟩ p)}

/-- The constructible hierarchy over the class `B`. -/
def Level (B : Set ZFSet.{0}) (a : Ordinal.{0}) : Set ZFSet.{0} :=
  {x | x ∈ B ∨ ∃ b, ∃ _ : b < a, x ∈ Def (Level B b)}
termination_by a

/-- The inner model `L(ℝ)`, built over `V_{ω+1}`. -/
def LR : Set ZFSet.{0} := {x | ∃ a, x ∈ Level {y | y ∈ ZFSet.vonNeumann (ω + 1)} a}

/-- Hereditarily countable sets. -/
def HereditarilyCountable (x : ZFSet.{0}) : Prop :=
  ∃ t : ZFSet.{0}, t.IsTransitive ∧ x ∈ t ∧ {y | y ∈ t}.Countable

/-- `ℝ^#` exists: there is a proper class `I` of ordinals, order indiscernible in `L(ℝ)` for
formulas with hereditarily countable parameters (which are coded by reals), such that each element
of `L(ℝ)` is definable in `L(ℝ)` from such parameters and finitely many elements of `I`. -/
def SharpOfReals : Prop :=
  ∃ I : Set Ordinal.{0}, (∀ a, ∃ i ∈ I, a < i) ∧
    (∀ (m n : ℕ) (φ : setLang.Formula (Fin m ⊕ Fin n)) (p : Fin m → LR) (i j : Fin n → LR)
      (a b : Fin n → Ordinal.{0}), (∀ k, HereditarilyCountable (p k).1) →
      StrictMono a → (∀ k, a k ∈ I ∧ (i k).1 = (a k).toZFSet) →
      StrictMono b → (∀ k, b k ∈ I ∧ (j k).1 = (b k).toZFSet) →
      (φ.Realize (Sum.elim p i) ↔ φ.Realize (Sum.elim p j))) ∧
    ∀ x ∈ LR, ∃ (m n : ℕ) (φ : setLang.Formula (Fin (m + 1) ⊕ Fin n)) (p : Fin m → LR)
      (i : Fin n → LR) (a : Fin n → Ordinal.{0}), (∀ k, HereditarilyCountable (p k).1) ∧
      StrictMono a ∧ (∀ k, a k ∈ I ∧ (i k).1 = (a k).toZFSet) ∧
      ∀ z : LR, z.1 ∈ x ↔ φ.Realize (Sum.elim (Fin.cons z p) i)

/-- `g` is a set of ordered pairs that is single-valued. -/
def IsFun (g : ZFSet.{0}) : Prop :=
  ∀ x y y', ZFSet.pair x y ∈ g → ZFSet.pair x y' ∈ g → y = y'

/-- The set of the countable ordinals at which `f` agrees with `g`. -/
def Agree (f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}) (g : ZFSet.{0}) :
    Set (Set.Iio (ω_ 1 : Ordinal.{0})) :=
  {a | ZFSet.pair a.1.toZFSet (f a).toZFSet ∈ g}

/-- `L(ℝ)`-covering. -/
def LRCovering : Prop :=
  ∀ S : Set (Set.Iio (ω_ 1 : Ordinal.{0})), IsStationary S →
    ∀ f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}, (∀ a ∈ S, f a < ω_ 2) →
      ∃ g ∈ LR, IsFun g ∧ IsStationary (S ∩ Agree f g)

/-- The diamond principle on `ω₁`. -/
def Diamond : Prop :=
  ∃ A : Set.Iio (ω_ 1 : Ordinal.{0}) → Set (Set.Iio (ω_ 1 : Ordinal.{0})),
    ∀ X : Set (Set.Iio (ω_ 1 : Ordinal.{0})),
      IsStationary {a | X ∩ Set.Iio a = A a ∩ Set.Iio a}

theorem main : SharpOfReals →
    (LRCovering → (ℵ_ 2 : Cardinal.{0}) ≤ 𝔠) ∧
    ((𝔠 : Cardinal.{0}) = ℵ₁ → ∃ f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}, (∀ a, f a < ω_ 1) ∧
      ∀ g ∈ LR, IsFun g → ∃ b, ∀ a ∈ Agree f g, a ≤ b) ∧
    (Diamond → ¬ LRCovering) := by
  sorry

end OMA.S_mo_489366
