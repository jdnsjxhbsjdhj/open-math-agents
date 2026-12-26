import Mathlib

/-!
# The exact strength and the richness of iterated reflection on second-order universal formulas

Source: https://mathoverflow.net/questions/451695
Credit: @Kay0k1

The post is about the structure that iterated reflection for Pi-one-one formulas gives to the
countable ordinals, and asks how ordinal analysis can do without it. The theorem determines the
iteration on the constructible hierarchy. An ordinal a reflects on a class C if every
Pi-one-one formula with parameters in L_a that holds in L_a holds in L_b for some b in C below a.
Refl x is the class of ordinals that reflect on Refl y for all y below x, so Refl 1 is the class
of the reflecting ordinals. An ordinal a is never in Refl x for x above a. For club many countable
a the bound is attained. An ordinal in Refl x reflects, for each y below x, on the ordinals whose
order is exactly y. So one ordinal of high order already brings all lower levels with it. Finally
the iteration can be continued through any class: for each class C, club many countable elements
of C reflect on C. The part of the post on ordinals that are not Gandy is not treated.
-/

namespace OMA.S_mo_451695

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

/-- The constructible hierarchy. -/
def L (a : Ordinal.{0}) : Set ZFSet.{0} :=
  {x | ∃ b, ∃ _ : b < a, x ∈ Def (L b)}
termination_by a

/-- Membership, and relation variables `var i n` of each arity `n`. -/
inductive SOSymb : ℕ → Type
  | mem : SOSymb 2
  | var (i n : ℕ) : SOSymb n

/-- The language of set theory with relation variables. -/
def soLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, SOSymb⟩

/-- The structure on `X` with values `V` for the relation variables. -/
def soStr (X : Set ZFSet.{0}) (V : ℕ → ∀ n, (Fin n → X) → Prop) : soLang.Structure X where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => match r, v with
    | .mem, v => (v 0).1 ∈ (v 1).1
    | .var i n, v => V i n v

/-- The parameters `p` are in `L a`, and `L a` satisfies the `Π¹₁` formula that quantifies
universally over all relation variables in front of the first-order formula `φ`. -/
def Holds (a : Ordinal.{0}) {n : ℕ} (φ : soLang.Formula (Fin n)) (p : Fin n → ZFSet.{0}) : Prop :=
  ∃ h : ∀ k, p k ∈ L a, ∀ V : ℕ → ∀ n, (Fin n → L a) → Prop,
    @FirstOrder.Language.Formula.Realize soLang (L a) (soStr (L a) V) (Fin n) φ
      (fun k => ⟨p k, h k⟩)

/-- `a` is `Π¹₁`-reflecting on the class `C`. -/
def Reflects (a : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  ∀ (n : ℕ) (φ : soLang.Formula (Fin n)) (p : Fin n → ZFSet.{0}), Holds a φ p →
    ∃ b ∈ C, b < a ∧ Holds b φ p

/-- Iterated `Π¹₁`-reflection. -/
def Refl (x : Ordinal.{0}) : Set Ordinal.{0} :=
  {a | ∀ y, ∀ _ : y < x, Reflects a (Refl y)}
termination_by x

theorem main :
    -- `Refl 1` is the class of the `Π¹₁`-reflecting ordinals
    (∀ a, a ∈ Refl 1 ↔ Reflects a Set.univ) ∧
    -- the successor step of the iteration
    (∀ x a, a ∈ Refl (x + 1) ↔ Reflects a (Refl x)) ∧
    -- the order of `a` is at most `a`
    (∀ x a, a ∈ Refl x → x ≤ a) ∧
    -- the bound is attained at club many countable ordinals
    (∃ C : Set (Set.Iio (ω_ 1 : Ordinal.{0})), IsClub C ∧ ∀ a ∈ C, a.1 ∈ Refl a.1) ∧
    -- an ordinal of order at least `x` reflects on the ordinals of order exactly `y`
    (∀ x y a, a ∈ Refl x → y < x → Reflects a (Refl y \ Refl (y + 1))) ∧
    -- the iteration can be continued through any class
    (∀ D : Set Ordinal.{0}, ∃ C : Set (Set.Iio (ω_ 1 : Ordinal.{0})), IsClub C ∧
      ∀ a ∈ C, a.1 ∈ D → Reflects a.1 D) := by
  sorry

end OMA.S_mo_451695
