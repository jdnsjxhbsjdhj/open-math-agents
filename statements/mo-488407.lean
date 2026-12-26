import Mathlib

/-!
# The well-founded sets in NF with Replacement by well-founded sets

Source: https://mathoverflow.net/questions/488407
Credit: @Kay0k1

The post asks if NF together with Well-Founded Replacement proves the existence of a well-founded
inaccessible cardinal.  The theorem determines the closure properties of the well-founded sets in
this theory: they satisfy every axiom of ZF except possibly Infinity, with Separation and
Replacement even for classes defined by quantifying over all sets.

* `Strat ta tb φ`: `φ` is stratified, where the free variables have the types `ta`, the variables
  bound outside have the types `tb`, and each quantifier may choose a type.
* `NF M`: the structure `M` satisfies extensionality and stratified comprehension with parameters.
* `Def R`: the binary relation `R` is definable in `M` by any formula with parameters.
* `wf x`: the definition of a well-founded set from the post.
* `WFR M`: the replacement scheme from the post.
-/

namespace OMA.S_mo_488407

open FirstOrder

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

def ty {n : ℕ} (ta : ℕ → ℤ) (tb : Fin n → ℤ) : Lset.Term (ℕ ⊕ Fin n) → ℤ
  | .var x => Sum.elim ta tb x
  | .func f _ => Empty.elim f

def Strat (ta : ℕ → ℤ) : {n : ℕ} → (Fin n → ℤ) → Lset.BoundedFormula ℕ n → Prop
  | _, _, .falsum => True
  | _, tb, .equal s u => ty ta tb s = ty ta tb u
  | _, tb, .rel r ts => match r, ts with
    | .mem, ts => ty ta tb (ts 1) = ty ta tb (ts 0) + 1
  | _, tb, .imp φ ψ => Strat ta tb φ ∧ Strat ta tb ψ
  | n, tb, .all φ => ∃ k : ℤ, Strat ta (Fin.snoc tb k : Fin (n + 1) → ℤ) φ

section

variable {M : Type} [Lset.Structure M]

/-- Membership in M. -/
def me (x y : M) : Prop := FirstOrder.Language.Structure.RelMap (L := Lset) MemRel.mem ![x, y]

def Def (R : M → M → Prop) : Prop :=
  Set.Definable (Set.univ : Set M) Lset {v : Fin 2 → M | R (v 0) (v 1)}

def wf (x : M) : Prop := ¬ ∃ y, me x y ∧ ∀ m, me m y → ∃ n, me n y ∧ me n m

end

structure NF (M : Type) [Lset.Structure M] : Prop where
  ext : ∀ x y : M, (∀ z, me z x ↔ me z y) → x = y
  comp : ∀ (φ : Lset.BoundedFormula ℕ 1) (ta : ℕ → ℤ) (tb : Fin 1 → ℤ), Strat ta tb φ →
    ∀ v : ℕ → M, ∃ b, ∀ x, me x b ↔ φ.Realize v fun _ => x

def WFR (M : Type) [Lset.Structure M] : Prop :=
  ∀ R : M → M → Prop, Def R → ∀ A : M,
    (∀ a b c d, R a b → R c d → (a = c ↔ b = d) ∧ wf b) → (∀ x, me x A → ∃ y, R x y) →
    ∃ B, ∀ y, me y B ↔ ∃ x, me x A ∧ R x y

theorem main :
    ∀ (M : Type) [Lset.Structure M], NF M → WFR M →
      -- the well-founded sets are exactly the sets of well-founded sets, and are not a set
      (∀ a : M, wf a ↔ ∀ x, me x a → wf x) ∧
      (¬ ∃ b : M, ∀ x, me x b ↔ wf x) ∧
      -- no set, well-founded or not, is in definable bijection with the class of all of them
      (¬ ∃ (A : M) (R : M → M → Prop), Def R ∧ (∀ a b, R a b → me a A ∧ wf b) ∧
        (∀ a, me a A → ∃! b, R a b) ∧ ∀ b, wf b → ∃! a, R a b) ∧
      -- Foundation
      (∀ a : M, wf a → (∃ x, me x a) → ∃ x, me x a ∧ ∀ y, me y a → ¬ me y x) ∧
      -- Pairing, Union, Power set
      (∀ a b : M, wf a → wf b → ∃ c, wf c ∧ ∀ x, me x c ↔ x = a ∨ x = b) ∧
      (∀ a : M, wf a → ∃ c, wf c ∧ ∀ x, me x c ↔ ∃ y, me y a ∧ me x y) ∧
      (∀ a : M, wf a → ∃ c, wf c ∧ ∀ x, me x c ↔ ∀ y, me y x → me y a) ∧
      -- Separation, for the class of all `x` with `R p x`
      (∀ R : M → M → Prop, Def R → ∀ p a : M, wf a →
        ∃ c, wf c ∧ ∀ x, me x c ↔ me x a ∧ R p x) ∧
      -- Replacement, for class functions that need not be injective
      ∀ R : M → M → Prop, Def R → ∀ a : M, wf a →
        (∀ x, me x a → ∃! y, R x y) → (∀ x y, me x a → R x y → wf y) →
        ∃ c, wf c ∧ ∀ y, me y c ↔ ∃ x, me x a ∧ R x y := by
  sorry

end OMA.S_mo_488407
