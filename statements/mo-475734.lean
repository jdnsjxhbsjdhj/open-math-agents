import Mathlib

/-!
# Transitive models containing all reals, coded by sets of reals

Source: https://mathoverflow.net/questions/475734
Credit: @Kay0k1

The post sketches how CH and large cardinals give an inner model of MM.  The sketch uses a `Σ^2_1`
sentence: there is a set of reals coding a transitive model of ZFC + MM that contains all reals.  The
post asks how such a model is coded by a set of reals, and how it is obtained.  The theorem gives
the coding, for every theory `T` in the language of set theory, in particular for ZFC + MM.

* `num n` is the finite von Neumann ordinal `n`.
* `Big N`: the set `N` is transitive and contains every set of finite ordinals.
* `Sat E T`: the structure given by the binary relation `E` is a model of `T`.
* `Code T X`: the relation `E x y := (x, y) ∈ X` on the reals is extensional, has no infinite
  descending sequence, has elements for all sets of natural numbers and is a model of `T`.  All
  quantifiers range over reals or over sequences of reals, so that `Code` is a projective property
  of `X`, and `∃ X, Code T X` is `Σ^2_1`.
* `Collapse X N π`: `π` is an isomorphism from the coded structure to `(N, ∈)`.
-/

namespace OMA.S_mo_475734

open FirstOrder Cardinal

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

/-- The structure given by a binary relation. -/
def str {A : Type*} (E : A → A → Prop) : Lset.Structure A where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r, v with | .mem, v => E (v 0) (v 1)

def Sat {A : Type*} (E : A → A → Prop) (T : Lset.Theory) : Prop :=
  @FirstOrder.Language.Theory.Model Lset A (str E) T

noncomputable def num : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (num n) (num n)

def Big (N : ZFSet.{0}) : Prop :=
  (∀ x ∈ N, ∀ y ∈ x, y ∈ N) ∧ ∀ A : Set ℕ, ∃ a ∈ N, ∀ z, z ∈ a ↔ ∃ n ∈ A, z = num n

def Code (T : Lset.Theory) (X : Set (ℝ × ℝ)) : Prop :=
  (∀ x y, (∀ z, (z, x) ∈ X ↔ (z, y) ∈ X) → x = y) ∧
  (∀ s : ℕ → ℝ, ∃ n, (s (n + 1), s n) ∉ X) ∧
  (∃ e : ℕ → ℝ, (∀ n z, (z, e n) ∈ X ↔ ∃ m < n, z = e m) ∧
    ∀ A : Set ℕ, ∃ r, ∀ z, (z, r) ∈ X ↔ ∃ n ∈ A, z = e n) ∧
  Sat (fun x y => (x, y) ∈ X) T

def Collapse (X : Set (ℝ × ℝ)) (N : ZFSet.{0}) (π : ℝ → ZFSet.{0}) : Prop :=
  Function.Injective π ∧ (∀ y, y ∈ N ↔ ∃ x, π x = y) ∧ ∀ x y, (x, y) ∈ X ↔ π x ∈ π y

theorem main :
    ∀ T : Lset.Theory,
      -- a transitive set model of any size with all reals exists iff there is a code
      ((∃ N : ZFSet.{0}, Big N ∧ Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T) ↔
        ∃ X : Set (ℝ × ℝ), Code T X) ∧
      -- each code comes from exactly one transitive set, and that set is a model with all reals
      (∀ X : Set (ℝ × ℝ), Code T X → ∃ N : ZFSet.{0}, Big N ∧
        Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T ∧ (∃ π, Collapse X N π) ∧
        ∀ N' π', (∀ x ∈ N', ∀ y ∈ x, y ∈ N') → Collapse X N' π' → N' = N) ∧
      -- each transitive set model with all reals of size continuum is coded
      ∀ N : ZFSet.{0}, Big N → Sat (fun x y : {x // x ∈ N} => x.1 ∈ y.1) T →
        #{x // x ∈ N} = 𝔠 → ∃ X π, Code T X ∧ Collapse X N π := by
  sorry

end OMA.S_mo_475734
