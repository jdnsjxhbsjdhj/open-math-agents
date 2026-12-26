import Mathlib

/-!
# A saturated strongly minimal set, built by amalgamation, whose geometry is not flat

Source: https://mathoverflow.net/questions/141056
Credit: @Kay0k1

Hrushovski's amalgamation method gives a saturated strongly minimal set whose geometry is flat.  The post asks for a
saturated strongly minimal set, found by the same method, whose geometry is not flat.

The theorem says that the generic structure for the class of finite elementary abelian 2-groups is one.  Here the
predimension of a finite set is the dimension of its span, so that every embedding is strong and the amalgamation is
the one of Fraisse.  The generic structure is the countable vector space over the field with two elements, in the language
with one binary function for addition.  It is generic: every embedding of a subgroup A of a finite elementary abelian
2-group B extends to B.  It is strongly minimal, it is saturated, and its geometry violates the
inequality in the definition of flatness.

Conventions: closure is the model theoretic algebraic closure, the dimension of a closed set is the least size of a
finite set with this closure.  As usual, E_s is the intersection of the E_i with i in s for nonempty s, and for empty s it
is the closure of the union of all E_i.
-/

namespace OMA.S_mo_141056

open FirstOrder

section
variable (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M]

/-- Every infinite model of the complete theory of `M`, `M` included, is infinite and has only finite and cofinite
subsets which are definable with parameters. -/
def StronglyMinimal : Prop :=
  ∀ (N : Type) [L.Structure N], L.completeTheory N = L.completeTheory M →
    Infinite N ∧ ∀ S : Set N, (Set.univ : Set N).Definable₁ L S → S.Finite ∨ Sᶜ.Finite

/-- Saturation: a family of subsets definable over a set `A` of parameters with `|A| < |M|`, such that every finite
subfamily has a common point, has a common point. -/
def Saturated : Prop :=
  ∀ A : Set M, Cardinal.mk A < Cardinal.mk M → ∀ 𝒮 : Set (Set M), (∀ S ∈ 𝒮, A.Definable₁ L S) →
    (∀ 𝒯 : Finset (Set M), (𝒯 : Set (Set M)) ⊆ 𝒮 → ∃ x, ∀ S ∈ 𝒯, x ∈ S) → ∃ x, ∀ S ∈ 𝒮, x ∈ S

variable {M}

/-- Algebraic closure: the union of the finite sets which are definable over `A`. -/
def acl (A : Set M) : Set M := {x | ∃ S : Set M, A.Definable₁ L S ∧ S.Finite ∧ x ∈ S}

/-- The dimension of a finite-dimensional closed set. -/
noncomputable def dim (E : Set M) : ℕ := sInf {n | ∃ B : Finset M, B.card = n ∧ acl L (B : Set M) = E}

/-- The closed sets `E_s` in the definition of flatness. -/
def part {I : Type} (E : I → Set M) (s : Finset I) : Set M :=
  {x | (s = ∅ ∧ x ∈ acl L (⋃ i, E i)) ∨ (s ≠ ∅ ∧ ∀ i ∈ s, x ∈ E i)}

variable (M)

/-- Flatness of the geometry of `M`. -/
def Flat : Prop :=
  ∀ (I : Type) [Fintype I] (E : I → Set M), (∀ i, ∃ B : Finset M, acl L (B : Set M) = E i) →
    ∑ s : Finset I, (-1 : ℤ) ^ s.card * (dim L (part L E s) : ℤ) ≤ 0

end

/-- The only symbol is a binary function. -/
inductive AddFn : ℕ → Type
  | add : AddFn 2

/-- The language of one binary function. -/
def Lan : FirstOrder.Language := ⟨AddFn, fun _ => Empty⟩

/-- The countable vector space over the field with two elements. -/
abbrev V : Type := ℕ →₀ ZMod 2

noncomputable instance : Lan.Structure V where
  funMap := fun f => match f with
    | AddFn.add => fun v => v 0 + v 1
  RelMap := fun r => r.elim

theorem main :
    -- `V` is generic for the finite elementary abelian 2-groups
    (∀ (B : Type) [AddCommGroup B] [Module (ZMod 2) B] [Finite B] (A : Submodule (ZMod 2) B) (f : A →ₗ[ZMod 2] V),
      Function.Injective f → ∃ g : B →ₗ[ZMod 2] V, Function.Injective g ∧ ∀ a : A, g a = f a) ∧
    -- its closure operator is the linear span
    (∀ A : Set V, acl Lan A = Submodule.span (ZMod 2) A) ∧
    StronglyMinimal Lan V ∧ Saturated Lan V ∧ ¬ Flat Lan V := by
  sorry

end OMA.S_mo_141056
