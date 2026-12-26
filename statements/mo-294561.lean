import Mathlib

/-!
# Internal universes of a foundational theory

Source: https://mathoverflow.net/questions/294561
Credit: @Kay0k1

The post proposes that a foundational theory should have internal universes U such that a statement
holds if and only if it holds in every U, as with inaccessible cardinals in set theory, and asks
whether this can be made rigorous and whether all such universes are equivalent.

Setting: L is a relational first-order language with a binary relation symbol E read as membership.
An element u of a structure M determines the substructure of all x with x E u. It is a universe if
that substructure is elementary, that is, every formula with parameters in u has the same truth
value in u and in M. The reflection scheme says that for every finite set of elements and every
finite set of formulas there is some u containing these elements and reflecting these formulas.

The theorem states:
1. M satisfies the reflection scheme if and only if M has an elementary extension with a universe
   that contains every element of M.
2. If all models of a theory T satisfy the scheme, then T proves a sentence if and only if the
   sentence holds in every universe of every model of T.
3. Any two universes of a structure are elementarily equivalent.

Scope: first-order relational languages and structures in Type. That ZF satisfies the scheme
(the Levy-Montague reflection theorem) is not proved here; it is the hypothesis in part 2.
-/

namespace OMA.S_mo_294561

open FirstOrder FirstOrder.Language

/-- The substructure of all `x` with `x E u`. -/
def inner {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type} [L.Structure M]
    (E : L.Relations 2) (u : M) : L.Substructure M where
  carrier := {x | Structure.RelMap E ![x, u]}
  fun_mem := fun {_} f => isEmptyElim f

/-- The formula `φ` has the same truth value in `u` and in `M`, for all parameters from `u`. -/
def Reflects {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type} [L.Structure M]
    (E : L.Relations 2) (u : M) {n : ℕ} (φ : L.Formula (Fin n)) : Prop :=
  ∀ x : Fin n → inner E u, φ.Realize (fun i => (x i : M)) ↔ φ.Realize x

/-- Every finite set of elements lies in some `u` reflecting any given finite set of formulas. -/
def ReflectionScheme {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (E : L.Relations 2)
    (M : Type) [L.Structure M] : Prop :=
  ∀ (A : Finset M) (D : Finset (Σ n : ℕ, L.Formula (Fin n))),
    ∃ u : M, (∀ a ∈ A, Structure.RelMap E ![a, u]) ∧ ∀ p ∈ D, Reflects E u p.2

/-- `u` is a universe: it reflects all formulas simultaneously. -/
def IsUniverse {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type} [L.Structure M]
    (E : L.Relations 2) (u : M) : Prop :=
  (inner E u).IsElementary

theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) [L.IsRelational] (E : L.Relations 2),
      (∀ (M : Type) [L.Structure M] [Nonempty M],
        ReflectionScheme E M ↔
          ∃ (N : Type) (_ : L.Structure N) (j : M ↪ₑ[L] N) (U : N),
            IsUniverse E U ∧ ∀ a : M, Structure.RelMap E ![j a, U]) ∧
      (∀ T : L.Theory,
        (∀ (M : Type) [L.Structure M] [Nonempty M], Theory.Model M T → ReflectionScheme E M) →
        ∀ φ : L.Sentence,
          (T.ModelsBoundedFormula φ ↔
            ∀ (N : Type) [L.Structure N] [Nonempty N], Theory.Model N T →
              ∀ U : N, IsUniverse E U → Sentence.Realize (inner E U) φ)) ∧
      (∀ (N : Type) [L.Structure N] (U V : N), IsUniverse E U → IsUniverse E V →
        L.ElementarilyEquivalent (inner E U) (inner E V)) := by
  sorry

end OMA.S_mo_294561
