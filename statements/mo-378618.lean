import Mathlib

/-!
# The reflection principle contained in an I1 embedding

Source: https://mathoverflow.net/questions/378618
Credit: @Kay0k1

The post asks in what sense the axioms I2, I1, I0 are reflection principles.  An I1 embedding is a
nontrivial elementary `j` from `V_(λ+1)` to itself.  The theorem extracts from it a reflection
principle for second-order structures `(V_λ, ∈, A)`: each of them is the target of
embeddings `k` of `V_λ` with critical points as large as wanted below the critical point of `j`,
where the source is a structure `(V_λ, ∈, B)` on the same universe.

* `V` is a transitive set closed under unordered pairs, for instance `V_λ` for a limit `λ`.  The
  elements of `SubV V` are the subsets of `V`, so that `SubV V_λ` is `V_(λ+1)`.
* `Lset` is the language of set theory and `Lpred` has one more unary predicate.
* `SatP V B φ v`: the structure `(V, ∈, B)` satisfies `φ` at `v`.

In the theorem `κ` is an element of `V` with `κ ∈ j κ`, for instance the critical point of `j`, and
`u` is an element of `V` such that `j` fixes `u` and all elements of `u`, for instance any ordinal
below the critical point.  The set `A ⊆ V` and the finite set `Φ` of formulas are arbitrary.  The
embedding `k` preserves the formulas in `Φ`, fixes `u` and all its elements and moves an
element of `κ`.
-/

namespace OMA.S_mo_378618

open FirstOrder

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

inductive PredRel : ℕ → Type
  | mem : PredRel 2
  | pred : PredRel 1

/-- The language of set theory with a unary predicate. -/
def Lpred : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, PredRel⟩

/-- The subsets of `V`. -/
abbrev SubV (V : ZFSet.{0}) : Type 1 := {x : ZFSet.{0} // x ⊆ V}

/-- The elements of `V`. -/
abbrev El (V : ZFSet.{0}) : Type 1 := {x : ZFSet.{0} // x ∈ V}

instance (V : ZFSet.{0}) : Lset.Structure (SubV V) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r, v with | .mem, v => (v 0).1 ∈ (v 1).1

def strP (V B : ZFSet.{0}) : Lpred.Structure (El V) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r, v with
    | .mem, v => (v 0).1 ∈ (v 1).1
    | .pred, v => (v 0).1 ∈ B

def SatP (V B : ZFSet.{0}) {n : ℕ} (φ : Lpred.Formula (Fin n)) (v : Fin n → El V) : Prop :=
  @FirstOrder.Language.Formula.Realize Lpred (El V) (strP V B) (Fin n) φ v

theorem main :
    ∀ V : ZFSet.{0}, (∀ x ∈ V, ∀ y ∈ x, y ∈ V) → (∀ x ∈ V, ∀ y ∈ V, ({x, y} : ZFSet.{0}) ∈ V) →
    ∀ j : SubV V ↪ₑ[Lset] SubV V,
    ∀ κ : SubV V, κ.1 ∈ V → κ.1 ∈ (j κ).1 →
    ∀ (u : SubV V) (hu : u.1 ∈ V), j u = u → (∀ x : SubV V, x.1 ∈ u.1 → j x = x) →
    ∀ (A : SubV V) (n : ℕ) (Φ : Finset (Lpred.Formula (Fin n))),
      ∃ (B : SubV V) (k : El V → El V),
        (∀ φ ∈ Φ, ∀ v : Fin n → El V, SatP V B.1 φ v ↔ SatP V A.1 φ (k ∘ v)) ∧
        k ⟨u.1, hu⟩ = ⟨u.1, hu⟩ ∧ (∀ x : El V, x.1 ∈ u.1 → k x = x) ∧
        ∃ ξ : El V, ξ.1 ∈ κ.1 ∧ ξ.1 ∈ (k ξ).1 := by
  sorry

end OMA.S_mo_378618
