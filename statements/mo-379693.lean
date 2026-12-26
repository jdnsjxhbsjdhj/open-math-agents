import Mathlib

/-!
# Choice leaves no room for Berkeley cardinals, even for a fixed finite list of formulas

Source: https://mathoverflow.net/questions/379693
Credit: @Kay0k1

The post asks for known implications of the existence of a Berkeley cardinal, for the effect of
the axiom of choice on such cardinals, and whether a weakening of the notion can be rescued. The
theorem is a theorem of ZFC and settles the end point of the choice scale. There is one finite
list F of formulas of set theory such that every ordinal d belongs to a transitive set M for which
every map from M to M that preserves the formulas in F fixes all ordinals up to d. So a Berkeley
cardinal refutes the axiom of choice, and with choice it does not help to replace elementary
embeddings by maps that are elementary for the formulas of any fixed complexity that covers F.
The consequences for Berkeley and club Berkeley cardinals are stated with the definitions of the
post. The questions on ZF without choice are not treated.
-/

namespace OMA.S_mo_379693

open FirstOrder Cardinal Ordinal

/-- The membership symbol. -/
inductive MemSymb : ℕ → Type
  | mem : MemSymb 2

/-- The language of set theory. -/
def setLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemSymb⟩

/-- A set as a structure with the true membership relation. -/
instance (M : ZFSet.{0}) : setLang.Structure {x // x ∈ M} where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => match r, v with
    | .mem, v => (v 0).1 ∈ (v 1).1

/-- `k` is the critical point of `j`. -/
def IsCrit {M : ZFSet.{0}} (j : {x // x ∈ M} → {x // x ∈ M}) (k : Ordinal.{0}) : Prop :=
  (∃ h : k.toZFSet ∈ M, j ⟨k.toZFSet, h⟩ ≠ ⟨k.toZFSet, h⟩) ∧
    ∀ a < k, ∀ h : a.toZFSet ∈ M, j ⟨a.toZFSet, h⟩ = ⟨a.toZFSet, h⟩

/-- For all `a < d` and all transitive `M` with `d ∈ M` there is an elementary embedding of `M`
into itself with critical point strictly between `a` and `d`. -/
def IsBerkeley (d : Ordinal.{0}) : Prop :=
  ∀ a < d, ∀ M : ZFSet.{0}, M.IsTransitive → d.toZFSet ∈ M →
    ∃ (j : {x // x ∈ M} ↪ₑ[setLang] {x // x ∈ M}) (k : Ordinal.{0}), IsCrit j k ∧ a < k ∧ k < d

/-- For all clubs `C` in `d` and all transitive `M` with `d ∈ M` there is an elementary embedding
of `M` into itself with critical point in `C`. -/
def IsClubBerkeley (d : Ordinal.{0}) : Prop :=
  ∀ C : Set (Set.Iio d), IsClub C → ∀ M : ZFSet.{0}, M.IsTransitive → d.toZFSet ∈ M →
    ∃ (j : {x // x ∈ M} ↪ₑ[setLang] {x // x ∈ M}) (k : Set.Iio d), IsCrit j k.1 ∧ k ∈ C

theorem main :
    (∃ F : Set (Σ n : ℕ, setLang.Formula (Fin n)), F.Finite ∧
      ∀ d : Ordinal.{0}, ∃ M : ZFSet.{0}, M.IsTransitive ∧ d.toZFSet ∈ M ∧
        ∀ j : {x // x ∈ M} → {x // x ∈ M},
          (∀ φ ∈ F, ∀ v, φ.2.Realize v → φ.2.Realize (j ∘ v)) →
            ∀ a ≤ d, ∀ h : a.toZFSet ∈ M, j ⟨a.toZFSet, h⟩ = ⟨a.toZFSet, h⟩) ∧
    (¬ ∃ d, 0 < d ∧ IsBerkeley d) ∧ (¬ ∃ d, IsClubBerkeley d) := by
  sorry

end OMA.S_mo_379693
