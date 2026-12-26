import Mathlib

/-!
# Conservativity for Pi_2 sentences is preserved by adding Sigma_2 sentences

Source: https://mathoverflow.net/questions/353781

The post conjectures a description of the Pi_2 consequences of Kripke-Platek set theory KP: they are the Pi_2 consequences
of a weak theory W together with a scheme S about ordinal notations. It then derives consequences of the conjecture for
extensions of KP, using that adding the same Sigma_2 statement to both sides preserves Pi_2 conservativity.

This file proves that step, in the Levy hierarchy of set theory. The syntax of formulas of the language with one binary
relation is explicit, with named variables. `IsD0` are the formulas with bounded quantifiers only, and `IsPi2`, `IsSigma2`
are the sentences with one block of quantifiers of each kind in front of such a formula. Consequence means truth in all
nonempty models, which is the same as provability by the completeness theorem.

`main` states, for arbitrary theories T and S (in the post T is KP, and S is the weak theory with the scheme):
1. if T and S have the same Pi_2 consequences, then so have T + σ and S + σ, for every Sigma_2 sentence σ, and T + σ is
   consistent if and only if S + σ is.
2. for every sentence φ, there is a Sigma_2 sentence which says that some nonempty set satisfies φ, so part 1
   applies to it.
-/

namespace OMA.S_mo_353781

/-- Formulas of the language of set theory, with named variables. -/
inductive Fm : Type
  | eq (i j : ℕ) : Fm
  | mem (i j : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | ex (i : ℕ) (φ : Fm) : Fm

/-- Free variables. -/
def Fm.fv : Fm → Finset ℕ
  | .eq i j => {i, j}
  | .mem i j => {i, j}
  | .neg φ => φ.fv
  | .and φ ψ => φ.fv ∪ ψ.fv
  | .ex i φ => φ.fv.erase i

/-- Satisfaction in the structure `(A, E)`, where `E a b` is read as `a ∈ b`. -/
def Fm.sat {A : Type} (E : A → A → Prop) : Fm → (ℕ → A) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => E (v i) (v j)
  | .neg φ, v => ¬ φ.sat E v
  | .and φ ψ, v => φ.sat E v ∧ ψ.sat E v
  | .ex i φ, v => ∃ a : A, φ.sat E (Function.update v i a)

/-- Formulas with bounded quantifiers only. -/
inductive IsD0 : Fm → Prop
  | eq (i j : ℕ) : IsD0 (.eq i j)
  | mem (i j : ℕ) : IsD0 (.mem i j)
  | neg {φ : Fm} : IsD0 φ → IsD0 (.neg φ)
  | and {φ ψ : Fm} : IsD0 φ → IsD0 ψ → IsD0 (.and φ ψ)
  | bex {i j : ℕ} {φ : Fm} : i ≠ j → IsD0 φ → IsD0 (.ex i (.and (.mem i j) φ))

/-- A block of existential quantifiers. -/
def exs : List ℕ → Fm → Fm
  | [], φ => φ
  | i :: l, φ => .ex i (exs l φ)

/-- A block of universal quantifiers. -/
def alls : List ℕ → Fm → Fm
  | [], φ => φ
  | i :: l, φ => .neg (.ex i (.neg (alls l φ)))

/-- Pi_2 sentences of the Levy hierarchy. -/
def IsPi2 (φ : Fm) : Prop := φ.fv = ∅ ∧ ∃ (xs ys : List ℕ) (δ : Fm), IsD0 δ ∧ φ = alls xs (exs ys δ)

/-- Sigma_2 sentences of the Levy hierarchy. -/
def IsSigma2 (φ : Fm) : Prop := φ.fv = ∅ ∧ ∃ (xs ys : List ℕ) (δ : Fm), IsD0 δ ∧ φ = exs xs (alls ys δ)

/-- `(A, E)` satisfies the sentence `φ`. -/
def Models (A : Type) (E : A → A → Prop) (φ : Fm) : Prop := ∀ v : ℕ → A, φ.sat E v

/-- `φ` is a consequence of the theory `T`. -/
def Entails (T : Set Fm) (φ : Fm) : Prop :=
  ∀ (A : Type) (E : A → A → Prop), Nonempty A → (∀ τ ∈ T, Models A E τ) → Models A E φ

/-- The theory `T` has a model. -/
def Consistent (T : Set Fm) : Prop := ∃ (A : Type) (E : A → A → Prop), Nonempty A ∧ ∀ τ ∈ T, Models A E τ

/-- `T` and `S` have the same Pi_2 consequences. -/
def SamePi2 (T S : Set Fm) : Prop := ∀ π : Fm, IsPi2 π → (Entails T π ↔ Entails S π)

/-- `σ` says that some nonempty set satisfies `φ`, the elements of the set being taken with the membership relation. -/
def SaysSetModel (σ φ : Fm) : Prop :=
  ∀ (A : Type) (E : A → A → Prop), Nonempty A →
    (Models A E σ ↔ ∃ s : A, (∃ a, E a s) ∧ Models {a : A // E a s} (fun a b => E a.1 b.1) φ)

theorem main :
    -- 1. adding a Sigma_2 sentence
    (∀ T S : Set Fm, SamePi2 T S → ∀ σ : Fm, IsSigma2 σ →
      SamePi2 (insert σ T) (insert σ S) ∧ (Consistent (insert σ T) ↔ Consistent (insert σ S))) ∧
    -- 2. satisfaction in a set is Sigma_2
    (∀ φ : Fm, φ.fv = ∅ → ∃ σ : Fm, IsSigma2 σ ∧ SaysSetModel σ φ) := by
  sorry

end OMA.S_mo_353781
