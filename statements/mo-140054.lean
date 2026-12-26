import Mathlib

/-!
# Homogeneously Suslin sets: where absoluteness to V_lambda can fail

Source: https://mathoverflow.net/questions/140054
Credit: @Kay0k1

A homogeneity system on Y is a coherent family of kappa complete ultrafilters on the finite
sequences over Y, indexed by finite sequences of naturals. It represents the set of reals x
whose tower of measures is countably complete.

1. If the continuum is below kappa, one choice of measure one sets (independent of x) already
   decides membership in A.
2. Measures concentrating on W can be moved to W, representing the same set A.
3. So for lambda regular uncountable, A has a system on an index set of size below lambda if and
   only if it has a system whose measures each contain a set of size below lambda.
4. A nonprincipal kappa complete ultrafilter contains no set of size below kappa.
-/

namespace OMA.S_mo_140054

open Cardinal

/-- The measures attached to finite sequences of naturals. -/
abbrev Measures (Y : Type) := ∀ n : ℕ, (Fin n → ℕ) → Ultrafilter (Fin n → Y)

/-- The measures project to one another. -/
def Coherent {Y : Type} (μ : Measures Y) : Prop :=
  ∀ (m n : ℕ) (h : m ≤ n) (s : Fin n → ℕ),
    (μ n s).map (fun f => f ∘ Fin.castLE h) = μ m (s ∘ Fin.castLE h)

/-- The tower of measures along x is countably complete. -/
def TowerComplete {Y : Type} (μ : Measures Y) (x : ℕ → ℕ) : Prop :=
  ∀ Z : ∀ n : ℕ, Set (Fin n → Y), (∀ n, Z n ∈ μ n (fun i => x i)) →
    ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ Z n

/-- A is represented by a kappa homogeneity system on Y. -/
def Represents {Y : Type} (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)) : Prop :=
  Coherent μ ∧ (∀ n s, CardinalInterFilter (μ n s : Filter (Fin n → Y)) κ) ∧
    A = {x | TowerComplete μ x}

theorem main :
    -- (1) uniform measure one sets
    (∀ (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)),
      Represents κ μ A → continuum < κ →
      ∃ Z : ∀ n : ℕ, (Fin n → ℕ) → Set (Fin n → Y), (∀ n s, Z n s ∈ μ n s) ∧
        ∀ x : ℕ → ℕ, x ∈ A ↔ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ Z n (fun i => x i)) ∧
    -- (2) restriction to a support
    (∀ (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)) (W : Set Y),
      Represents κ μ A → (∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s) →
      ∃ ν : Measures W, Represents κ ν A) ∧
    -- (3) criterion for a small index set
    (∀ (κ lam : Cardinal.{0}) (A : Set (ℕ → ℕ)), lam.IsRegular → ℵ₀ < lam →
      ((∃ (Y : Type) (μ : Measures Y), #Y < lam ∧ (∀ n, #(Fin n → Y) < lam) ∧ Represents κ μ A) ↔
        ∃ (Y : Type) (μ : Measures Y), Represents κ μ A ∧
          ∀ n s, ∃ E : Set (Fin n → Y), E ∈ μ n s ∧ #E < lam)) ∧
    -- (4) supports of nonprincipal complete measures are large
    (∀ (X : Type) (κ : Cardinal.{0}) (u : Ultrafilter X),
      CardinalInterFilter (u : Filter X) κ → (∀ y : X, ({y} : Set X) ∉ u) →
      ∀ E ∈ u, κ ≤ #E) := by
  sorry

end OMA.S_mo_140054
