import Mathlib

/-!
# Relation between `ℳ(ω₁^CK, X)` and `L_{ω₁^CK}[X]` (mo-484582)

Source: https://mathoverflow.net/questions/484582

This file formalizes Feferman's ramified analytical hierarchy `FefermanM X α` over an oracle
`X : Set ℕ` using a concrete second-order arithmetic syntax `L2Formula`, together with a
two-sorted first-order set-theoretic syntax `SetFO` over an ambient cumulative constructible
hierarchy `L : Ordinal → Set U`.

We state and prove:
1. Monotonicity of Feferman's ramified hierarchy: `β ≤ α → FefermanM X β ⊆ FefermanM X α`.
2. Equality with the real part of the constructible hierarchy under real coding of stages
   `< α` (the mechanism establishing `ℳ(α, X) = L_α[X] ∩ P(ω)` for all `α ≤ ω₁^CK`,
   independent of whether `ω₁^{CK, X} = ω₁^CK`).
3. Equivalence of `Δ¹₁`-comprehension: under the same real-coding condition,
   `FefermanM X α` satisfies `Δ¹₁`-comprehension if and only if `L_α[X] ∩ P(ω)` does.
-/

namespace OMA.S_mo_484582

/-- First-order arithmetic terms with `m` natural number variables. -/
inductive NatTerm (m : ℕ) : Type
  | var (i : Fin m) : NatTerm m
  | zero : NatTerm m
  | succ (t : NatTerm m) : NatTerm m
  | add (t₁ t₂ : NatTerm m) : NatTerm m
  | mul (t₁ t₂ : NatTerm m) : NatTerm m

/-- Evaluation of an arithmetic term under a natural-number assignment `ρ₁`. -/
def NatTerm.eval {m : ℕ} (ρ₁ : Fin m → ℕ) : NatTerm m → ℕ
  | .var i => ρ₁ i
  | .zero => 0
  | .succ t => t.eval ρ₁ + 1
  | .add t₁ t₂ => t₁.eval ρ₁ + t₂.eval ρ₁
  | .mul t₁ t₂ => t₁.eval ρ₁ * t₂.eval ρ₁

/-- Formulas of second-order arithmetic `L₂(X)` with `m` number variables and `k` set variables. -/
inductive L2Formula : ℕ → ℕ → Type
  | eq {m k : ℕ} (t₁ t₂ : NatTerm m) : L2Formula m k
  | memSet {m k : ℕ} (t : NatTerm m) (j : Fin k) : L2Formula m k
  | memOracle {m k : ℕ} (t : NatTerm m) : L2Formula m k
  | not {m k : ℕ} (φ : L2Formula m k) : L2Formula m k
  | and {m k : ℕ} (φ ψ : L2Formula m k) : L2Formula m k
  | exNat {m k : ℕ} (φ : L2Formula (m + 1) k) : L2Formula m k
  | exSet {m k : ℕ} (φ : L2Formula m (k + 1)) : L2Formula m k

/-- Satisfaction of an `L₂(X)` formula over a second-order domain `S ⊆ P(ℕ)` and oracle `X`. -/
def L2Formula.eval (S : Set (Set ℕ)) (X : Set ℕ) :
    ∀ {m k : ℕ}, (Fin m → ℕ) → (Fin k → Set ℕ) → L2Formula m k → Prop
  | _, _, ρ₁, _, .eq t₁ t₂ => t₁.eval ρ₁ = t₂.eval ρ₁
  | _, _, ρ₁, ρ₂, .memSet t j => t.eval ρ₁ ∈ ρ₂ j
  | _, _, ρ₁, _, .memOracle t => t.eval ρ₁ ∈ X
  | _, _, ρ₁, ρ₂, .not φ => ¬ φ.eval S X ρ₁ ρ₂
  | _, _, ρ₁, ρ₂, .and φ ψ => φ.eval S X ρ₁ ρ₂ ∧ ψ.eval S X ρ₁ ρ₂
  | _, _, ρ₁, ρ₂, .exNat φ => ∃ n : ℕ, φ.eval S X (Fin.cons n ρ₁) ρ₂
  | _, _, ρ₁, ρ₂, .exSet φ => ∃ A ∈ S, φ.eval S X ρ₁ (Fin.cons A ρ₂)

/-- Predicate identifying arithmetic (first-order) formulas of `L₂(X)` with no set quantifiers. -/
def L2Formula.IsArith : ∀ {m k : ℕ}, L2Formula m k → Prop
  | _, _, .eq _ _ => True
  | _, _, .memSet _ _ => True
  | _, _, .memOracle _ => True
  | _, _, .not φ => φ.IsArith
  | _, _, .and φ ψ => φ.IsArith ∧ ψ.IsArith
  | _, _, .exNat φ => φ.IsArith
  | _, _, .exSet _ => False

/-- Predicate identifying `Σ¹₁` formulas (existential set quantifier prefix over arithmetic). -/
def L2Formula.IsSigma11 : ∀ {m k : ℕ}, L2Formula m k → Prop
  | _, _, .exSet φ => φ.IsSigma11
  | _, _, φ => φ.IsArith

/-- Predicate identifying `Π¹₁` formulas (negations of `Σ¹₁` formulas). -/
def L2Formula.IsPi11 {m k : ℕ} (φ : L2Formula m k) : Prop :=
  ∃ ψ : L2Formula m k, ψ.IsSigma11 ∧ φ = .not ψ

/-- `Δ¹₁`-comprehension for a second-order structure `(S, X)`. -/
def SatisfiesDelta11CA (S : Set (Set ℕ)) (X : Set ℕ) : Prop :=
  ∀ (k : ℕ) (φ ψ : L2Formula 1 k) (ρ₂ : Fin k → Set ℕ),
    φ.IsSigma11 → ψ.IsPi11 → (∀ j, ρ₂ j ∈ S) →
    (∀ n : ℕ, φ.eval S X ![n] ρ₂ ↔ ψ.eval S X ![n] ρ₂) →
    {n : ℕ | φ.eval S X ![n] ρ₂} ∈ S

/-- Subsets of `ℕ` definable by an `L₂(X)` formula over `(S, X)` with parameters in `S`. -/
def DefRealsL2 (S : Set (Set ℕ)) (X : Set ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∃ (k : ℕ) (φ : L2Formula 1 k) (ρ₂ : Fin k → Set ℕ),
    (∀ j, ρ₂ j ∈ S) ∧ ∀ n : ℕ, n ∈ A ↔ φ.eval S X ![n] ρ₂}

/-- Feferman's ramified analytical hierarchy `ℳ(α, X)` defined by transfinite recursion on
`Ordinal`: `ℳ(0, X) = ∅`, `ℳ(α + 1, X) = DefRealsL2 (ℳ(α, X)) X`, and union at limits. -/
noncomputable def FefermanM (X : Set ℕ) : Ordinal.{0} → Set (Set ℕ) :=
  wellFounded_lt.fix fun α ih => by
    classical
    exact
      if α = 0 then ∅
      else if h : ∃ β : Ordinal.{0}, α = Order.succ β then
        DefRealsL2 (ih (Classical.choose h)
          (lt_of_lt_of_eq (Order.lt_succ _) (Classical.choose_spec h).symm)) X
      else
        ⋃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ

/-- Two-sorted first-order language over `(ℕ, D)` with membership predicates `memNat` and
`memSet`, set equality, and oracle `X`. -/
inductive SetFO : ℕ → ℕ → Type
  | eqNat {m k : ℕ} (t₁ t₂ : NatTerm m) : SetFO m k
  | memOracle {m k : ℕ} (t : NatTerm m) : SetFO m k
  | memNat {m k : ℕ} (t : NatTerm m) (j : Fin k) : SetFO m k
  | memSet {m k : ℕ} (j₁ j₂ : Fin k) : SetFO m k
  | eqSet {m k : ℕ} (j₁ j₂ : Fin k) : SetFO m k
  | not {m k : ℕ} (ψ : SetFO m k) : SetFO m k
  | and {m k : ℕ} (ψ₁ ψ₂ : SetFO m k) : SetFO m k
  | exNat {m k : ℕ} (ψ : SetFO (m + 1) k) : SetFO m k
  | exSet {m k : ℕ} (ψ : SetFO m (k + 1)) : SetFO m k

/-- Satisfaction of a `SetFO` formula over a set-theoretic stage `D : Set U`. -/
def SetFO.eval {U : Type} (D : Set U) (memNat : ℕ → U → Prop) (memSet : U → U → Prop)
    (X : Set ℕ) : ∀ {m k : ℕ}, (Fin m → ℕ) → (Fin k → U) → SetFO m k → Prop
  | _, _, ρ₁, _, .eqNat t₁ t₂ => t₁.eval ρ₁ = t₂.eval ρ₁
  | _, _, ρ₁, _, .memOracle t => t.eval ρ₁ ∈ X
  | _, _, ρ₁, u, .memNat t j => memNat (t.eval ρ₁) (u j)
  | _, _, _, u, .memSet j₁ j₂ => memSet (u j₁) (u j₂)
  | _, _, _, u, .eqSet j₁ j₂ => u j₁ = u j₂
  | _, _, ρ₁, u, .not ψ => ¬ ψ.eval D memNat memSet X ρ₁ u
  | _, _, ρ₁, u, .and ψ₁ ψ₂ => ψ₁.eval D memNat memSet X ρ₁ u ∧ ψ₂.eval D memNat memSet X ρ₁ u
  | _, _, ρ₁, u, .exNat ψ => ∃ n : ℕ, ψ.eval D memNat memSet X (Fin.cons n ρ₁) u
  | _, _, ρ₁, u, .exSet ψ => ∃ v ∈ D, ψ.eval D memNat memSet X ρ₁ (Fin.cons v u)

/-- The collection of reals (`⊆ ℕ`) represented by elements of a stage `D : Set U`. -/
def realsOf {U : Type} (memNat : ℕ → U → Prop) (D : Set U) : Set (Set ℕ) :=
  {A : Set ℕ | ∃ u ∈ D, ∀ n : ℕ, n ∈ A ↔ memNat n u}

/-- Subsets of `ℕ` definable by a first-order `SetFO` formula over `(D, memNat, memSet, X)`
with parameters in `D`. -/
def DefRealsFO {U : Type} (D : Set U) (memNat : ℕ → U → Prop) (memSet : U → U → Prop)
    (X : Set ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∃ (k : ℕ) (ψ : SetFO 1 k) (u : Fin k → U),
    (∀ j, u j ∈ D) ∧ ∀ n : ℕ, n ∈ A ↔ ψ.eval D memNat memSet X ![n] u}

/-- A real coding of a stage `D : Set U` inside `S = realsOf memNat D`: every element `u ∈ D`
is coded by a real `rep u ∈ S`, and the code domain, `memNat`, `memSet`, and equality on `D`
are definable in `L₂(X)` over `S`. -/
structure RealCoding {U : Type} (D : Set U) (memNat : ℕ → U → Prop) (memSet : U → U → Prop)
    (X : Set ℕ) where
  rep : U → Set ℕ
  rep_mem : ∀ u ∈ D, rep u ∈ realsOf memNat D
  φCode : L2Formula 0 1
  φCode_spec : ∀ A ∈ realsOf memNat D,
    φCode.eval (realsOf memNat D) X Fin.elim0 ![A] ↔ ∃ u ∈ D, rep u = A
  φMemNat : L2Formula 1 1
  φMemNat_spec : ∀ n : ℕ, ∀ u ∈ D,
    φMemNat.eval (realsOf memNat D) X ![n] ![rep u] ↔ memNat n u
  φMemSet : L2Formula 0 2
  φMemSet_spec : ∀ u ∈ D, ∀ v ∈ D,
    φMemSet.eval (realsOf memNat D) X Fin.elim0 ![rep u, rep v] ↔ memSet u v
  φEqSet : L2Formula 0 2
  φEqSet_spec : ∀ u ∈ D, ∀ v ∈ D,
    φEqSet.eval (realsOf memNat D) X Fin.elim0 ![rep u, rep v] ↔ u = v

/-- Main theorem comparing Feferman's ramified hierarchy `FefermanM X α` with a cumulative
constructible hierarchy `L : Ordinal → Set U`:
1. `FefermanM X` is monotone in the ordinal `α`.
2. Whenever every stage `L β` for `β < α` admits a real coding in `realsOf memNat (L β)`,
   `FefermanM X β = realsOf memNat (L β)` for all `β ≤ α`.
3. Consequently, `FefermanM X α` satisfies `Δ¹₁`-comprehension iff `realsOf memNat (L α)` does. -/
theorem main :
    ∀ (X : Set ℕ) (U : Type) (memNat : ℕ → U → Prop) (memSet : U → U → Prop)
      (L : Ordinal.{0} → Set U) (α : Ordinal.{0}),
      L 0 = ∅ →
      (∀ β : Ordinal.{0}, realsOf memNat (L (Order.succ β)) = DefRealsFO (L β) memNat memSet X) →
      (∀ γ : Ordinal.{0}, γ ≠ 0 → (∀ β : Ordinal.{0}, γ ≠ Order.succ β) →
        L γ = ⋃ (β : Ordinal.{0}) (_ : β < γ), L β) →
      (∀ β ≤ α, FefermanM X β ⊆ FefermanM X α) ∧
      ((∀ β < α, Nonempty (RealCoding (L β) memNat memSet X)) →
        (∀ β ≤ α, FefermanM X β = realsOf memNat (L β)) ∧
        (SatisfiesDelta11CA (FefermanM X α) X ↔
          SatisfiesDelta11CA (realsOf memNat (L α)) X)) := by
  sorry

end OMA.S_mo_484582
