import Mathlib

/-!
# Ash-Knight-Manasse-Slaman / Chisholm (AKMSC) Forcing Theorem, Automorphic Invariance, and the Covering Obstruction for Generalized Set Recursion

Source: https://mathoverflow.net/questions/380059
- Question: Asks whether there is an analogue of the Ash-Knight-Manasse-Slaman / Chisholm
  (AKMSC) theorem for `E`-recursion (set recursion), contrasting the classical countable
  setting (`ω`-recursion) and its lifting to infinite regular cardinals (`κ`-recursion) with
  the failure of the forcing covering property for admissible partial maps in `E`-recursion.

Conventions & Scope:
- Relational structures are represented by a domain `A` and a family of relations
  `R : ℕ → List A → Prop`.
- `FinCond := List ((ℕ × List ℕ) × Bool)` represents a finite quantifier-free atomic diagram
  condition (a finite conjunction of positive/negative atomic formulas on indices `ℕ`).
- `Extends f q` means the total numbering `f : ℕ → A` agrees with the finite tuple `q : List A`
  on indices `< q.length`.
- `Sat R f σ` means `f` satisfies all atomic assertions in `σ`; `FinSat R q σ` means `q` is
  long enough to interpret every index in `σ` and agrees with some (hence every) total
  extension satisfying `σ`.
- `FormalSigma1 R W p a` expresses that `a ∈ A` satisfies the infinitary `Σ₁` formula built
  from the operator `W : Set (ℕ × FinCond)` with finite parameter tuple `p : List A`:
  there exists a finite `Nodup` tuple `q` extending `p`, and `(n, σ) ∈ W`, with `q[n] = a`
  and `FinSat R q σ`.
- Part 1 (Classical AKMSC Forcing Theorem — Both Directions & `Δ₁` Corollary):
  1. **Forcing Direction (AKMSC `Σ₁`)**: For any countably infinite structure `(A, R)`, any
     subset `U : Set A`, and any countable family of candidate oracle `Σ₁` operators
     `W : ℕ → Set (ℕ × FinCond)`, if for EVERY copy `f : ℕ ≃ A` there exists `e : ℕ` such
     that `W e` enumerates `f⁻¹(U)` from the atomic diagram of `f`, then there exist `e : ℕ`
     and a finite `Nodup` parameter tuple `p : List A` such that
     `∀ a : A, a ∈ U ↔ FormalSigma1 R (W e) p a`.
  2. **Symmetric `Δ₁` AKMSC Corollary**: If for EVERY copy `f : ℕ ≃ A`, BOTH `f⁻¹(U)` and
     `f⁻¹(Uᶜ)` are enumerated by some `W e₁` and `W e₂`, then there exist `e₁, e₂ : ℕ` and a
     SINGLE finite `Nodup` parameter tuple `p : List A` simultaneously defining `U` via `W e₁`
     and `Uᶜ` via `W e₂`.
  3. **Converse Direction**: If `U` is formally `Σ₁`-definable over a finite `Nodup` parameter
     tuple `p` via `W₀`, then on EVERY copy `f : ℕ ≃ A`, the parameter-reindexed operator
     `reindexOp W₀ f p` enumerates `f⁻¹(U)` from the atomic diagram of `f`.
- Part 2 (Automorphic Invariance & `ℒ_{∞,∞}` Orbit Characterization):
  1. Every formally `Σ₁`-definable set over a finite parameter tuple `p` is fixed by every
     automorphism `π ∈ Aut(A, R)` fixing `p` pointwise.
  2. A subset `U : Set A` is automorphically fixed (`∀ π ∈ Aut(A, R), ∀ a, π a ∈ U ↔ a ∈ U`)
     iff `U` is a union of `Aut(A, R)`-orbits.
- Part 3 (Schweber's Covering Condition: Why `κ`-Finite Maps Work and Covering Failure Blocks Generic Copies):
  1. For any infinite cardinal `κ` and any type `A`, the family of subsets of `A` of
     cardinality `< κ` satisfies the single-element covering property (`#S < κ → #(insert a S) < κ`).
  2. Obstruction when covering fails: if a family `𝒫` of partial injections (`List A`) fails
     to cover some element `a₀ : A` above `p₀ ∈ 𝒫` (e.g., all conditions in `𝒫` have range
     contained in a proper subuniverse `M ⊊ A`), then no chain of `𝒫`-conditions starting
     above `p₀` can ever assemble into a surjection `ℕ → A`.
-/

namespace OMA.S_mo_380059

/-- A finite atomic diagram condition: finite list of `((rel_idx, arg_indices), truth_value)`. -/
abbrev FinCond := List ((ℕ × List ℕ) × Bool)

/-- Strict upper bound on all indices occurring in a list of natural numbers. -/
def listBound : List ℕ → ℕ
  | [] => 0
  | i :: t => max (i + 1) (listBound t)

/-- Strict upper bound on all variable indices occurring in a finite condition `σ`. -/
def condBound : FinCond → ℕ
  | [] => 0
  | ((_, l), _) :: t => max (listBound l) (condBound t)

/-- Total numbering `f : ℕ → A` extends the finite tuple `q : List A`. -/
def Extends {A : Type*} (f : ℕ → A) (q : List A) : Prop :=
  ∀ i (hi : i < q.length), f i = q[i]

/-- Satisfaction of a finite atomic diagram condition `σ` by a total numbering `f : ℕ → A`. -/
def Sat {A : Type*} (R : ℕ → List A → Prop) (f : ℕ → A) (σ : FinCond) : Prop :=
  ∀ e ∈ σ, R e.1.1 (e.1.2.map f) ↔ e.2 = true

/-- Finite satisfaction of `σ` by a finite tuple `q : List A`. -/
def FinSat {A : Type*} (R : ℕ → List A → Prop) (q : List A) (σ : FinCond) : Prop :=
  condBound σ ≤ q.length ∧ ∃ f : ℕ → A, Extends f q ∧ Sat R f σ

/-- Formal infinitary `Σ₁`-definability of `a ∈ A` via operator `W` with finite parameter tuple `p`. -/
def FormalSigma1 {A : Type*} (R : ℕ → List A → Prop) (W : Set (ℕ × FinCond))
    (p : List A) (a : A) : Prop :=
  ∃ (q : List A) (n : ℕ) (σ : FinCond),
    q.Nodup ∧ p <+: q ∧ (n, σ) ∈ W ∧
    (∃ hn : n < q.length, q[n] = a) ∧ FinSat R q σ

/-- Reindex all variable indices in a finite condition `σ` by `φ : ℕ → ℕ`. -/
def reindexCond (φ : ℕ → ℕ) (σ : FinCond) : FinCond :=
  σ.map (fun e => ((e.1.1, e.1.2.map φ), e.2))

/-- Parameter-reindexed oracle `Σ₁` operator on a copy `f : ℕ ≃ A` from `(W₀, p)`. -/
def reindexOp {A : Type*} (W₀ : Set (ℕ × FinCond)) (f : ℕ ≃ A) (p : List A) :
    Set (ℕ × FinCond) :=
  {pair | ∃ (n : ℕ) (σ : FinCond) (m : ℕ) (φ : ℕ → ℕ),
    (n, σ) ∈ W₀ ∧
    p.length ≤ m ∧ n < m ∧ condBound σ ≤ m ∧
    (∀ i j, i < m → j < m → φ i = φ j → i = j) ∧
    (∀ i (hi : i < p.length), f (φ i) = p[i]) ∧
    pair = (φ n, reindexCond φ σ)}

/-- Structure automorphism of `(A, R)`. -/
def IsStructAut {A : Type*} (R : ℕ → List A → Prop) (π : A ≃ A) : Prop :=
  ∀ (k : ℕ) (l : List A), R k (l.map π) ↔ R k l

/-- `U` is automorphically fixed in `(A, R)`. -/
def AutomorphicallyFixed {A : Type*} (R : ℕ → List A → Prop) (U : Set A) : Prop :=
  ∀ (π : A ≃ A), IsStructAut R π → ∀ a : A, π a ∈ U ↔ a ∈ U

/-- The `Aut(A, R)`-orbit of an element `a : A`. -/
def StructOrbit {A : Type*} (R : ℕ → List A → Prop) (a : A) : Set A :=
  {b | ∃ π : A ≃ A, IsStructAut R π ∧ π a = b}

theorem main :
    -- Part 1: Classical AKMSC Forcing Theorem (Σ₁ forcing, Δ₁ simultaneous parameters, and converse)
    ((∀ (A : Type) (R : ℕ → List A → Prop) (U : Set A) (W : ℕ → Set (ℕ × FinCond)),
        Nonempty (ℕ ≃ A) →
        (∀ f : ℕ ≃ A, ∃ e : ℕ, ∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W e ∧ Sat R f σ) →
        ∃ (e : ℕ) (p : List A), p.Nodup ∧ ∀ a : A, a ∈ U ↔ FormalSigma1 R (W e) p a) ∧
     (∀ (A : Type) (R : ℕ → List A → Prop) (U : Set A) (W : ℕ → Set (ℕ × FinCond)),
        Nonempty (ℕ ≃ A) →
        (∀ f : ℕ ≃ A,
          (∃ e₁ : ℕ, ∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W e₁ ∧ Sat R f σ) ∧
          (∃ e₂ : ℕ, ∀ n : ℕ, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W e₂ ∧ Sat R f σ)) →
        ∃ (e₁ e₂ : ℕ) (p : List A), p.Nodup ∧
          (∀ a : A, a ∈ U ↔ FormalSigma1 R (W e₁) p a) ∧
          (∀ a : A, a ∉ U ↔ FormalSigma1 R (W e₂) p a)) ∧
     (∀ (A : Type) (R : ℕ → List A → Prop) (U : Set A) (W₀ : Set (ℕ × FinCond)) (p : List A),
        p.Nodup →
        (∀ a : A, a ∈ U ↔ FormalSigma1 R W₀ p a) →
        ∀ f : ℕ ≃ A, ∀ n : ℕ,
          f n ∈ U ↔ ∃ τ, (n, τ) ∈ reindexOp W₀ f p ∧ Sat R f τ)) ∧
    -- Part 2: Automorphic invariance & ℒ_{∞,∞} orbit characterization
    ((∀ (A : Type) (R : ℕ → List A → Prop) (W : Set (ℕ × FinCond)) (p : List A)
        (π : A ≃ A), IsStructAut R π → (∀ x ∈ p, π x = x) →
        ∀ a : A, FormalSigma1 R W p (π a) ↔ FormalSigma1 R W p a) ∧
     (∀ (A : Type) (R : ℕ → List A → Prop) (U : Set A),
        AutomorphicallyFixed R U ↔ U = ⋃ a ∈ U, StructOrbit R a)) ∧
    -- Part 3: Schweber's covering condition (κ-finite always covers; failure of covering blocks generic surjections)
    ((∀ (κ : Cardinal.{0}), Cardinal.aleph0 ≤ κ →
        ∀ (A : Type) (S : Set A) (a : A),
          Cardinal.mk S < κ → Cardinal.mk (insert a S : Set A) < κ) ∧
     (∀ (A : Type) (P : Set (List A)) (p₀ : List A) (a₀ : A),
        (∀ q ∈ P, p₀ <+: q → a₀ ∉ q) →
        ∀ (c : ℕ → List A), (∀ n, c n ∈ P) → p₀ <+: c 0 → (∀ n, c n <+: c (n + 1)) →
        ∀ (f : ℕ → A), (∀ n, Extends f (c n)) → (∀ n, ∃ m, n < (c m).length) →
        ¬ Function.Surjective f)) := by
  sorry

end OMA.S_mo_380059
