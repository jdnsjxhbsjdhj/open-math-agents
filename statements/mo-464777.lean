import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-!
# Closure of a pointclass under universal real quantification

Source: https://mathoverflow.net/questions/464777
Credit: @592pmp4wyd-dot

Assume `AD⁺`. Let `Γ` be a pointclass with `P(ℝ) ∩ L(Γ) = Γ` and
`L(Γ) ⊨ AD_ℝ + DC`, and let `Ξ` be the pointclass with the separation
property at the first Wadge level above `Γ`: since `o(Γ)` has
uncountable cofinality, the Wadge degrees of rank `o(Γ)` are
non-self-dual, say `d₀` and `d₁` (dual to each other), exactly one of
`{A : A ≤_w d₀}` and `{A : A ≤_w d₁}` has the separation property, and
`Ξ` is that one. Is `Ξ` closed under `∀^ℝ`, i.e. for every
`A ⊆ ℝ × ℝ` in `Ξ` (via the usual pairing of reals), is
`{x : ∀ y, (x, y) ∈ A}` in `Ξ`? `main` asserts that it is, for every
such `Γ` and choice of `Ξ`. (That `Ξ` is closed under `∃^ℝ` is known,
by Steel; it is not assumed here.)

What is concrete: a real is a subset of `ω`; a pointclass is a class of
sets of reals, closed under Wadge reducibility; `A ≤_w B` means
`A = f⁻¹(B)` for a continuous `f : ℝ → ℝ`, continuity being the usual
finite-initial-segment condition; complements are relative to `ℝ`;
separation, and closure under `∀^ℝ` (with `A ⊆ ℝ × ℝ` coded by a
pairing of reals), are defined directly; an inner model is a transitive
class containing every ordinal and closed under pairing, union and
separation by a member; first-order satisfaction in a class, dependent
choice, and determinacy of definable games on reals are defined from an
explicit formula syntax. Mathlib has no `AD⁺`, no `L(Γ)`, and no Wadge
hierarchy, so those are recorded as explicit characterizing data that
`main` quantifies over: the operator `L(-)` (an inner model, minimal
among inner models containing codes for the members of its argument),
the Wadge rank function (monotone under `≤_w`, invariant under
complement, with `o(Γ)` the height of `Γ`: ranks of members of `Γ` lie
below `o(Γ)` and are cofinal in it), a pairing of reals (bijective and
continuous in both directions), and a coding of sequences of reals.
`AD⁺` is recorded as dependent choice in the ambient universe together
with determinacy of every game on naturals; `L(Γ) ⊨ AD_ℝ + DC` as
dependent choice in `L(Γ)` together with determinacy of its definable
games on reals. No relation between the separation choice defining `Ξ`
and closure under `∀^ℝ` is assumed: that closure is exactly `main`.
-/

namespace OMA.S_mo_464777

/-- Kuratowski ordered pair of sets. -/
def pairZF (x y : ZFSet) : ZFSet := {{x}, {x, y}}

/-- A real, coded as a subset of `ω`. -/
def IsReal (x : ZFSet) : Prop := x ⊆ ZFSet.omega

/-- Two reals agree on the first `m` coordinates: they have the same
members below `m` (members of `ω` being von Neumann naturals). -/
def AgreeBelow (x y m : ZFSet) : Prop :=
  ∀ k ∈ m, (k ∈ x ↔ k ∈ y)

/-- A continuous map on reals: it sends reals to reals, and the first
`n` coordinates of the output are determined by finitely many
coordinates of the input. -/
def ContinuousReal (f : ZFSet → ZFSet) : Prop :=
  (∀ x, IsReal x → IsReal (f x)) ∧
    ∀ x, IsReal x → ∀ n ∈ ZFSet.omega,
      ∃ m ∈ ZFSet.omega, ∀ y, IsReal y → AgreeBelow x y m →
        AgreeBelow (f x) (f y) n

/-- Wadge reducibility: `A ≤_w B` if `A` is the continuous preimage
of `B`. -/
def WadgeLE (A B : Set ZFSet) : Prop :=
  ∃ f : ZFSet → ZFSet, ContinuousReal f ∧
    ∀ x, IsReal x → (x ∈ A ↔ f x ∈ B)

/-- Complement of a set of reals, relative to `ℝ`. -/
def complReal (A : Set ZFSet) : Set ZFSet :=
  {x | IsReal x ∧ x ∉ A}

/-- A pointclass: a class of sets of reals closed under Wadge
reducibility. -/
def Pointclass (Γ : Set (Set ZFSet)) : Prop :=
  (∀ A ∈ Γ, ∀ x ∈ A, IsReal x) ∧
    ∀ A ∈ Γ, ∀ B, (∀ x ∈ B, IsReal x) → WadgeLE B A → B ∈ Γ

/-- The separation property for a pointclass: any two disjoint members
are separated by a member whose complement is also a member. -/
def Separation (Γ : Set (Set ZFSet)) : Prop :=
  ∀ A ∈ Γ, ∀ B ∈ Γ, (∀ x, x ∈ A → x ∉ B) →
    ∃ C ∈ Γ, complReal C ∈ Γ ∧ (∀ x ∈ A, x ∈ C) ∧
      ∀ x ∈ B, x ∉ C

/-- A class of sets is transitive if it is closed under members. -/
def TransitiveClass (C : Set ZFSet) : Prop :=
  ∀ x ∈ C, ∀ y ∈ x, y ∈ C

/-- Von Neumann ordinal: a transitive set of transitive sets, linearly
ordered by membership. -/
def IsOrdinal (α : ZFSet) : Prop :=
  (∀ y ∈ α, y ⊆ α) ∧ (∀ y ∈ α, ∀ z ∈ y, z ⊆ y) ∧
    ∀ y ∈ α, ∀ z ∈ α, y ∈ z ∨ y = z ∨ z ∈ y

/-- An inner model: a transitive class containing every ordinal, closed
under pairing, union, and separation by one of its members. -/
def InnerModel (C : Set ZFSet) : Prop :=
  TransitiveClass C ∧ (∀ α, IsOrdinal α → α ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, pairZF x y ∈ C) ∧
    (∀ x ∈ C, ZFSet.sUnion x ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, x.sep (fun z => z ∈ y) ∈ C)

/-- First-order formulas in the language of set theory, with de Bruijn
indices into an environment list. -/
inductive Formula where
  | mem : ℕ → ℕ → Formula
  | eq : ℕ → ℕ → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | ex : Formula → Formula

/-- Satisfaction of a formula in a class `C`, by recursion on the
formula; the existential quantifier ranges over `C`. -/
def Sat (C : Set ZFSet) : Formula → List ZFSet → Prop
  | .mem i j, env => env.getD i ∅ ∈ env.getD j ∅
  | .eq i j, env => env.getD i ∅ = env.getD j ∅
  | .not φ, env => ¬ Sat C φ env
  | .and φ ψ, env => Sat C φ env ∧ Sat C ψ env
  | .ex φ, env => ∃ x ∈ C, Sat C φ (x :: env)

/-- Dependent choice in `C`, for relations belonging to `C`. -/
def DependentChoiceIn (C : Set ZFSet) : Prop :=
  ∀ R ∈ C, (∀ x ∈ C, ∃ y ∈ C, pairZF x y ∈ R) →
    ∀ x₀ ∈ C, ∃ f : ℕ → ZFSet, f 0 = x₀ ∧
      ∀ n, f n ∈ C ∧ pairZF (f n) (f (n + 1)) ∈ R

/-- A real of `C`, coded as a subset of `ω` belonging to `C`. -/
def RealIn (C : Set ZFSet) (r : ZFSet) : Prop :=
  r ∈ C ∧ IsReal r

/-- The characterizing data for the situation in the source: the
pointclass `Γ`, its height `o(Γ)`, representatives `d₀`, `d₁` of the
two non-self-dual Wadge degrees of rank `o(Γ)`, the chosen degree `d`
whose downward Wadge class `Ξ` has separation, the operator `L(-)`,
the Wadge rank function, a pairing of reals, and a coding of sequences
of reals, together with `AD⁺` in the ambient universe and
`P(ℝ) ∩ L(Γ) = Γ` with `L(Γ) ⊨ AD_ℝ + DC`. -/
structure PointclassSystem where
  /-- The pointclass `Γ`. -/
  Gamma : Set (Set ZFSet)
  /-- The height `o(Γ)` of `Γ`. -/
  oGamma : ZFSet
  /-- A representative of one Wadge degree of rank `o(Γ)`. -/
  d0 : Set ZFSet
  /-- A representative of the dual Wadge degree. -/
  d1 : Set ZFSet
  /-- The representative whose downward class is `Ξ`. -/
  d : Set ZFSet
  /-- The relative constructible universe operator `L(-)`. -/
  Lof : Set (Set ZFSet) → Set ZFSet
  /-- The Wadge rank of a set of reals. -/
  wrank : Set ZFSet → ZFSet
  /-- Pairing of reals, coding `ℝ × ℝ` as `ℝ`. -/
  pairReal : ZFSet → ZFSet → ZFSet
  /-- Code of a sequence of reals, as a single set. -/
  seqCode : (ℕ → ZFSet) → ZFSet
  /-- `Γ` is a pointclass. -/
  Gamma_pointclass : Pointclass Gamma
  /-- `L(Γ)` is an inner model, and `L(-)` is minimal: any inner model
  containing a code for every member of `Γ` contains `L(Γ)`. -/
  Lof_inner : InnerModel (Lof Gamma)
  Lof_minimal : ∀ C : Set ZFSet, InnerModel C →
    (∀ A ∈ Gamma, ∃ a ∈ C, ∀ x, x ∈ a ↔ x ∈ A) → Lof Gamma ⊆ C
  /-- `P(ℝ) ∩ L(Γ) = Γ`: the sets of reals coded in `L(Γ)` are exactly
  the members of `Γ`. -/
  PcapL : ∀ A : Set ZFSet, (∀ x ∈ A, IsReal x) →
    (A ∈ Gamma ↔ ∃ a ∈ Lof Gamma, ∀ x, x ∈ a ↔ x ∈ A)
  /-- `o(Γ)` is an ordinal of uncountable cofinality: `ω < o(Γ)`, and
  every countable sequence of ordinals below `o(Γ)` is bounded below
  `o(Γ)`. -/
  oGamma_ordinal : IsOrdinal oGamma ∧ ZFSet.omega ∈ oGamma ∧
    ∀ f : ℕ → ZFSet, (∀ n, f n ∈ oGamma) →
      ∃ α ∈ oGamma, ∀ n, f n ∈ α
  /-- Wadge ranks are ordinals, monotone under `≤_w`, and invariant
  under complement. -/
  wrank_ordinal : ∀ A : Set ZFSet, (∀ x ∈ A, IsReal x) →
    IsOrdinal (wrank A)
  wrank_mono : ∀ A B : Set ZFSet, WadgeLE A B →
    wrank A ⊆ wrank B
  wrank_compl : ∀ A : Set ZFSet, wrank (complReal A) = wrank A
  /-- `o(Γ)` is the height of `Γ`: ranks of members of `Γ` lie below
  `o(Γ)` and are cofinal in it. -/
  oGamma_height : (∀ A ∈ Gamma, wrank A ∈ oGamma) ∧
    ∀ α ∈ oGamma, ∃ A ∈ Gamma, α ∈ wrank A ∨ α = wrank A
  /-- `d₀` and `d₁` are sets of reals of Wadge rank exactly `o(Γ)`,
  dual to each other, and non-self-dual: neither is Wadge reducible to
  its complement. -/
  d0_spec : (∀ x ∈ d0, IsReal x) ∧ wrank d0 = oGamma ∧
    ¬ WadgeLE d0 (complReal d0)
  d1_spec : (∀ x ∈ d1, IsReal x) ∧ wrank d1 = oGamma ∧
    ¬ WadgeLE d1 (complReal d1) ∧ d1 = complReal d0
  /-- `d` is one of `d₀`, `d₁`; writing `Ξ = {A : A ≤_w d}` and `Ξ'`
  for the downward class of the other degree, `Ξ` has the separation
  property and `Ξ'` does not. -/
  d_choice : d = d0 ∨ d = d1
  Xi_separation : Separation {A : Set ZFSet.{0} | (∀ x ∈ A, IsReal x) ∧ WadgeLE A d}
  other_no_separation :
    ¬ Separation {A : Set ZFSet.{0} | (∀ x ∈ A, IsReal x) ∧
      WadgeLE A (complReal d)}
  /-- The pairing of reals is a bijection `ℝ × ℝ → ℝ`, continuous in
  both directions: pairing is continuous in each argument jointly in
  the finite-initial-segment sense, and each projection is
  continuous. -/
  pairReal_spec : (∀ x y, IsReal x → IsReal y → IsReal (pairReal x y)) ∧
    (∀ x y x' y', IsReal x → IsReal y → IsReal x' → IsReal y' →
      pairReal x y = pairReal x' y' → x = x' ∧ y = y') ∧
    (∀ z, IsReal z → ∃ x y, IsReal x ∧ IsReal y ∧ pairReal x y = z) ∧
    (∀ x y, IsReal x → IsReal y → ∀ n ∈ ZFSet.omega,
      ∃ m ∈ ZFSet.omega, ∀ x' y', IsReal x' → IsReal y' →
        AgreeBelow x x' m → AgreeBelow y y' m →
        AgreeBelow (pairReal x y) (pairReal x' y') n) ∧
    ∀ z, IsReal z → ∀ n ∈ ZFSet.omega,
      ∃ m ∈ ZFSet.omega, ∀ z' x y x' y',
        IsReal z' → pairReal x y = z → pairReal x' y' = z' →
        AgreeBelow z z' m →
        AgreeBelow x x' n ∧ AgreeBelow y y' n
  /-- The sequence code is injective. -/
  seqCode_inj : Function.Injective seqCode
  /-- `AD⁺` in the ambient universe: dependent choice, and every game
  on naturals (players alternately playing naturals, payoff an
  arbitrary set of plays) is determined. -/
  ADplus : DependentChoiceIn (Set.univ : Set ZFSet.{0}) ∧
    ∀ payoff : Set (ℕ → ℕ),
      (∃ σ : List ℕ → ℕ,
        ∀ play : ℕ → ℕ,
          (∀ n, play (2 * n) =
            σ (List.ofFn fun i : Fin (2 * n) => play i)) →
          play ∈ payoff) ∨
      (∃ τ : List ℕ → ℕ,
        ∀ play : ℕ → ℕ,
          (∀ n, play (2 * n + 1) =
            τ (List.ofFn fun i : Fin (2 * n + 1) => play i)) →
          play ∉ payoff)
  /-- `L(Γ) ⊨ AD_ℝ + DC`: dependent choice in `L(Γ)`, and every
  definable game on reals of `L(Γ)` (payoff defined by a formula with
  a parameter from `L(Γ)`) is determined by a strategy. -/
  L_ADR_DC : DependentChoiceIn (Lof Gamma) ∧
    ∀ (φ : Formula) (a : ZFSet), a ∈ Lof Gamma →
      (∃ σ : List ZFSet → ZFSet,
        ∀ play : ℕ → ZFSet,
          (∀ n, RealIn (Lof Gamma) (play n)) →
          (∀ n, play (2 * n) =
            σ (List.ofFn fun i : Fin (2 * n) => play i)) →
          Sat (Lof Gamma) φ [seqCode play, a]) ∨
      (∃ τ : List ZFSet → ZFSet,
        ∀ play : ℕ → ZFSet,
          (∀ n, RealIn (Lof Gamma) (play n)) →
          (∀ n, play (2 * n + 1) =
            τ (List.ofFn fun i : Fin (2 * n + 1) => play i)) →
          ¬ Sat (Lof Gamma) φ [seqCode play, a])

/-- Under `AD⁺`, for `Γ` a pointclass with `P(ℝ) ∩ L(Γ) = Γ` and
`L(Γ) ⊨ AD_ℝ + DC`, the pointclass `Ξ = {A : A ≤_w d}` at the first
Wadge level above `Γ` which has the separation property is closed
under universal real quantification: for every `A ⊆ ℝ × ℝ` whose code
under the pairing of reals lies in `Ξ`, the set
`{x : ∀ y, (x, y) ∈ A}` lies in `Ξ`. -/
theorem main :
    ∀ (S : PointclassSystem) (A : Set ZFSet),
      (∀ p ∈ A, ∃ x y, IsReal x ∧ IsReal y ∧ p = pairZF x y) →
      (∀ x ∈ {z | ∃ x y, IsReal x ∧ IsReal y ∧
          pairZF x y ∈ A ∧ z = S.pairReal x y}, IsReal x) →
      WadgeLE {z | ∃ x y, IsReal x ∧ IsReal y ∧
          pairZF x y ∈ A ∧ z = S.pairReal x y} S.d →
      WadgeLE {x | IsReal x ∧
          ∀ y, IsReal y → pairZF x y ∈ A} S.d := by
  sorry

end OMA.S_mo_464777
