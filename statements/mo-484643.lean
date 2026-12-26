import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-!
# Correspondence between extender and HOD-like mice

Source: https://mathoverflow.net/questions/484643
Credit: @592pmp4wyd-dot

The source compares pure-extender mice with least-branch (HOD-like) mice,
which also carry information about their own iteration strategy.  The
definite special case formalized in `main` is the one the source isolates.
Let `M` be the least-branch mouse and `N` the pure-extender mouse for
`AD_ℝ + DC`, understood as follows.

* `M` is the minimal iterable inner model with `κ` Woodin cardinals with
  supremum `λ_M`, where `κ` is the least measurable cardinal of `M`, and
  `M` is self-iterable below `λ_M` (strictly, `M|λ_M` is least-branch: its
  iteration strategy is definable over it).
* `N` is the minimal iterable inner model with a limit `λ_N` of Woodin
  cardinals and of `λ_N`-many `< λ_N`-strong cardinals; in `N`, the `HOD`
  of the derived model at `λ_N` is an iterate of `M`.

The expected picture (unproved in the source) is that `M` and `N` agree
below their least Woodin cardinals; that for each relevant `α`, the
`(1+α)`-th Woodin cardinal of `M` is the least Woodin cardinal of `N`
above `α`-many `< λ_N`-strong cardinals of `N`; and that
`K^{M|λ_M} = N|λ_M`, where `K` is the extender-based core model.  The
question is whether, in this special case, `N` is (first-order) definable
in `M`.  `main` asserts the expected picture together with that
definability.

Mathlib has no inner model theory, mice, extenders, derived models or
core models, so the missing theory is recorded as explicit characterizing
data that `main` quantifies over, in the style of other statements in this
repository.  What is concrete here: sets are `ZFSet`s; an inner model is a
transitive class containing every ordinal and closed under pairing, union
and separation by a member; ordinals, cardinals, measurable cardinals
(nonprincipal ultrafilter in the model), elementary embeddings (for every
first-order formula in the language of set theory, with satisfaction
defined by recursion on an explicit formula syntax), strong cardinals and
Woodin cardinals (via such embeddings), first-order definability in a
model, dependent choice, and determinacy of definable games on reals are
all defined from those primitives.  The recorded data are the initial
segments `C|δ`, the extender-based core model operator `K`, `HOD`, the
derived model operator, the iteration relation, and a coding of sequences
of reals, each constrained by its standard characterizing properties
(transitivity, ordinal height, monotonicity, exhaustiveness, being an
inner model contained in the ambient segment, idempotence of `K`,
reflexivity/transitivity of iteration and preservation of inner models
and Woodin cardinals under iteration, injectivity of the sequence code).
No relation between `M` and `N` beyond the hypotheses in the source is
assumed: agreement below the least Woodins, the Woodin/strong
correspondence, `K^{M|λ_M} = N|λ_M`, and definability of `N` in `M` are
exactly `main`.
-/

namespace OMA.S_mo_484643

/-- Kuratowski ordered pair of sets. -/
def pairZF (x y : ZFSet) : ZFSet := {{x}, {x, y}}

/-- A class of sets is transitive if it is closed under members. -/
def TransitiveClass (C : Set ZFSet) : Prop :=
  ∀ x ∈ C, ∀ y ∈ x, y ∈ C

/-- Von Neumann ordinal: a transitive set of transitive sets, linearly
ordered by membership. -/
def IsOrdinal (α : ZFSet) : Prop :=
  (∀ y ∈ α, y ⊆ α) ∧ (∀ y ∈ α, ∀ z ∈ y, z ⊆ y) ∧
    ∀ y ∈ α, ∀ z ∈ α, y ∈ z ∨ y = z ∨ z ∈ y

/-- Successor ordinal `α ∪ {α}`. -/
def succOrd (α : ZFSet) : ZFSet := insert α α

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

/-- Satisfaction of a formula in a class `C`, by recursion on the formula;
the existential quantifier ranges over `C`. -/
def Sat (C : Set ZFSet) : Formula → List ZFSet → Prop
  | .mem i j, env => env.getD i ∅ ∈ env.getD j ∅
  | .eq i j, env => env.getD i ∅ = env.getD j ∅
  | .not φ, env => ¬ Sat C φ env
  | .and φ ψ, env => Sat C φ env ∧ Sat C ψ env
  | .ex φ, env => ∃ x ∈ C, Sat C φ (x :: env)

/-- `N` is first-order definable in `M` (with a parameter from `M`):
`N = {x ∈ M : M ⊨ φ(x, a)}` for some formula `φ` and `a ∈ M`. -/
def DefinableIn (M N : Set ZFSet) : Prop :=
  ∃ (φ : Formula) (a : ZFSet), a ∈ M ∧
    ∀ x, x ∈ N ↔ x ∈ M ∧ Sat M φ [x, a]

/-- A class function `j` is elementary on `C` if it maps `C` into `C` and
preserves satisfaction of every formula with parameters from `C`. -/
def Elementary (C : Set ZFSet) (j : ZFSet → ZFSet) : Prop :=
  (∀ x ∈ C, j x ∈ C) ∧
    ∀ (φ : Formula) (env : List ZFSet), (∀ x ∈ env, x ∈ C) →
      (Sat C φ env ↔ Sat C φ (env.map j))

/-- `κ` is the critical point of `j`: `j` fixes every ordinal below `κ`
and moves `κ` up. -/
def Crit (j : ZFSet → ZFSet) (κ : ZFSet) : Prop :=
  IsOrdinal κ ∧ (∀ α ∈ κ, j α = α) ∧ κ ∈ j κ

/-- A bijection between `α` and `κ` coded by a set of ordered pairs
belonging to `C`. -/
def BijectionIn (C : Set ZFSet) (α κ : ZFSet) : Prop :=
  ∃ f ∈ C, (∀ a ∈ α, ∃! b, b ∈ κ ∧ pairZF a b ∈ f) ∧
    ∀ b ∈ κ, ∃! a, a ∈ α ∧ pairZF a b ∈ f

/-- `κ` is a cardinal of the inner model `C`. -/
def CardinalIn (C : Set ZFSet) (κ : ZFSet) : Prop :=
  IsOrdinal κ ∧ ∀ α ∈ κ, ¬ BijectionIn C α κ

/-- `κ` is measurable in `C`: a cardinal carrying a nonprincipal
ultrafilter belonging to `C`. -/
def MeasurableIn (C : Set ZFSet) (κ : ZFSet) : Prop :=
  CardinalIn C κ ∧ ∃ U ∈ C, κ ∈ U ∧ ∅ ∉ U ∧
    (∀ X ∈ U, X ⊆ κ) ∧
    (∀ X ∈ U, ∀ Y ⊆ κ, X ⊆ Y → Y ∈ U) ∧
    (∀ X ∈ U, ∀ Y ∈ U, X.sep (fun z => z ∈ Y) ∈ U) ∧
    (∀ X ⊆ κ, X ∈ U ∨ κ.sep (fun z => z ∉ X) ∈ U) ∧
    ∀ α ∈ κ, ({α} : ZFSet) ∉ U

/-- `κ` is strong in `C`: for every ordinal `λ` there is an elementary
embedding of `C` with critical point `κ` moving `κ` above `λ`. -/
def StrongIn (C : Set ZFSet) (κ : ZFSet) : Prop :=
  CardinalIn C κ ∧ ∀ lam, IsOrdinal lam →
    ∃ j : ZFSet → ZFSet, Elementary C j ∧ Crit j κ ∧ lam ∈ j κ

/-- `δ` is Woodin in `C`: for every function `f : δ → δ` in `C` there is
a cardinal `κ < δ` closed under `f` carrying an elementary embedding of
`C` with critical point `κ` moving `κ` above `δ`. -/
def WoodinIn (C : Set ZFSet) (δ : ZFSet) : Prop :=
  CardinalIn C δ ∧ ∀ f ∈ C,
    (∀ a ∈ δ, ∃! b, b ∈ δ ∧ pairZF a b ∈ f) →
    ∃ κ ∈ δ, CardinalIn C κ ∧
      (∀ a ∈ κ, ∀ b, pairZF a b ∈ f → b ∈ κ) ∧
      ∃ j : ZFSet → ZFSet, Elementary C j ∧ Crit j κ ∧ δ ∈ j κ

/-- `δ` is the least Woodin cardinal of `C` above the bound `β`. -/
def LeastWoodinAbove (C : Set ZFSet) (β δ : ZFSet) : Prop :=
  WoodinIn C δ ∧ β ∈ δ ∧
    ∀ δ', WoodinIn C δ' → β ∈ δ' → δ ⊆ δ'

/-- Dependent choice in `C`, for relations belonging to `C`. -/
def DependentChoiceIn (C : Set ZFSet) : Prop :=
  ∀ R ∈ C, (∀ x ∈ C, ∃ y ∈ C, pairZF x y ∈ R) →
    ∀ x₀ ∈ C, ∃ f : ℕ → ZFSet, f 0 = x₀ ∧
      ∀ n, f n ∈ C ∧ pairZF (f n) (f (n + 1)) ∈ R

/-- A real of `C`, coded as a subset of `ω` belonging to `C`. -/
def RealIn (C : Set ZFSet) (r : ZFSet) : Prop := r ∈ C ∧ r ⊆ ZFSet.omega

/-- The characterizing data for the two mice and the operators the source
uses: initial segments, the extender-based core model `K`, `HOD`, the
derived model, iteration, and coding of sequences of reals. -/
structure MouseSystem where
  /-- The least-branch mouse `M`. -/
  M : Set ZFSet
  /-- The pure-extender mouse `N`. -/
  N : Set ZFSet
  /-- The least measurable cardinal `κ` of `M`. -/
  kappa : ZFSet
  /-- The supremum `λ_M` of the `κ` Woodin cardinals of `M`. -/
  lamM : ZFSet
  /-- The limit `λ_N` of Woodin cardinals of `N`. -/
  lamN : ZFSet
  /-- The Woodin cardinals of `M`, indexed by ordinals below `κ`. -/
  woodinM : ZFSet → ZFSet
  /-- The `< λ_N`-strong cardinals of `N`, indexed by ordinals below
  `λ_N`. -/
  strongN : ZFSet → ZFSet
  /-- Initial segment `C|δ` of a class `C` at height `δ`. -/
  seg : Set ZFSet → ZFSet → Set ZFSet
  /-- The extender-based core model operator `K`. -/
  coreK : Set ZFSet → Set ZFSet
  /-- The hereditarily ordinal definable inner model operator. -/
  hod : Set ZFSet → Set ZFSet
  /-- The derived model at a limit of Woodin cardinals. -/
  derived : Set ZFSet → ZFSet → Set ZFSet
  /-- `iterateOf C D`: `D` is an iterate of `C`. -/
  iterateOf : Set ZFSet → Set ZFSet → Prop
  /-- Code of a sequence of reals, as a single set. -/
  seqCode : (ℕ → ZFSet) → ZFSet
  /-- No ordinal is a member of itself. -/
  ordinal_irrefl : ∀ α : ZFSet.{0}, IsOrdinal α → α ∉ α
  /-- Segments are contained in the class, transitive, of the stated
  ordinal height, monotone in the height, and coded by a member of the
  class. -/
  seg_spec : ∀ (C : Set ZFSet) (δ : ZFSet), IsOrdinal δ →
    seg C δ ⊆ C ∧ TransitiveClass (seg C δ) ∧
      (∀ α, IsOrdinal α → (α ∈ seg C δ ↔ α ∈ δ)) ∧
      (∀ δ', IsOrdinal δ' → δ ⊆ δ' → seg C δ ⊆ seg C δ') ∧
      ∃ s ∈ C, ∀ x, x ∈ s ↔ x ∈ seg C δ
  seg_exhaustive : ∀ (C : Set ZFSet) (x : ZFSet), x ∈ C →
    ∃ δ, IsOrdinal δ ∧ x ∈ seg C δ
  /-- `K` of a segment is an inner model contained in it, and `K` is
  idempotent. -/
  coreK_spec : ∀ S : Set ZFSet, InnerModel (coreK S) ∧ coreK S ⊆ S ∧
    coreK (coreK S) = coreK S
  /-- `HOD` of a class is an inner model contained in it. -/
  hod_spec : ∀ C : Set ZFSet, InnerModel (hod C) ∧ hod C ⊆ C
  /-- The derived model at `λ` is an inner model contained in the class. -/
  derived_spec : ∀ (C : Set ZFSet) (lam : ZFSet), IsOrdinal lam →
    InnerModel (derived C lam) ∧ derived C lam ⊆ C
  /-- Iteration is reflexive and transitive, and iterates of inner models
  are inner models still carrying Woodin cardinals wherever the original
  did (at some height). -/
  iterate_refl : ∀ C : Set ZFSet, iterateOf C C
  iterate_trans : ∀ C D E : Set ZFSet,
    iterateOf C D → iterateOf D E → iterateOf C E
  iterate_inner : ∀ C D : Set ZFSet,
    InnerModel C → iterateOf C D → InnerModel D
  iterate_woodin : ∀ (C D : Set ZFSet) (δ : ZFSet),
    iterateOf C D → WoodinIn C δ → ∃ δ', WoodinIn D δ'
  /-- The sequence code is injective. -/
  seqCode_inj : Function.Injective seqCode
  /-- `M` and `N` are inner models. -/
  M_inner : InnerModel M
  N_inner : InnerModel N
  /-- `κ` is the least measurable cardinal of `M`. -/
  kappa_least_measurable : MeasurableIn M kappa ∧
    ∀ μ, MeasurableIn M μ → kappa ⊆ μ
  /-- `M` has `κ` Woodin cardinals, increasing, with supremum `λ_M`. -/
  woodinM_spec : IsOrdinal lamM ∧
    (∀ α ∈ kappa, WoodinIn M (woodinM α) ∧ woodinM α ∈ lamM) ∧
    (∀ α ∈ kappa, ∀ β ∈ kappa, α ∈ β → woodinM α ∈ woodinM β) ∧
    ∀ δ ∈ lamM, ∃ α ∈ kappa, δ ∈ woodinM α ∨ δ = woodinM α
  /-- `M` is iterable, and self-iterable below `λ_M`: the iteration
  strategy of `M|λ_M` is definable over `M|λ_M` (the least-branch
  property), coded as a definable class of pairs `(t, b)` where `t`
  ranges over members of `M|λ_M` and `b` is the chosen branch code. -/
  M_iterable : ∃ D, iterateOf M D ∧ D ≠ M
  M_least_branch : ∃ (φ : Formula) (a : ZFSet), a ∈ seg M lamM ∧
    ∀ t ∈ seg M lamM, ∃! b, b ∈ seg M lamM ∧
      Sat (seg M lamM) φ [pairZF t b, a]
  /-- `M` is minimal with these properties: every inner model with a least
  measurable cardinal carrying that many Woodin cardinals with a supremum
  contains `M`. -/
  M_minimal : ∀ P : Set ZFSet, InnerModel P →
    (∃ (κ' lam' : ZFSet) (w : ZFSet → ZFSet),
      MeasurableIn P κ' ∧ (∀ μ, MeasurableIn P μ → κ' ⊆ μ) ∧
      IsOrdinal lam' ∧ (∀ α ∈ κ', WoodinIn P (w α) ∧ w α ∈ lam') ∧
      ∀ δ ∈ lam', ∃ α ∈ κ', δ ∈ w α ∨ δ = w α) →
    M ⊆ P
  /-- `λ_N` is a limit of Woodin cardinals of `N`. -/
  lamN_limit_woodin : IsOrdinal lamN ∧
    (∀ δ ∈ lamN, ∃ δ', δ ∈ δ' ∧ δ' ∈ lamN ∧ WoodinIn N δ') ∧
    ∀ δ, WoodinIn N δ → δ ∈ lamN ∨ lamN ⊆ δ
  /-- `N` has `λ_N`-many `< λ_N`-strong cardinals, increasing and
  cofinal in `λ_N`. -/
  strongN_spec : (∀ α ∈ lamN, StrongIn N (strongN α) ∧ strongN α ∈ lamN) ∧
    (∀ α ∈ lamN, ∀ β ∈ lamN, α ∈ β → strongN α ∈ strongN β) ∧
    ∀ δ ∈ lamN, ∃ α ∈ lamN, δ ∈ strongN α ∨ δ = strongN α
  /-- `N` is iterable. -/
  N_iterable : ∃ D, iterateOf N D ∧ D ≠ N
  /-- `N` is minimal with these properties. -/
  N_minimal : ∀ P : Set ZFSet, InnerModel P →
    (∃ (lam' : ZFSet) (s : ZFSet → ZFSet), IsOrdinal lam' ∧
      (∀ δ ∈ lam', ∃ δ', δ ∈ δ' ∧ δ' ∈ lam' ∧ WoodinIn P δ') ∧
      (∀ α ∈ lam', StrongIn P (s α) ∧ s α ∈ lam')) →
    N ⊆ P
  /-- In `N`, the `HOD` of the derived model at `λ_N` is an iterate of
  `M`. -/
  hod_derived_iterate : iterateOf M (hod (derived N lamN))
  /-- The derived models at `λ_M` and `λ_N` satisfy `AD_ℝ + DC`:
  dependent choice, and every definable game on reals (players playing
  reals of the derived model, payoff defined by a formula with a
  parameter) is determined by a strategy. -/
  derived_AD_DC : ∀ (C : Set ZFSet) (lam : ZFSet),
    (C = M ∧ lam = lamM) ∨ (C = N ∧ lam = lamN) →
    DependentChoiceIn (derived C lam) ∧
    ∀ (φ : Formula) (a : ZFSet), a ∈ derived C lam →
      (∃ σ : List ZFSet → ZFSet,
        ∀ play : ℕ → ZFSet, (∀ n, RealIn (derived C lam) (play n)) →
          (∀ n, play (2 * n) = σ (List.ofFn fun i : Fin (2 * n) => play i)) →
          Sat (derived C lam) φ [seqCode play, a]) ∨
      (∃ τ : List ZFSet → ZFSet,
        ∀ play : ℕ → ZFSet, (∀ n, RealIn (derived C lam) (play n)) →
          (∀ n, play (2 * n + 1) =
            τ (List.ofFn fun i : Fin (2 * n + 1) => play i)) →
          ¬ Sat (derived C lam) φ [seqCode play, a])

/-- The expected picture for the least-branch mouse `M` and the
pure-extender mouse `N` for `AD_ℝ + DC`, together with the definability
of `N` in `M`: `M` and `N` agree below their least Woodin cardinals; for
each `α` with `α + 1 < κ`, the `(1 + α)`-th Woodin cardinal of `M` is the
least Woodin cardinal of `N` above the `α`-th `< λ_N`-strong cardinal of
`N` (so above `α`-many such strong cardinals, with the indexing of
`strongN`); `K^{M|λ_M} = N|λ_M`; and `N` is first-order definable in
`M`. -/
theorem main :
    ∀ (S : MouseSystem),
    (∃ δN, LeastWoodinAbove S.N ∅ δN ∧
      S.seg S.M (S.woodinM ∅) = S.seg S.N δN) ∧
    (∀ α ∈ S.kappa, succOrd α ∈ S.kappa →
      LeastWoodinAbove S.N (S.strongN α) (S.woodinM (succOrd α))) ∧
    S.coreK (S.seg S.M S.lamM) = S.seg S.N S.lamM ∧
    DefinableIn S.M S.N := by
  sorry

end OMA.S_mo_484643
