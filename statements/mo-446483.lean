import Mathlib

/-!
# Is determinacy of (some) very long open games consistent?

Source: https://mathoverflow.net/questions/446483

For a first-order sentence `φ` in the language of set theory with a unary predicate `{∈, A}`
and an ordinal `κ`, let `G_φ^κ` be the perfect-information game of length `κ` in which
Players 1 and 2 alternately play elements of `{0, 1}` (with Player 1 going first at `0` and
at all limit stages), and Player 1 wins a play `r ∈ 2^κ` if and only if there exists
`α < κ` such that the relative constructible level `(L_κ[r ↾ α], ∈, r ↾ α)` satisfies `φ`.

Noah Schweber asked whether `ZFC` + "Every `G_φ^{ω₂}` is determined" is consistent relative
to large cardinals, noting that it was not even clear whether `ZFC` proves that some `G_φ^κ`
is not determined.

## Formalization

* `setPredLang`: the first-order language `{∈, A}` with a binary membership relation `mem`
  and a unary predicate `pred`.
* `constructible A α`: the relative constructible level `L_α[A]` as a `ZFSet`, defined by
  transfinite recursion (`L_0[A] = ∅`, `L_{β+1}[A] = Def(L_β[A], ∈, A ∩ L_β[A])`,
  `L_λ[A] = ⋃_{β < λ} L_β[A]`).
* `encodePrefix κ r α hα`: the Kuratowski graph `{(β, r β) | β < α}` of `r ↾ α` as a `ZFSet`.
* `IsEvenOrdinal β`: `β` is of the form `λ + 2n` (`λ` zero or limit), i.e., Player 1's turn.
* `IsDetermined κ W`: either Player 1 or Player 2 has a winning strategy in the game of
  length `κ` on `Bool` with payoff set `W`.
* `main`: there exists a first-order sentence `φ` of `setPredLang` such that the game
  `G_φ^{ω₂}` is not determined (hence `ZFC` + "Every `G_φ^{ω₂}` is determined" is
  inconsistent).
-/

namespace OMA.S_mo_446483

open FirstOrder

/-- Relation symbols for the language `{∈, A}` of relative constructible structures `L_κ[A]`. -/
inductive SetPredRel : ℕ → Type
  | mem : SetPredRel 2
  | pred : SetPredRel 1

/-- The first-order language `{∈, A}` of set theory with a unary predicate. -/
def setPredLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := SetPredRel

/-- The `{∈, A}`-structure `(M, ∈, A ∩ M)` on the elements of a `ZFSet` `M`. -/
abbrev zfStruct (M A : ZFSet.{0}) : setPredLang.Structure { x : ZFSet.{0} // x ∈ M } where
  funMap {_} f := Empty.elim f
  RelMap
    | .mem, v => (v 0 : ZFSet.{0}) ∈ (v 1 : ZFSet.{0})
    | .pred, v => (v 0 : ZFSet.{0}) ∈ A

/-- The definable powerset `Def(M, ∈, A ∩ M)`: all subsets of `M` that are first-order definable
over `(M, ∈, A ∩ M)` with finitely many parameters from `M`. -/
noncomputable def defPowerset (M A : ZFSet.{0}) : ZFSet.{0} :=
  M.powerset.sep fun S =>
    letI := zfStruct M A
    (Set.univ : Set { x : ZFSet.{0} // x ∈ M }).Definable₁ setPredLang
      { x : { x : ZFSet.{0} // x ∈ M } | (x : ZFSet.{0}) ∈ S }

/-- The relative constructible hierarchy `L_α[A]` defined by transfinite recursion on `α`. -/
noncomputable def constructible (A : ZFSet.{0}) (α : Ordinal.{0}) : ZFSet.{0} :=
  Ordinal.limitRecOn α
    ∅
    (fun _ prev => defPowerset prev A)
    (fun l _ f => ZFSet.iUnion (fun β : Set.Iio l => f β.1 β.2))

/-- The ordinal `ω₂ = (ℵ₂).ord`. -/
noncomputable def omega2 : Ordinal.{0} :=
  (Cardinal.aleph 2).ord

/-- The Kuratowski graph `{(β, r β) | β < α}` of the initial segment `r ↾ α` as a `ZFSet`,
where `false` is coded as `0` and `true` is coded as `1`. -/
noncomputable def encodePrefix (κ : Ordinal.{0}) (r : Set.Iio κ → Bool)
    (α : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.pairSep
    (fun x b =>
      ∃ (hx : x.rank < κ),
        b = if r ⟨x.rank, hx⟩ then (1 : Ordinal.{0}).toZFSet else (0 : Ordinal.{0}).toZFSet)
    α.toZFSet
    {(0 : Ordinal.{0}).toZFSet, (1 : Ordinal.{0}).toZFSet}

/-- An ordinal `β` is even (Player 1's turn, with Player 1 going first at `0` and at every
limit stage) iff its remainder modulo `ω` is an even natural number. -/
def IsEvenOrdinal (β : Ordinal.{0}) : Prop :=
  ∃ n : ℕ, β % Ordinal.omega0 = (n : Ordinal.{0}) ∧ Even n

/-- A strategy for Player 1 in a game of length `κ` on `Bool`. -/
abbrev StrategyP1 (κ : Ordinal.{0}) : Type 1 :=
  ∀ (β : Set.Iio κ), IsEvenOrdinal β.1 → (Set.Iio β.1 → Bool) → Bool

/-- A strategy for Player 2 in a game of length `κ` on `Bool`. -/
abbrev StrategyP2 (κ : Ordinal.{0}) : Type 1 :=
  ∀ (β : Set.Iio κ), ¬ IsEvenOrdinal β.1 → (Set.Iio β.1 → Bool) → Bool

/-- A play `r : Set.Iio κ → Bool` is consistent with a Player 1 strategy `σ`. -/
def ConsistentWithP1 (κ : Ordinal.{0}) (σ : StrategyP1 κ) (r : Set.Iio κ → Bool) : Prop :=
  ∀ (β : Set.Iio κ) (hβ : IsEvenOrdinal β.1),
    r β = σ β hβ (fun γ => r ⟨γ.1, Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 γ.2) (Set.mem_Iio.1 β.2))⟩)

/-- A play `r : Set.Iio κ → Bool` is consistent with a Player 2 strategy `τ`. -/
def ConsistentWithP2 (κ : Ordinal.{0}) (τ : StrategyP2 κ) (r : Set.Iio κ → Bool) : Prop :=
  ∀ (β : Set.Iio κ) (hβ : ¬ IsEvenOrdinal β.1),
    r β = τ β hβ (fun γ => r ⟨γ.1, Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 γ.2) (Set.mem_Iio.1 β.2))⟩)

/-- Player 1's strategy `σ` is winning for the payoff set `W`. -/
def IsWinningP1 (κ : Ordinal.{0}) (W : Set (Set.Iio κ → Bool)) (σ : StrategyP1 κ) : Prop :=
  ∀ r, ConsistentWithP1 κ σ r → r ∈ W

/-- Player 2's strategy `τ` is winning for the payoff set `W`. -/
def IsWinningP2 (κ : Ordinal.{0}) (W : Set (Set.Iio κ → Bool)) (τ : StrategyP2 κ) : Prop :=
  ∀ r, ConsistentWithP2 κ τ r → r ∉ W

/-- The game of length `κ` on `Bool` with payoff set `W` is determined. -/
def IsDetermined (κ : Ordinal.{0}) (W : Set (Set.Iio κ → Bool)) : Prop :=
  (∃ σ, IsWinningP1 κ W σ) ∨ (∃ τ, IsWinningP2 κ W τ)

/-- The payoff set of the open game `G_φ^κ`:
`{ r ∈ 2^κ | ∃ α < κ, (L_κ[r ↾ α], ∈, r ↾ α) ⊨ φ }`. -/
def openGamePayoff (κ : Ordinal.{0}) (φ : setPredLang.Sentence) : Set (Set.Iio κ → Bool) :=
  { r | ∃ α : Ordinal.{0}, α < κ ∧
      let A := encodePrefix κ r α
      letI : setPredLang.Structure { x : ZFSet.{0} // x ∈ constructible A κ } :=
        zfStruct (constructible A κ) A
      φ.Realize { x : ZFSet.{0} // x ∈ constructible A κ } }

/-- There is a first-order sentence `φ` in `{∈, A}` such that the open game `G_φ^{ω₂}`
is not determined. -/
theorem main : ∃ φ : setPredLang.Sentence, ¬ IsDetermined omega2 (openGamePayoff omega2 φ) := by
  sorry

end OMA.S_mo_446483
