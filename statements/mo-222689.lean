import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Sacks minimality without choice

Source: https://mathoverflow.net/questions/222689

Are there a model `M` of `ZF + ¬AC` and a Sacks-generic filter `s ⊆ S_κ^M` over `M`
(where `κ` is either `ω` or inaccessible) such that `M[s]` is not minimal over `M`,
that is, there is a set of ordinals `A ∈ M[s]` with `M ⊂ M[A] ⊂ M[s]`?
-/

namespace OMA.S_mo_222689

/-- First-order formulas in the language `{=, ∈}` of set theory with natural-number variables. -/
inductive Formula : Type
  | eq : ℕ → ℕ → Formula
  | mem : ℕ → ℕ → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | all : ℕ → Formula → Formula

/-- Negation of a formula. -/
def Formula.neg (φ : Formula) : Formula :=
  .imp φ .falsum

/-- Conjunction of two formulas. -/
def Formula.conj (φ ψ : Formula) : Formula :=
  .neg (.imp φ (.neg ψ))

/-- Disjunction of two formulas. -/
def Formula.disj (φ ψ : Formula) : Formula :=
  .imp (.neg φ) ψ

/-- Biconditional of two formulas. -/
def Formula.iff (φ ψ : Formula) : Formula :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Existential quantification of a formula. -/
def Formula.ex (x : ℕ) (φ : Formula) : Formula :=
  .neg (.all x (.neg φ))

/-- Largest variable index appearing in a formula (or `0` if none). -/
def Formula.maxVar : Formula → ℕ
  | .eq x y => max x y
  | .mem x y => max x y
  | .falsum => 0
  | .imp φ ψ => max φ.maxVar ψ.maxVar
  | .all x φ => max x φ.maxVar

/-- Single-variable update of a variable assignment into `ZFSet.{0}`. -/
def updateEnv (ρ : ℕ → ZFSet.{0}) (x : ℕ) (a : ZFSet.{0}) (y : ℕ) : ZFSet.{0} :=
  if y = x then a else ρ y

/-- Tarski satisfaction of a set-theoretic formula in `(M, ∈)`. -/
def Satisfies (M : Set ZFSet.{0}) : Formula → (ℕ → ZFSet.{0}) → Prop
  | .eq x y, ρ => ρ x = ρ y
  | .mem x y, ρ => ρ x ∈ ρ y
  | .falsum, _ => False
  | .imp φ ψ, ρ => Satisfies M φ ρ → Satisfies M ψ ρ
  | .all x φ, ρ => ∀ a ∈ M, Satisfies M φ (updateEnv ρ x a)

/-- Universal validity of a formula in `(M, ∈)` across all assignments into `M`. -/
def Models (M : Set ZFSet.{0}) (φ : Formula) : Prop :=
  ∀ ρ : ℕ → ZFSet.{0}, (∀ n, ρ n ∈ M) → Satisfies M φ ρ

/-- Axiom of Extensionality. -/
def extAxiom : Formula :=
  .all 0 (.all 1 (.imp (.all 2 (.iff (.mem 2 0) (.mem 2 1))) (.eq 0 1)))

/-- Axiom of Empty Set. -/
def emptyAxiom : Formula :=
  .ex 0 (.all 1 (.neg (.mem 1 0)))

/-- Axiom of Pairing. -/
def pairAxiom : Formula :=
  .all 0 (.all 1 (.ex 2 (.all 3 (.iff (.mem 3 2) (.disj (.eq 3 0) (.eq 3 1))))))

/-- Axiom of Union. -/
def unionAxiom : Formula :=
  .all 0 (.ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.conj (.mem 3 0) (.mem 2 3))))))

/-- Axiom of Power Set. -/
def powersetAxiom : Formula :=
  .all 0 (.ex 1 (.all 2 (.iff (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0))))))

/-- Axiom of Infinity. -/
def infinityAxiom : Formula :=
  .ex 0 (.conj
    (.ex 1 (.conj (.mem 1 0) (.all 2 (.neg (.mem 2 1)))))
    (.all 1 (.imp (.mem 1 0)
      (.ex 2 (.conj (.mem 2 0)
        (.all 3 (.iff (.mem 3 2) (.disj (.mem 3 1) (.eq 3 1)))))))))

/-- Axiom of Foundation (Regularity). -/
def foundationAxiom : Formula :=
  .all 0 (.imp (.ex 1 (.mem 1 0))
    (.ex 1 (.conj (.mem 1 0) (.all 2 (.neg (.conj (.mem 2 1) (.mem 2 0)))))))

/-- Instance of the Axiom Schema of Separation for `φ` and element variable `x`
(any additional free variables of `φ` act as universally quantified parameters). -/
def separationAxiom (φ : Formula) (x : ℕ) : Formula :=
  let m := max x φ.maxVar
  let a := m + 1
  let b := m + 2
  .all a (.ex b (.all x (.iff (.mem x b) (.conj (.mem x a) φ))))

/-- Instance of the Axiom Schema of Replacement for `φ` and distinct variables `x ≠ y`
(any additional free variables of `φ` act as universally quantified parameters). -/
def replacementAxiom (φ : Formula) (x y : ℕ) : Formula :=
  let m := max (max x y) φ.maxVar
  let a := m + 1
  let b := m + 2
  let y' := m + 3
  .all a (.imp
    (.all x (.imp (.mem x a)
      (.all y' (.imp (.ex y (.conj (.eq y y') φ))
        (.all y (.imp φ (.eq y y')))))))
    (.ex b (.all y (.iff (.mem y b) (.ex x (.conj (.mem x a) φ))))))

/-- The full first-order axiom set of Zermelo-Fraenkel set theory `ZF`. -/
def zfAxioms : Set Formula :=
  {extAxiom, emptyAxiom, pairAxiom, unionAxiom, powersetAxiom, infinityAxiom, foundationAxiom} ∪
  {ψ | ∃ (φ : Formula) (x : ℕ), ψ = separationAxiom φ x} ∪
  {ψ | ∃ (φ : Formula) (x y : ℕ), x ≠ y ∧ ψ = replacementAxiom φ x y}

/-- The Axiom of Choice: every family of pairwise disjoint nonempty sets has a choice set
meeting each member in a unique element. -/
def acAxiom : Formula :=
  .all 0 (.imp
    (.conj
      (.all 1 (.imp (.mem 1 0) (.ex 3 (.mem 3 1))))
      (.all 1 (.imp (.mem 1 0) (.all 2 (.imp (.mem 2 0)
        (.imp (.ex 3 (.conj (.mem 3 1) (.mem 3 2))) (.eq 1 2)))))))
    (.ex 4 (.all 1 (.imp (.mem 1 0)
      (.ex 3 (.conj (.conj (.mem 3 1) (.mem 3 4))
        (.all 5 (.imp (.conj (.mem 5 1) (.mem 5 4)) (.eq 5 3)))))))))

/-- `M` is a transitive model of `ZF`. -/
def IsTransitiveZFModel (M : Set ZFSet.{0}) : Prop :=
  M.Nonempty ∧ (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧ ∀ φ ∈ zfAxioms, Models M φ

/-- A nonzero von Neumann limit ordinal. -/
def IsLimitOrdinal (δ : ZFSet.{0}) : Prop :=
  δ.IsOrdinal ∧ δ ≠ ∅ ∧ ∀ α ∈ δ, insert α α ∈ δ

/-- `κ` is a (strongly) inaccessible cardinal inside `M`: an uncountable regular ordinal in `M`
such that for no `α < κ` does `P^M(α)` surject onto `κ` in `M`. -/
def IsInaccessibleIn (M : Set ZFSet.{0}) (κ : ZFSet.{0}) : Prop :=
  κ ∈ M ∧ κ.IsOrdinal ∧ ZFSet.omega ∈ κ ∧
  (∀ α ∈ κ, ∀ f ∈ M, ZFSet.IsFunc α κ f →
    ∃ β ∈ κ, ∀ ξ ∈ α, ∀ η ∈ κ, ZFSet.pair ξ η ∈ f → η ∈ β) ∧
  ∀ α ∈ κ, ¬ ∃ g ∈ M,
    ZFSet.IsFunc ((ZFSet.powerset α).sep (· ∈ M)) κ g ∧
    ∀ η ∈ κ, ∃ A ∈ (ZFSet.powerset α).sep (· ∈ M), ZFSet.pair A η ∈ g

/-- The two-element von Neumann ordinal `2 = {0, 1}`. -/
def zfTwo : ZFSet.{0} :=
  {∅, {∅}}

/-- `t` is a binary sequence of ordinal length `α`, i.e., a function `α → 2`. -/
def IsBinSeqOfLen (α t : ZFSet.{0}) : Prop :=
  α.IsOrdinal ∧ ZFSet.IsFunc α zfTwo t

/-- `t` is a binary sequence of length strictly less than `κ`, i.e., `t ∈ 2^{<κ}`. -/
def IsBinSeqLt (κ t : ZFSet.{0}) : Prop :=
  ∃ α ∈ κ, IsBinSeqOfLen α t

/-- Restriction `t ↾ β` of a binary sequence `t` to an ordinal `β`. -/
def restrictSeq (t β : ZFSet.{0}) : ZFSet.{0} :=
  t.sep (fun z => ∃ ξ ∈ β, ∃ b ∈ zfTwo, z = ZFSet.pair ξ b)

/-- One-step extension `t ^ b` of a binary sequence `t` of length `α` with `b ∈ 2`. -/
def snocSeq (α t b : ZFSet.{0}) : ZFSet.{0} :=
  insert (ZFSet.pair α b) t

/-- A node `t` of length `α` is a splitting node of `p` if both `t ^ 0 ∈ p` and `t ^ 1 ∈ p`. -/
def SplitsIn (p α t : ZFSet.{0}) : Prop :=
  snocSeq α t ∅ ∈ p ∧ snocSeq α t {∅} ∈ p

/-- A condition `p ∈ S_κ^M` in the Sacks forcing poset of `M` at `κ` (for `κ = ω`, perfect
downward-closed subtrees of `2^{<ω}` in `M`; for inaccessible `κ`, Kanamori Sacks trees in `M`,
ordered via `q ≤ p` iff `q ⊆ p`). -/
def IsSacksCondition (M : Set ZFSet.{0}) (κ p : ZFSet.{0}) : Prop :=
  p ∈ M ∧
  (∃ t, t ∈ p) ∧
  (∀ t ∈ p, IsBinSeqLt κ t) ∧
  (∀ t ∈ p, ∀ α ∈ κ, IsBinSeqOfLen α t → ∀ β ∈ α, restrictSeq t β ∈ p) ∧
  (∀ t ∈ p, ∃ u ∈ p, ∃ β ∈ κ, IsBinSeqOfLen β u ∧ t ⊆ u ∧ SplitsIn p β u) ∧
  (∀ δ ∈ κ, IsLimitOrdinal δ → ∀ f ∈ M, IsBinSeqOfLen δ f →
    (∀ α ∈ δ, restrictSeq f α ∈ p) → f ∈ p) ∧
  ∀ δ ∈ κ, IsLimitOrdinal δ → ∀ f ∈ M, IsBinSeqOfLen δ f →
    (∀ β ∈ δ, ∃ α ∈ δ, β ⊆ α ∧ SplitsIn p α (restrictSeq f α)) →
    SplitsIn p δ f

/-- The Sacks forcing poset `S_κ^M` as interpreted in `M`. -/
def sacksPoset (M : Set ZFSet.{0}) (κ : ZFSet.{0}) : Set ZFSet.{0} :=
  {p | IsSacksCondition M κ p}

/-- `D` is dense in `(S_κ^M, ⊆)`. -/
def IsSacksDense (M : Set ZFSet.{0}) (κ D : ZFSet.{0}) : Prop :=
  (∀ d ∈ D, d ∈ sacksPoset M κ) ∧
  ∀ p ∈ sacksPoset M κ, ∃ q ∈ D, q ⊆ p

/-- `s ⊆ S_κ^M` is an `S_κ^M`-generic filter over `M`. -/
def IsSacksGeneric (M : Set ZFSet.{0}) (κ s : ZFSet.{0}) : Prop :=
  (∀ p ∈ s, p ∈ sacksPoset M κ) ∧
  (∃ p, p ∈ s) ∧
  (∀ p ∈ s, ∀ q ∈ sacksPoset M κ, p ⊆ q → q ∈ s) ∧
  (∀ p ∈ s, ∀ q ∈ s, ∃ r ∈ s, r ⊆ p ∧ r ⊆ q) ∧
  ∀ D ∈ M, IsSacksDense M κ D → ∃ p ∈ s, p ∈ D

/-- `A` is a set of von Neumann ordinals. -/
def IsSetOfOrdinals (A : ZFSet.{0}) : Prop :=
  ∀ α ∈ A, α.IsOrdinal

/-- `N = M[x]` is the smallest transitive model of `ZF` containing `M ∪ {x}`, with the same
ordinals as `M`. -/
def IsAdjoinedZFModel (M : Set ZFSet.{0}) (x : ZFSet.{0}) (N : Set ZFSet.{0}) : Prop :=
  IsTransitiveZFModel N ∧
  M ⊆ N ∧
  x ∈ N ∧
  (∀ α : ZFSet.{0}, α.IsOrdinal → (α ∈ M ↔ α ∈ N)) ∧
  ∀ W : Set ZFSet.{0}, IsTransitiveZFModel W → M ⊆ W → x ∈ W → N ⊆ W

/-- There exist a transitive model `M` of `ZF + ¬AC`, an ordinal `κ ∈ M` that is `ω` or
inaccessible in `M`, an `S_κ^M`-generic filter `s ⊆ S_κ^M` over `M`, and a set of ordinals
`A ∈ M[s]` such that `M ⊂ M[A] ⊂ M[s]`. -/
theorem main :
    ∃ (M Ms MA : Set ZFSet.{0}) (κ s A : ZFSet.{0}),
      IsTransitiveZFModel M ∧
      ¬ Models M acAxiom ∧
      κ ∈ M ∧ (κ = ZFSet.omega ∨ IsInaccessibleIn M κ) ∧
      IsSacksGeneric M κ s ∧
      IsAdjoinedZFModel M s Ms ∧
      A ∈ Ms ∧ IsSetOfOrdinals A ∧
      IsAdjoinedZFModel M A MA ∧
      M ⊂ MA ∧ MA ⊂ Ms := by
  sorry

end OMA.S_mo_222689
