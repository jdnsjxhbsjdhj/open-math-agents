import Mathlib

/-!
# Adding partitions of one but not the other kind

Source: https://mathoverflow.net/questions/464376
Author: Noah Schweber

Two indexed partitions `(P_i)_{i ∈ I}` and `(Q_j)_{j ∈ J}` of a set are *isomorphic* if there is a
bijection `f : I → J` such that `|P_i| = |Q_{f(i)}|` for every `i ∈ I`. Working in `ZF`, suppose
`A` is a linearly orderable set and `ℙ` is the forcing poset consisting of disjoint pairs `(B, C)`
of finite subsets of `A`, ordered by `(B, C) ≤ (B', C')` iff `B ⊇ B'` and `C ⊇ C'`. The question
asks whether it is consistent that a `ℙ`-generic extension `V[G]` over a model `V` of `ZF` contains
a partition of `A` into two pieces that `V[G]` thinks is not isomorphic to any partition from `V`,
while every partition of `A` into pairs-or-singletons in `V[G]` is isomorphic in `V[G]` to some
partition from `V`.
-/

namespace OMA.S_mo_464376

/-- First-order formulas in the language of set theory `{∈, =}` with `n` free variables. -/
inductive Formula : ℕ → Type 0
  | mem {n : ℕ} : Fin n → Fin n → Formula n
  | eq {n : ℕ} : Fin n → Fin n → Formula n
  | bot {n : ℕ} : Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

/-- Relativised first-order satisfaction of `{∈, =}`-formulas in a domain `V ⊆ ZFSet.{0}`. -/
def Sat (V : Set ZFSet.{0}) : {n : ℕ} → Formula n → (Fin n → ZFSet.{0}) → Prop
  | _, .mem i j, ρ => ρ i ∈ ρ j
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => Sat V φ ρ → Sat V ψ ρ
  | _, .all φ, ρ => ∀ x ∈ V, Sat V φ (Fin.snoc ρ x)

/-- `V` is a transitive class of sets: `y ∈ V` and `x ∈ y` imply `x ∈ V`. -/
def IsTransitiveModel (V : Set ZFSet.{0}) : Prop :=
  ∀ ⦃x y : ZFSet.{0}⦄, y ∈ V → x ∈ y → x ∈ V

/-- `V` satisfies every axiom and first-order axiom schema of Zermelo-Fraenkel set theory `ZF`:
Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Regularity, Separation, and
Replacement. -/
def ModelsZF (V : Set ZFSet.{0}) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, (∀ z ∈ V, z ∈ x ↔ z ∈ y) → x = y) ∧
  (∃ e ∈ V, ∀ z ∈ V, z ∉ e) ∧
  (∀ x ∈ V, ∀ y ∈ V, ∃ u ∈ V, ∀ z ∈ V, z ∈ u ↔ z = x ∨ z = y) ∧
  (∀ x ∈ V, ∃ u ∈ V, ∀ z ∈ V, z ∈ u ↔ ∃ w ∈ V, w ∈ x ∧ z ∈ w) ∧
  (∀ x ∈ V, ∃ p ∈ V, ∀ z ∈ V, z ∈ p ↔ ∀ w ∈ V, w ∈ z → w ∈ x) ∧
  (∃ w ∈ V,
    (∃ e ∈ V, (∀ z ∈ V, z ∉ e) ∧ e ∈ w) ∧
    (∀ x ∈ V, x ∈ w → ∃ s ∈ V, (∀ z ∈ V, z ∈ s ↔ z ∈ x ∨ z = x) ∧ s ∈ w)) ∧
  (∀ x ∈ V, (∃ y ∈ V, y ∈ x) → ∃ y ∈ V, y ∈ x ∧ ¬ ∃ z ∈ V, z ∈ y ∧ z ∈ x) ∧
  (∀ (n : ℕ) (φ : Formula (n + 1)) (ρ : Fin n → ZFSet.{0}),
    (∀ i : Fin n, ρ i ∈ V) →
    ∀ a ∈ V, ∃ b ∈ V, ∀ x ∈ V, x ∈ b ↔ x ∈ a ∧ Sat V φ (Fin.snoc ρ x)) ∧
  (∀ (n : ℕ) (φ : Formula (n + 2)) (ρ : Fin n → ZFSet.{0}),
    (∀ i : Fin n, ρ i ∈ V) →
    ∀ a ∈ V,
      (∀ x ∈ V, x ∈ a → ∀ y₁ ∈ V, ∀ y₂ ∈ V,
        Sat V φ (Fin.snoc (Fin.snoc ρ x) y₁) →
        Sat V φ (Fin.snoc (Fin.snoc ρ x) y₂) → y₁ = y₂) →
      ∃ b ∈ V, ∀ y ∈ V, y ∈ b ↔ ∃ x ∈ V, x ∈ a ∧ Sat V φ (Fin.snoc (Fin.snoc ρ x) y))

/-- `f ∈ V` is the Kuratowski-pair graph of a total function from `X` to `Y`. -/
def IsFunctionGraph (f X Y : ZFSet.{0}) : Prop :=
  (∀ z ∈ f, ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y) ∧
  (∀ x ∈ X, ∃ y ∈ Y, ZFSet.pair x y ∈ f) ∧
  (∀ x y₁ y₂ : ZFSet.{0}, ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂)

/-- `f ∈ V` is the Kuratowski-pair graph of a bijection from `X` onto `Y`. -/
def IsBijectionGraph (f X Y : ZFSet.{0}) : Prop :=
  IsFunctionGraph f X Y ∧
  (∀ x₁ x₂ y : ZFSet.{0}, ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂) ∧
  (∀ y ∈ Y, ∃ x ∈ X, ZFSet.pair x y ∈ f)

/-- `X` and `Y` have the same cardinality inside `V` (`|X| = |Y|` in `V`). -/
def EquinumerousIn (V : Set ZFSet.{0}) (X Y : ZFSet.{0}) : Prop :=
  ∃ f ∈ V, IsBijectionGraph f X Y

/-- The von Neumann ordinal `1 = {∅}`. -/
def oneOrd : ZFSet.{0} := {(∅ : ZFSet.{0})}

/-- The von Neumann ordinal `2 = {∅, {∅}}`. -/
def twoOrd : ZFSet.{0} := {(∅ : ZFSet.{0}), oneOrd}

/-- `w` is an inductive set (contains `∅` and is closed under `x ↦ x ∪ {x}`). -/
def IsInductiveSet (w : ZFSet.{0}) : Prop :=
  (∅ : ZFSet.{0}) ∈ w ∧ ∀ x ∈ w, insert x x ∈ w

/-- `w` is the finite-ordinal set `ω` inside `V` (the least inductive set in `V`). -/
def IsOmegaIn (V : Set ZFSet.{0}) (w : ZFSet.{0}) : Prop :=
  w ∈ V ∧ IsInductiveSet w ∧ ∀ a ∈ V, IsInductiveSet a → w ⊆ a

/-- `X` is finite inside `V`: in bijection in `V` with a finite von Neumann ordinal `n ∈ ω`. -/
def IsFiniteIn (V : Set ZFSet.{0}) (X : ZFSet.{0}) : Prop :=
  ∃ w : ZFSet.{0}, IsOmegaIn V w ∧ ∃ n ∈ w, EquinumerousIn V n X

/-- `A` is linearly orderable inside `V` (carries a strict linear order `r ∈ V`). -/
def IsLinearlyOrderableIn (V : Set ZFSet.{0}) (A : ZFSet.{0}) : Prop :=
  ∃ r ∈ V,
    (∀ z ∈ r, ∃ x ∈ A, ∃ y ∈ A, z = ZFSet.pair x y) ∧
    (∀ x ∈ A, ZFSet.pair x x ∉ r) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r) ∧
    (∀ x ∈ A, ∀ y ∈ A, x = y ∨ ZFSet.pair x y ∈ r ∨ ZFSet.pair y x ∈ r)

/-- `(I, P)` is an indexed partition `(P_i)_{i ∈ I}` of `A` in `V`: a family of pairwise disjoint
nonempty subsets of `A` indexed by `I` whose union is `A`. -/
def IsPartitionIn (V : Set ZFSet.{0}) (A I P : ZFSet.{0}) : Prop :=
  I ∈ V ∧ P ∈ V ∧
  (∀ z ∈ P, ∃ i ∈ I, ∃ X ∈ V, X ⊆ A ∧ z = ZFSet.pair i X) ∧
  (∀ i ∈ I, ∃ X ∈ V, ZFSet.pair i X ∈ P) ∧
  (∀ i X₁ X₂ : ZFSet.{0}, ZFSet.pair i X₁ ∈ P → ZFSet.pair i X₂ ∈ P → X₁ = X₂) ∧
  (∀ i ∈ I, ∀ X : ZFSet.{0}, ZFSet.pair i X ∈ P → ∃ a : ZFSet.{0}, a ∈ X) ∧
  (∀ i₁ ∈ I, ∀ i₂ ∈ I, ∀ X₁ X₂ a : ZFSet.{0},
    ZFSet.pair i₁ X₁ ∈ P → ZFSet.pair i₂ X₂ ∈ P → a ∈ X₁ → a ∈ X₂ → i₁ = i₂) ∧
  (∀ a ∈ A, ∃ i ∈ I, ∃ X : ZFSet.{0}, ZFSet.pair i X ∈ P ∧ a ∈ X)

/-- `(I, P)` is a partition of `A` into two pieces inside `V`. -/
def IsTwoPiecePartitionIn (V : Set ZFSet.{0}) (A I P : ZFSet.{0}) : Prop :=
  IsPartitionIn V A I P ∧ EquinumerousIn V I twoOrd

/-- `(I, P)` is a partition of `A` into pairs-or-singletons inside `V`: every piece has cardinality
`1` or `2`. -/
def IsPairsOrSingletonsPartitionIn (V : Set ZFSet.{0}) (A I P : ZFSet.{0}) : Prop :=
  IsPartitionIn V A I P ∧
  ∀ i ∈ I, ∀ X : ZFSet.{0}, ZFSet.pair i X ∈ P →
    EquinumerousIn V X oneOrd ∨ EquinumerousIn V X twoOrd

/-- Two indexed partitions `(P_i)_{i ∈ I}` and `(Q_j)_{j ∈ J}` are isomorphic inside `V`: there is
a bijection `f : I → J` in `V` with `|P_i| = |Q_{f(i)}|` in `V` for every `i ∈ I`. -/
def ArePartitionsIsoIn (V : Set ZFSet.{0}) (I P J Q : ZFSet.{0}) : Prop :=
  ∃ f ∈ V, IsBijectionGraph f I J ∧
    ∀ i ∈ I, ∀ j ∈ J, ∀ X Y : ZFSet.{0},
      ZFSet.pair i j ∈ f → ZFSet.pair i X ∈ P → ZFSet.pair j Y ∈ Q →
      EquinumerousIn V X Y

/-- `(P, le)` is the forcing poset `ℙ` in `V` of disjoint pairs `(B, C)` of finite subsets of `A`,
ordered by `(B, C) ≤ (B', C')` iff `B ⊇ B'` and `C ⊇ C'`. -/
def IsDisjointFinPairForcing (V : Set ZFSet.{0}) (A P le : ZFSet.{0}) : Prop :=
  P ∈ V ∧ le ∈ V ∧
  (∀ p : ZFSet.{0}, p ∈ P ↔
    ∃ B ∈ V, ∃ C ∈ V, B ⊆ A ∧ C ⊆ A ∧ IsFiniteIn V B ∧ IsFiniteIn V C ∧
      (∀ x : ZFSet.{0}, ¬ (x ∈ B ∧ x ∈ C)) ∧ p = ZFSet.pair B C) ∧
  (∀ z : ZFSet.{0}, z ∈ le ↔
    ∃ B ∈ V, ∃ C ∈ V, ∃ B' ∈ V, ∃ C' ∈ V,
      ZFSet.pair B C ∈ P ∧ ZFSet.pair B' C' ∈ P ∧ B' ⊆ B ∧ C' ⊆ C ∧
      z = ZFSet.pair (ZFSet.pair B C) (ZFSet.pair B' C'))

/-- `G` is a `P`-generic filter over `V` (meeting every dense subset `D ∈ V` of `(P, le)`). -/
def IsGenericFilter (V : Set ZFSet.{0}) (P le : ZFSet.{0}) (G : Set ZFSet.{0}) : Prop :=
  (∀ p ∈ G, p ∈ P) ∧
  G.Nonempty ∧
  (∀ p ∈ G, ∀ q : ZFSet.{0}, q ∈ P → ZFSet.pair p q ∈ le → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ le ∧ ZFSet.pair r q ∈ le) ∧
  (∀ D ∈ V, D ⊆ P →
    (∀ p : ZFSet.{0}, p ∈ P → ∃ d ∈ D, ZFSet.pair d p ∈ le) →
    ∃ d ∈ D, d ∈ G)

/-- `τ` is a `P`-name: every element of `τ` is an ordered pair `(σ, p)` with `p ∈ P` and `σ` a
`P`-name. -/
inductive IsPName (P : ZFSet.{0}) : ZFSet.{0} → Prop
  | intro (τ : ZFSet.{0})
      (hpair : ∀ z ∈ τ, ∃ σ p : ZFSet.{0}, z = ZFSet.pair σ p ∧ p ∈ P)
      (hrec : ∀ σ p : ZFSet.{0}, ZFSet.pair σ p ∈ τ → IsPName P σ) :
      IsPName P τ

/-- `VG` is the forcing extension `V[G] = {val_G(τ) | τ ∈ V^P}` of `V` by `G`, where `val_G`
satisfies `val_G(τ) = {val_G(σ) | ∃ p ∈ G, (σ, p) ∈ τ}`. -/
def IsForcingExtension (V : Set ZFSet.{0}) (P : ZFSet.{0})
    (G VG : Set ZFSet.{0}) : Prop :=
  ∃ val : ZFSet.{0} → ZFSet.{0},
    (∀ τ y : ZFSet.{0}, y ∈ val τ ↔
      ∃ σ p : ZFSet.{0}, ZFSet.pair σ p ∈ τ ∧ p ∈ G ∧ y = val σ) ∧
    VG = {x : ZFSet.{0} | ∃ τ ∈ V, IsPName P τ ∧ x = val τ}

theorem main :
    ∃ (V VG : Set ZFSet.{0}) (A P le : ZFSet.{0}) (G : Set ZFSet.{0}),
      IsTransitiveModel V ∧
      ModelsZF V ∧
      A ∈ V ∧
      IsLinearlyOrderableIn V A ∧
      IsDisjointFinPairForcing V A P le ∧
      IsGenericFilter V P le G ∧
      IsForcingExtension V P G VG ∧
      V ⊆ VG ∧
      (∃ gset ∈ VG, ∀ p : ZFSet.{0}, p ∈ gset ↔ p ∈ G) ∧
      IsTransitiveModel VG ∧
      ModelsZF VG ∧
      (∃ I Q : ZFSet.{0}, IsTwoPiecePartitionIn VG A I Q ∧
        ∀ J Q₀ : ZFSet.{0}, IsPartitionIn V A J Q₀ → ¬ ArePartitionsIsoIn VG I Q J Q₀) ∧
      (∀ I R : ZFSet.{0}, IsPairsOrSingletonsPartitionIn VG A I R →
        ∃ J R₀ : ZFSet.{0}, IsPairsOrSingletonsPartitionIn V A J R₀ ∧
          ArePartitionsIsoIn VG I R J R₀) := by
  sorry

end OMA.S_mo_464376
