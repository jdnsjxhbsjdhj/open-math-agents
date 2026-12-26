import Mathlib

/-!
# Stationary tower forcing, κ-c.c. posets, saturated ideals, and Lévy collapse

Source: https://mathoverflow.net/questions/196250

MathOverflow 196250 asks whether a large cardinal assumption outright implies the existence of a
cardinal `κ > ℵ_{ω+1}` and a `κ`-c.c. forcing `ℙ` that preserves all `ℵ_n` (`n < ω`) and forces
`κ = ℵ_{ω+1}`, contrasting the stationary tower `ℚ^κ_{<δ}` (which is not `δ`-c.c.), saturated
ideal forcings `𝒫(λ)/I`, and Lévy-collapse iterations `Col(μ, <κ)`.

We formalize forcing posets, the `κ`-chain condition (`κ`-c.c.), saturated ideal quotients
`𝒫(X)/I`, functional forcing relations, and the Lévy collapse poset `Col(μ, <κ)`, and prove five
foundational structural theorems underlying this problem:
1. **Saturated ideal forcing equivalence**: For any proper ideal `I` on `X`, the quotient forcing
   `𝒫(X)/I` (`S ≤ T ↔ S \ T ∈ I` on `I`-positive sets) satisfies `Compatible S T ↔ S ∩ T ∉ I`,
   and is `κ`-c.c. if and only if `I` is `κ`-saturated.
2. **Dense invariance of `κ`-c.c.**: Any dense subposet `D ⊆ P` has the `κ`-c.c. if and only if
   `P` has the `κ`-c.c.
3. **Antichain obstruction to `δ`-c.c.**: Any forcing poset admitting a `δ`-sized family of
   pairwise incompatible conditions (and in particular any ideal forcing admitting `δ`-many
   pairwise disjoint `I`-positive sets) fails the `δ`-c.c.
4. **`κ`-c.c. Possibility Bounding & Regular Cardinal Preservation**: In any `κ`-c.c. forcing `P`,
   every functional forcing relation `R : P → Y → Prop` has strictly fewer than `κ` possible values
   below any condition `p₀`; moreover, for every regular cardinal `λ ≥ κ` and every index type `I`
   of size `< λ`, the union of possible values across `I` still has size `< λ`.
5. **Lévy collapse `Col(μ, <κ)`**: Formalized as `< μ`-support partial functions on `I × M`,
   satisfying surjectivity density (every condition extends to hit any value `y : T i`) and
   `μ`-closure (every decreasing chain of length `< μ` has a lower bound whenever `μ` is regular).
-/

namespace OMA.S_mo_196250

open Cardinal

universe u

/-- Two conditions `p, q` in a forcing preorder `P` are compatible if they have a common extension
`r ≤ p, q`. -/
def Compatible {P : Type u} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- A forcing antichain is a set of pairwise incompatible conditions. -/
def IsForcingAntichain {P : Type u} [Preorder P] (A : Set P) : Prop :=
  A.Pairwise fun p q => ¬ Compatible p q

/-- A forcing preorder `P` satisfies the `κ`-chain condition (`κ`-c.c.) if every forcing antichain
has cardinality strictly less than `κ`. -/
def HasChainCondition (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set P, IsForcingAntichain A → #A < κ

/-- A subset `D ⊆ P` is dense if every condition `p ∈ P` has an extension `q ∈ D` with `q ≤ p`. -/
def IsDense {P : Type u} [Preorder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

/-- A proper ideal `I` on a set `X`. -/
structure ProperIdeal (X : Type u) where
  mem : Set (Set X)
  empty_mem : ∅ ∈ mem
  subset_mem : ∀ {A B : Set X}, A ⊆ B → B ∈ mem → A ∈ mem
  union_mem : ∀ {A B : Set X}, A ∈ mem → B ∈ mem → A ∪ B ∈ mem
  univ_not_mem : Set.univ ∉ mem

/-- The forcing poset `𝒫(X)/I` of `I`-positive subsets of `X`, preordered by `S ≤ T ↔ S \ T ∈ I`. -/
def IdealForcing {X : Type u} (I : ProperIdeal X) : Type u :=
  { S : Set X // S ∉ I.mem }

/-- Preorder on `IdealForcing I`: `S ≤ T` iff `S \ T ∈ I`. -/
def idealForcingPreorder {X : Type u} (I : ProperIdeal X) : Preorder (IdealForcing I) where
  le S T := S.1 \ T.1 ∈ I.mem
  le_refl S := by simpa using I.empty_mem
  le_trans S T U hST hTU := by
    apply I.subset_mem _ (I.union_mem hST hTU)
    intro x hx
    by_cases hxT : x ∈ T.1
    · exact Or.inr ⟨hxT, hx.2⟩
    · exact Or.inl ⟨hx.1, hxT⟩

/-- An ideal `I` is `κ`-saturated if every pairwise `I`-almost-disjoint family of `I`-positive sets
has cardinality strictly less than `κ`. -/
def IsSaturated {X : Type u} (I : ProperIdeal X) (κ : Cardinal.{u}) : Prop :=
  ∀ 𝒜 : Set (Set X),
    (∀ S ∈ 𝒜, S ∉ I.mem) →
    𝒜.Pairwise (fun S T => S ∩ T ∈ I.mem) →
    #𝒜 < κ

/-- A functional forcing relation `R : P → Y → Prop` (modeling `p ⊩ ẏ = y`): persistent under
extensions and assigning at most one value at any condition. -/
def IsFunctionalForcingRel {P Y : Type u} [Preorder P] (R : P → Y → Prop) : Prop :=
  (∀ {p q : P} {y : Y}, q ≤ p → R p y → R q y) ∧
  (∀ {p : P} {y₁ y₂ : Y}, R p y₁ → R p y₂ → y₁ = y₂)

/-- The set of possible values of a functional forcing relation `R` below a condition `p₀`. -/
def PossibleValues {P Y : Type u} [Preorder P] (R : P → Y → Prop) (p₀ : P) : Set Y :=
  { y : Y | ∃ q : P, q ≤ p₀ ∧ R q y }

/-- The Lévy collapse forcing poset `Col(μ, T)` of partial functions on `I × M` with support of
cardinality `< μ`, ordered by reverse extension. -/
structure LevyCollapse (M I : Type u) (T : I → Type u) (μ : Cardinal.{u}) where
  fn : (i : I) → M → Option (T i)
  small_supp : #{ x : I × M | (fn x.1 x.2).isSome } < μ

/-- Reverse-extension preorder on `LevyCollapse M I T μ`: `p ≤ q` iff `p` extends `q`. -/
def levyCollapsePreorder {M I : Type u} {T : I → Type u} {μ : Cardinal.{u}} :
    Preorder (LevyCollapse M I T μ) where
  le p q := ∀ (i : I) (m : M) (y : T i), q.fn i m = some y → p.fn i m = some y
  le_refl _ _ _ _ h := h
  le_trans _ _ _ hpq hqr i m y h := hpq i m y (hqr i m y h)

/-- Foundational structural theorems on `κ`-c.c. forcing posets, saturated ideal quotients
`𝒫(X)/I`, obstructions to `δ`-c.c., regular cardinal preservation via possibility bounding,
and surjectivity density plus `μ`-closure of the Lévy collapse `Col(μ, <κ)`. -/
theorem main :
    -- 1. Quotient forcing 𝒫(X)/I: compatibility iff S ∩ T ∉ I, and κ-c.c. iff κ-saturated
    (∀ {X : Type u} (I : ProperIdeal X) (κ : Cardinal.{u}),
      letI := idealForcingPreorder I
      (∀ S T : IdealForcing I, Compatible S T ↔ S.1 ∩ T.1 ∉ I.mem) ∧
      (HasChainCondition (IdealForcing I) κ ↔ IsSaturated I κ)) ∧
    -- 2. Dense subposet invariance of κ-c.c.
    (∀ {P : Type u} [Preorder P] (D : Set P) (κ : Cardinal.{u}),
      IsDense D → (HasChainCondition D κ ↔ HasChainCondition P κ)) ∧
    -- 3. Obstruction to δ-c.c. from pairwise incompatible families and disjoint I-positive sets
    (∀ {P α : Type u} [Preorder P] (f : α → P),
      (∀ i j : α, i ≠ j → ¬ Compatible (f i) (f j)) →
      ¬ HasChainCondition P (#α)) ∧
    (∀ {X α : Type u} (I : ProperIdeal X) (S : α → Set X),
      (∀ i : α, S i ∉ I.mem) →
      (∀ i j : α, i ≠ j → Disjoint (S i) (S j)) →
      letI := idealForcingPreorder I
      ¬ HasChainCondition (IdealForcing I) (#α)) ∧
    -- 4. κ-c.c. Possibility Bounding Theorem and Regular Cardinal Preservation
    (∀ {P Y : Type u} [Preorder P] {κ : Cardinal.{u}} (R : P → Y → Prop) (p₀ : P),
      HasChainCondition P κ → IsFunctionalForcingRel R →
      #(PossibleValues R p₀) < κ) ∧
    (∀ {P Y I : Type u} [Preorder P] {κ lam : Cardinal.{u}}
        (R : I → P → Y → Prop) (p₀ : P),
      HasChainCondition P κ →
      κ ≤ lam →
      lam.IsRegular →
      #I < lam →
      (∀ i : I, IsFunctionalForcingRel (R i)) →
      #(⋃ i : I, PossibleValues (R i) p₀) < lam) ∧
    -- 5. Lévy collapse Col(μ, <κ): surjectivity density and μ-closure
    (∀ {M I : Type u} {T : I → Type u} {μ : Cardinal.{u}},
      Cardinal.aleph0 ≤ μ →
      μ ≤ #M →
      letI : Preorder (LevyCollapse M I T μ) := levyCollapsePreorder
      ∀ (i : I) (y : T i) (p : LevyCollapse M I T μ),
        ∃ (q : LevyCollapse M I T μ) (m : M), q ≤ p ∧ q.fn i m = some y) ∧
    (∀ {M I J : Type u} {T : I → Type u} {μ : Cardinal.{u}} [LinearOrder J],
      μ.IsRegular →
      #J < μ →
      letI : Preorder (LevyCollapse M I T μ) := levyCollapsePreorder
      ∀ (c : J → LevyCollapse M I T μ),
        (∀ j₁ j₂ : J, j₁ ≤ j₂ → c j₂ ≤ c j₁) →
        ∃ u : LevyCollapse M I T μ, ∀ j : J, u ≤ c j) := by
  sorry

end OMA.S_mo_196250
