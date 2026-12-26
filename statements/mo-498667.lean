import Mathlib

/-!
# Saturation and structural theory of `NS_{ω₂} ↾ cof(ω₁)`

Source: https://mathoverflow.net/questions/498667/lower-bound-for-the-consistency-strength-of-rm-ns-omega-2-restriction-rm

The question concerns the saturation of the nonstationary ideal `NS_{ω₂}` restricted to the
cofinality-`ω₁` stationary set `cof(ω₁) = {α < ω₂ | cf(α) = ω₁}` (in contrast to `NS_{ω₁}` and
unrestricted `NS_{ω₂}`).

We formalize the core ZFC structural and saturation-barrier theorems for `NS_κ` and
`NS_κ ↾ cof(λ)` on regular uncountable cardinals `κ`, specialized in particular to
`NS_{ω₂} ↾ cof(ω₁)`:

1. **Club filter, `NS_κ`, and Fodor's Pressing-Down Lemma**: For every regular uncountable
   cardinal `κ`, `NS_κ` is a proper `κ`-complete normal ideal on `κ.ord` (closed under `< κ`
   unions and diagonal unions), and every regressive function on a stationary set `S ⊆ κ.ord`
   is constant on a stationary subset of `S`.
2. **Stationarity of cofinality strata**: For every regular uncountable cardinal `κ` and every
   regular cardinal `λ < κ`, `E^κ_λ = {α < κ.ord | cf(α) = λ}` is stationary in `κ.ord`.
   In particular, `E^{ω₂}_{ω₀}` and `E^{ω₂}_{ω₁}` are disjoint stationary subsets of `ω₂`, so
   `NS_{ω₂} ↾ E^{ω₂}_{ω₁}` is a proper `ω₂`-complete normal ideal strictly extending `NS_{ω₂}`.
3. **Ulam Matrix Splitting & Saturation Barrier on successor cardinals `κ = μ⁺`**: For every
   infinite cardinal `μ` (`κ = Order.succ μ`), every `κ`-complete proper ideal `I` on `κ.ord`
   containing all singletons, and every `I`-positive set `S`, `S` splits into `κ` pairwise
   disjoint `I`-positive subsets. In particular, `I` is NOT `κ`-saturated.
4. **Consequences for `NS_{ω₂} ↾ cof(ω₁)`**:
   - `E^{ω₂}_{ω₁}` splits into `ω₂` pairwise disjoint stationary subsets of `ω₂`.
   - Neither `NS_{ω₂}` nor `NS_{ω₂} ↾ E^{ω₂}_{ω₁}` is `ω₂`-saturated (so `ω₃`-saturation is
     the sharpest possible saturation threshold on `ω₂`).
   - Saturation is monotone under restriction: if `I` is `θ`-saturated and `S ∉ I`, then
     `I ↾ S` is `θ`-saturated.
-/

namespace OMA.S_mo_498667

open Cardinal Ordinal

/-- A subset `C ⊆ {α | α < δ}` is club (closed and unbounded) in an ordinal `δ`. -/
def IsClub (δ : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Set.Iio δ ∧
  (∀ β < δ, ∃ γ ∈ C, β < γ) ∧
  (∀ γ < δ, Order.IsSuccLimit γ → (∀ β < γ, ∃ α ∈ C, β < α ∧ α < γ) → γ ∈ C)

/-- A subset `S ⊆ {α | α < δ}` is stationary in `δ` if it meets every club in `δ`. -/
def IsStationary (δ : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  S ⊆ Set.Iio δ ∧ ∀ C, IsClub δ C → (S ∩ C).Nonempty

/-- The nonstationary ideal `NS_δ`: subsets of `Set.Iio δ` disjoint from some club in `δ`. -/
def NonStationaryIdeal (δ : Ordinal.{0}) : Set (Set Ordinal.{0}) :=
  {A | A ⊆ Set.Iio δ ∧ ∃ C, IsClub δ C ∧ Disjoint A C}

/-- Restriction `I ↾ S` of an ideal `I` on `Set.Iio δ` to a set `S ⊆ Set.Iio δ`:
`A ∈ I ↾ S ↔ A ∩ S ∈ I`. -/
def restrictIdeal (δ : Ordinal.{0}) (I : Set (Set Ordinal.{0})) (S : Set Ordinal.{0}) :
    Set (Set Ordinal.{0}) :=
  {A | A ⊆ Set.Iio δ ∧ A ∩ S ∈ I}

/-- The cofinality stratum `E^κ_ρ = {α < κ.ord | α.cof = ρ}`. -/
def cofStratum (κ ρ : Cardinal.{0}) : Set Ordinal.{0} :=
  {α | α < κ.ord ∧ α.cof = ρ}

/-- A `κ`-complete proper ideal on `Set.Iio κ.ord` containing all singletons. -/
def IsKappaCompleteIdeal (κ : Cardinal.{0}) (I : Set (Set Ordinal.{0})) : Prop :=
  (∀ A ∈ I, A ⊆ Set.Iio κ.ord) ∧
  Set.Iio κ.ord ∉ I ∧
  (∀ α < κ.ord, ({α} : Set Ordinal.{0}) ∈ I) ∧
  (∀ A B, A ⊆ B → B ∈ I → A ∈ I) ∧
  (∀ {ι : Type} (F : ι → Set Ordinal.{0}),
    #ι < κ → (∀ i, F i ∈ I) → (⋃ i, F i) ∈ I)

/-- Normality of an ideal `I` on `Set.Iio κ.ord` (closure under diagonal unions,
equivalently Fodor's pressing-down property for `I`-positive sets). -/
def IsNormalIdeal (κ : Cardinal.{0}) (I : Set (Set Ordinal.{0})) : Prop :=
  ∀ (F : Ordinal.{0} → Set Ordinal.{0}),
    (∀ α < κ.ord, F α ∈ I) →
    {γ : Ordinal.{0} | γ < κ.ord ∧ ∃ α < γ, γ ∈ F α} ∈ I

/-- An ideal `I` on `Set.Iio κ.ord` is `θ`-saturated if there is no family of `θ` many
`I`-positive subsets of `Set.Iio κ.ord` whose pairwise intersections all belong to `I`. -/
def IsSaturatedIdeal (κ θ : Cardinal.{0}) (I : Set (Set Ordinal.{0})) : Prop :=
  ¬ ∃ (ι : Type) (A : ι → Set Ordinal.{0}),
    #ι = θ ∧
    (∀ i, A i ⊆ Set.Iio κ.ord ∧ A i ∉ I) ∧
    (∀ i j, i ≠ j → A i ∩ A j ∈ I)

theorem main :
    -- 1. For every regular uncountable cardinal `κ`, `NS_κ` is a `κ`-complete normal proper ideal
    --    and satisfies Fodor's Pressing-Down Lemma.
    (∀ κ : Cardinal.{0}, κ.IsRegular → ℵ₀ < κ →
      IsKappaCompleteIdeal κ (NonStationaryIdeal κ.ord) ∧
      IsNormalIdeal κ (NonStationaryIdeal κ.ord) ∧
      ∀ (S : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}),
        IsStationary κ.ord S →
        (∀ γ ∈ S, f γ < γ) →
        ∃ α < κ.ord, IsStationary κ.ord {γ ∈ S | f γ = α}) ∧
    -- 2. Every regular cofinality stratum `E^κ_ρ` (`ρ < κ` regular) is stationary in `κ.ord`.
    (∀ κ ρ : Cardinal.{0}, κ.IsRegular → ℵ₀ < κ → ρ.IsRegular → ρ < κ →
      IsStationary κ.ord (cofStratum κ ρ)) ∧
    -- 3. Ulam's Matrix Splitting & Saturation Barrier on every successor cardinal `κ = μ⁺`:
    --    every `I`-positive set splits into `κ` pairwise disjoint `I`-positive subsets, so
    --    no `κ`-complete proper ideal containing singletons is `κ`-saturated.
    (∀ (μ : Cardinal.{0}), ℵ₀ ≤ μ →
      let κ := Order.succ μ
      ∀ (I : Set (Set Ordinal.{0})), IsKappaCompleteIdeal κ I →
        (∀ S, S ⊆ Set.Iio κ.ord → S ∉ I →
          ∃ (ι : Type) (A : ι → Set Ordinal.{0}),
            #ι = κ ∧
            (∀ i, A i ⊆ S ∧ A i ∉ I) ∧
            (∀ i j, i ≠ j → Disjoint (A i) (A j))) ∧
        ¬ IsSaturatedIdeal κ κ I) ∧
    -- 4. Direct consequences for `NS_{ω₂} ↾ cof(ω₁)`:
    (let c₁ := Cardinal.aleph 1
     let c₂ := Cardinal.aleph 2
     let S₂₁ := cofStratum c₂ c₁
     let I₂ := NonStationaryIdeal c₂.ord
     let I₂₁ := restrictIdeal c₂.ord I₂ S₂₁
     -- (a) `NS_{ω₂} ↾ cof(ω₁)` is a proper `ω₂`-complete normal ideal strictly extending `NS_{ω₂}`
     IsKappaCompleteIdeal c₂ I₂₁ ∧
     IsNormalIdeal c₂ I₂₁ ∧
     (I₂ ⊂ I₂₁) ∧
     -- (b) `E^{ω₂}_{ω₁}` splits into `ω₂` pairwise disjoint stationary subsets of `ω₂`
     (∃ (ι : Type) (A : ι → Set Ordinal.{0}),
       #ι = c₂ ∧
       (∀ i, A i ⊆ S₂₁ ∧ IsStationary c₂.ord (A i)) ∧
       (∀ i j, i ≠ j → Disjoint (A i) (A j))) ∧
     -- (c) Neither `NS_{ω₂}` nor `NS_{ω₂} ↾ cof(ω₁)` is `ω₂`-saturated
     ¬ IsSaturatedIdeal c₂ c₂ I₂ ∧
     ¬ IsSaturatedIdeal c₂ c₂ I₂₁ ∧
     -- (d) Saturation monotonicity under restriction
     (∀ (κ θ : Cardinal.{0}) (I : Set (Set Ordinal.{0})) (S : Set Ordinal.{0}),
       IsKappaCompleteIdeal κ I → S ⊆ Set.Iio κ.ord → S ∉ I →
       IsSaturatedIdeal κ θ I → IsSaturatedIdeal κ θ (restrictIdeal κ.ord I S))) := by
  sorry

end OMA.S_mo_498667
