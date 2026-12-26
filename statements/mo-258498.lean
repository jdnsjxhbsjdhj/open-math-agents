import Mathlib

/-!
# Kurepa families from (ℵ₂, ℵ₀)-models with a morass

Source: https://mathoverflow.net/questions/258498
Credit: @Kay0k1

Let `T` be the theory which says that `A` is an infinite cardinal, `B = A⁺` is the largest cardinal, and
there is a `(B, 1)`-morass. The post asks whether an `(ℵ₂, ℵ₀)`-model of `T`, which need not be
well-founded, gives a real `(ω₁, 1)`-morass.

The theorem proves that such a model gives a Kurepa family on `ω₁`: a family of `ℵ₂` subsets of
`ω₁` with only countably many traces on each countable ordinal. This is a well known consequence
of the existence of an `(ω₁, 1)`-morass. So `T` has no `(ℵ₂, ℵ₀)`-model if there is no Kurepa tree.

Morasses are given in the simplified form of Velleman. The model enters through the linear order `O`
of its ordinals, with those properties of its morass that are used.
-/

namespace OMA.S_mo_258498

open Cardinal Set Ordinal

/-- The ordinals of a model of `T` with a simplified `(B, 1)`-morass of the model. -/
structure MorassModel (O : Type) [LinearOrder O] where
  /-- the infinite cardinal `A` of the model -/
  A : O
  /-- the successor cardinal `B` of `A` in the model -/
  B : O
  /-- in the model, each ordinal below `B` has cardinality at most `A` -/
  below : ∀ b < B, ∃ g : O → O, MapsTo g (Iio b) (Iio A) ∧ InjOn g (Iio b)
  /-- in the model, each ordinal has cardinality at most `B` -/
  largest : ∀ c, ∃ g : O → O, MapsTo g (Iio c) (Iio B) ∧ InjOn g (Iio c)
  /-- the level `ζ < B` of the morass is the ordinal `φ ζ < B`; the top level is `O` -/
  φ : O → O
  φ_lt : ∀ ζ < B, φ ζ < B
  /-- the maps from level `ζ` to level `ξ` -/
  G : O → O → Set (O → O)
  /-- the maps from level `ζ` to the top level -/
  T : O → Set (O → O)
  G_mapsTo : ∀ ζ ξ, ζ < ξ → ξ < B → ∀ k ∈ G ζ ξ, MapsTo k (Iio (φ ζ)) (Iio (φ ξ))
  T_strictMono : ∀ ζ < B, ∀ f ∈ T ζ, StrictMonoOn f (Iio (φ ζ))
  /-- each map to the top level factors through each intermediate level -/
  factor : ∀ ζ ξ, ζ < ξ → ξ < B → ∀ h ∈ T ζ, ∃ g ∈ T ξ, ∃ k ∈ G ζ ξ, EqOn h (g ∘ k) (Iio (φ ζ))
  /-- compositions are maps of the morass -/
  comp : ∀ ζ ξ, ζ < ξ → ξ < B → ∀ g ∈ T ξ, ∀ k ∈ G ζ ξ, ∃ h ∈ T ζ, EqOn h (g ∘ k) (Iio (φ ζ))
  /-- two maps to the top level factor through a common map -/
  amalgam : ∀ ζ₁ < B, ∀ ζ₂ < B, ∀ f₁ ∈ T ζ₁, ∀ f₂ ∈ T ζ₂, ∃ ξ < B, ζ₁ < ξ ∧ ζ₂ < ξ ∧ ∃ g ∈ T ξ,
    (∃ k ∈ G ζ₁ ξ, EqOn f₁ (g ∘ k) (Iio (φ ζ₁))) ∧ ∃ k ∈ G ζ₂ ξ, EqOn f₂ (g ∘ k) (Iio (φ ζ₂))
  /-- the maps to the top level cover it -/
  cover : ∀ δ, ∃ ζ < B, ∃ f ∈ T ζ, ∃ τ < φ ζ, f τ = δ
  /-- Velleman's lemma: maps with a common value have it at the same place -/
  coherent : ∀ ζ < B, ∀ f ∈ T ζ, ∀ f' ∈ T ζ, ∀ τ < φ ζ, ∀ τ' < φ ζ, f τ = f' τ' → τ = τ'

/-- `F` is a Kurepa family on `ω₁`. -/
def Kurepa (F : Set (Set (ω₁ : Ordinal.{0}).ToType)) : Prop :=
  #F = ℵ_ 2 ∧ ∀ ξ, {Z | ∃ X ∈ F, Z = X ∩ Iio ξ}.Countable

theorem main : ∀ (O : Type) [LinearOrder O] (M : MorassModel O), #O = ℵ_ 2 → #(Iio M.A) = ℵ₀ →
    #(Iio M.B) = ℵ₁ ∧ ∃ F, Kurepa F := by
  sorry

end OMA.S_mo_258498
