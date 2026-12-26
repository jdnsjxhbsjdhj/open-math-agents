import Mathlib

/-!
# Foundations of Shelah's PCF Theory (`mo-178833`)

This file formalizes the core structural theorems of Shelah's Possible Cofinalities
(`PCF`) theory, the mathematical framework of MathOverflow 178833 ("Ideas behind Gitik's
solution of PCF conjecture"):

Given a family of linearly ordered spaces `(X : I → Type u)` (modeling a set `A` of
regular cardinals) and an ultrafilter `D : Ultrafilter I`, consider the ultraproduct
order on `∀ i, X i` modulo `D`:
* `f ≤_D g` iff `{i | f i ≤ g i} ∈ D`,
* `f <_D g` iff `{i | f i < g i} ∈ D`,
* `f =_D g` iff `{i | f i = g i} ∈ D`.

A cardinal `κ` is the true cofinality of `∏ X / D` (`HasTrueCof X D κ`) if `κ` is the
minimum cardinality of a `≤_D`-cofinal subset of `∀ i, X i`, and
`pcf X = {κ | ∃ D : Ultrafilter I, HasTrueCof X D κ}`.

We prove:
1. **Ultraproduct Linear Preorder:** For every ultrafilter `D`, `≤_D` is reflexive,
   transitive, and total; `f <_D g ↔ ¬ (g ≤_D f)`; and `f =_D g ↔ f ≤_D g ∧ g ≤_D f`.
2. **Existence and Uniqueness of True Cofinality:** Every ultrafilter `D` determines a
   unique cardinal `κ = tcf(∏ X / D)`.
3. **Regularity and Infiniteness of PCF Elements:** Whenever each `X i` is nonempty
   without a maximum element (e.g. an infinite cardinal), every `λ ∈ pcf X` is an
   infinite regular cardinal (`ℵ₀ ≤ λ` and `IsSumRegular λ`).
4. **Principal Ultrafilters (`A ⊆ pcf(A)`):** Whenever every `X i` is nonempty, the
   cofinality of each coordinate `X i₀` lies in `pcf X` (via `pure i₀`).
5. **Cardinal Bounds on Elements of `pcf(X)`:** Every `λ ∈ pcf X` satisfies
   `λ ≤ ∏ i, #(X i)`, and if every `X i` has cofinality `≥ μ`, then `μ ≤ λ`.
6. **Global Cardinality Bound:** `#(pcf X) ≤ 2 ^ (2 ^ #I)`.

Source: https://mathoverflow.net/questions/178833
-/

open Cardinal

universe u

namespace OMA.S_mo_178833

section PCFDefs

variable {I : Type u} (X : I → Type u) [∀ i, LinearOrder (X i)]

/-- `f ≤_D g` in the ultraproduct `∏ X / D`. -/
def leMod (D : Ultrafilter I) (f g : ∀ i, X i) : Prop :=
  {i : I | f i ≤ g i} ∈ D

/-- `f <_D g` in the ultraproduct `∏ X / D`. -/
def ltMod (D : Ultrafilter I) (f g : ∀ i, X i) : Prop :=
  {i : I | f i < g i} ∈ D

/-- `f =_D g` in the ultraproduct `∏ X / D`. -/
def eqMod (D : Ultrafilter I) (f g : ∀ i, X i) : Prop :=
  {i : I | f i = g i} ∈ D

/-- A subset `C` of `∀ i, X i` is cofinal modulo `D` if every element is `≤_D`-bounded by `C`. -/
def IsCofinalMod (D : Ultrafilter I) (C : Set (∀ i, X i)) : Prop :=
  ∀ f : ∀ i, X i, ∃ g ∈ C, leMod X D f g

/-- `κ` is the minimum cardinality of a cofinal subset of `∏ X / D`. -/
def HasTrueCof (D : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  (∃ C : Set (∀ i, X i), #C = κ ∧ IsCofinalMod X D C) ∧
  ∀ C : Set (∀ i, X i), IsCofinalMod X D C → κ ≤ #C

/-- The set of possible cofinalities `pcf(X)` over all ultrafilters on `I`. -/
def pcf : Set Cardinal.{u} :=
  {κ | ∃ D : Ultrafilter I, HasTrueCof X D κ}

/-- Coordinate cofinality `HasOrderCof Y κ` for a single linear order `Y`. -/
def HasOrderCof {Y : Type u} [LinearOrder Y] (κ : Cardinal.{u}) : Prop :=
  (∃ C : Set Y, #C = κ ∧ ∀ y : Y, ∃ c ∈ C, y ≤ c) ∧
  ∀ C : Set Y, (∀ y : Y, ∃ c ∈ C, y ≤ c) → κ ≤ #C

/-- Regularity via cardinal sums: a `< κ`-indexed sum of `< κ` cardinals is `< κ`. -/
def IsSumRegular (κ : Cardinal.{u}) : Prop :=
  ∀ {J : Type u} (f : J → Cardinal.{u}), #J < κ → (∀ j, f j < κ) → Cardinal.sum f < κ

end PCFDefs

/-- **Main Theorem (mo-178833, Foundations of Shelah's PCF Theory):**
For any index type `I : Type u` and family of linear orders `(X : I → Type u)`:
1. For every ultrafilter `D : Ultrafilter I`, `≤_D` is reflexive, transitive, and total;
   `ltMod X D f g ↔ ¬ leMod X D g f`; and `eqMod X D f g ↔ leMod X D f g ∧ leMod X D g f`.
2. For every ultrafilter `D : Ultrafilter I`, there exists a unique `κ : Cardinal.{u}`
   such that `HasTrueCof X D κ`.
3. If every `X i` is nonempty without a maximum element (`∀ i, Nonempty (X i)` and
   `∀ i (x : X i), ∃ y : X i, x < y`), then every `λ ∈ pcf X` satisfies `ℵ₀ ≤ λ` and
   `IsSumRegular λ`.
4. If every `X i` is nonempty, then for every `i₀ : I` and `κ : Cardinal.{u}` with
   `HasOrderCof (Y := X i₀) κ`, we have `κ ∈ pcf X`.
5. Every `λ ∈ pcf X` satisfies `λ ≤ Cardinal.prod (fun i => #(X i))`, and if every `X i`
   has cofinality `≥ μ` (`∀ i (S : Set (X i)), #S < μ → ∃ y : X i, ∀ x ∈ S, x < y`),
   then `μ ≤ λ`.
6. The cardinality of `pcf X` is bounded by `#(pcf X) ≤ 2 ^ (2 ^ #I)`. -/
theorem main :
    ∀ (I : Type u) (X : I → Type u) [∀ i, LinearOrder (X i)],
      (∀ D : Ultrafilter I,
        (∀ f, leMod X D f f) ∧
        (∀ f g h, leMod X D f g → leMod X D g h → leMod X D f h) ∧
        (∀ f g, leMod X D f g ∨ leMod X D g f) ∧
        (∀ f g, ltMod X D f g ↔ ¬ leMod X D g f) ∧
        (∀ f g, eqMod X D f g ↔ leMod X D f g ∧ leMod X D g f)) ∧
      (∀ D : Ultrafilter I, ∃! κ : Cardinal.{u}, HasTrueCof X D κ) ∧
      ((∀ i, Nonempty (X i)) → (∀ i (x : X i), ∃ y : X i, x < y) →
        ∀ lam ∈ pcf X, aleph0 ≤ lam ∧ IsSumRegular lam) ∧
      ((∀ i, Nonempty (X i)) →
        ∀ (i₀ : I) (κ : Cardinal.{u}), HasOrderCof (Y := X i₀) κ → κ ∈ pcf X) ∧
      (∀ lam ∈ pcf X, lam ≤ Cardinal.prod (fun i => #(X i))) ∧
      (∀ (μ : Cardinal.{u}),
        (∀ i (S : Set (X i)), #S < μ → ∃ y : X i, ∀ x ∈ S, x < y) →
        ∀ lam ∈ pcf X, μ ≤ lam) ∧
      #(pcf X) ≤ Cardinal.lift.{u + 1, u} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I)) := by
  sorry

end OMA.S_mo_178833
