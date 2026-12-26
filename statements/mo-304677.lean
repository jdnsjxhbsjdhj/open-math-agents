import Mathlib

/-!
# Strong reflection of stationary subsets of ω₃ and Jensen's square

Source: https://mathoverflow.net/questions/304677
Credit: @Kay0k1

The post asks whether the following is consistent: for every stationary set `S` of ordinals below
`ω₃` of cofinality `ω` there are `α < ω₃` of cofinality `ω₂` and a club `C` in `α` such that `S`
contains all points of `C` of cofinality `ω`.

The theorem gives two consequences of this principle, called strong reflection here.
1. It is equivalent to a statement on colourings: for every stationary `S` as above and every
   colouring of the ordinals with `ω₂` colours, one can choose `α` and `C` such that in addition all
   points of `C` of cofinality `ω` have the same colour.
2. It implies that Jensen's square principle on `ω₂` fails.
-/

namespace OMA.S_mo_304677

open Ordinal Cardinal Set

/-- `C ∩ α` is closed and unbounded in the ordinal `α`. -/
def ClubIn (α : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  IsClub (Subtype.val ⁻¹' C : Set (Iio α))

/-- The points of `S` below `ω₃` of cofinality `ω` form a stationary subset of `ω₃`. -/
def Stat (S : Set Ordinal.{0}) : Prop :=
  IsStationary (Subtype.val ⁻¹' {β | β ∈ S ∧ β.cof = ℵ₀} : Set (Iio (ω_ 3)))

/-- The principle of the post. -/
def StrongReflection : Prop :=
  ∀ S : Set Ordinal.{0}, Stat S → ∃ α < ω_ 3, α.cof = ℵ_ 2 ∧ ∃ C, ClubIn α C ∧
    ∀ β ∈ C, β < α → β.cof = ℵ₀ → β ∈ S

/-- Strong reflection to a set on which a given colouring is constant. -/
def ColouredReflection : Prop :=
  ∀ S : Set Ordinal.{0}, Stat S → ∀ f : Ordinal.{0} → Ordinal.{0}, (∀ β, f β < ω_ 2) →
    ∃ α < ω_ 3, α.cof = ℵ_ 2 ∧ ∃ C ν, ClubIn α C ∧
      ∀ β ∈ C, β < α → β.cof = ℵ₀ → β ∈ S ∧ f β = ν

/-- `β` is a limit of elements of `D`. -/
def LimitOf (D : Set Ordinal.{0}) (β : Ordinal.{0}) : Prop :=
  Order.IsSuccLimit β ∧ ∀ ξ < β, ∃ γ ∈ D, ξ < γ ∧ γ < β

/-- Jensen's principle for `ω₂`: there are clubs `D δ` in the limit ordinals `δ < ω₃`, of order
type at most `ω₂`, such that `D β = D δ ∩ β` for each limit point `β < δ` of `D δ`. -/
def Square : Prop :=
  ∃ D : Ordinal.{0} → Set Ordinal.{0}, ∀ δ < ω_ 3, Order.IsSuccLimit δ →
    D δ ⊆ Iio δ ∧ ClubIn δ (D δ) ∧ typeLT (D δ) ≤ Ordinal.lift.{1,0} (ω_ 2) ∧
      ∀ β < δ, LimitOf (D δ) β → D β = D δ ∩ Iio β

theorem main : (StrongReflection ↔ ColouredReflection) ∧ (StrongReflection → ¬ Square) := by
  sorry

end OMA.S_mo_304677
