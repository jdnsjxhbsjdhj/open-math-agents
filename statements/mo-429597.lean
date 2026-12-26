import Mathlib

/-!
# An explicit injection of omega_1 into the Borel subgroups of a Cantor group

Source: https://mathoverflow.net/questions/429597
Credit: @Kay0k1

The post asks for an injection from ω₁ to the set of Borel subgroups of a Polish group G, given by a
definable transfinite operation (so that it exists in ZF + AD), and accepts an answer for one
specific uncountable G.

Here G is the compact group of all functions from ℚ to ZMod 2, i.e. the power set of ℚ with
symmetric difference. For an ordinal α, `H α` consists of the x whose support is a well-ordered
subset of ℚ of order type less than ω ^ (ω ^ α): some f from the support to an ordinal
γ < ω ^ (ω ^ α) is strictly increasing. No choice of a code for α enters the definition.

The theorem: each H α is a subgroup, it is Borel for countable α, and α ↦ H α is strictly increasing
on the countable ordinals. The same holds for the images of the H α in every Polish group which
receives a continuous injective homomorphism from this Cantor group.
-/

namespace OMA.S_mo_429597

open Ordinal

/-- The Cantor group. -/
abbrev Cantor : Type := ℚ → ZMod 2

/-- s embeds in the ordinal γ, i.e. s is well-ordered with order type at most γ. -/
def TypeLE (s : Set ℚ) (γ : Ordinal.{0}) : Prop :=
  ∃ f : ℚ → Ordinal.{0}, StrictMonoOn f s ∧ ∀ q ∈ s, f q < γ

/-- The elements of the Cantor group with well-ordered support of type less than ω ^ (ω ^ α). -/
def H (α : Ordinal.{0}) : Set Cantor :=
  {x | ∃ γ < ω ^ (ω ^ α), TypeLE {q | x q ≠ 0} γ}

theorem main :
    ∃ K : Ordinal.{0} → AddSubgroup Cantor, (∀ α, (K α : Set Cantor) = H α) ∧
      (∀ α < ω₁, @MeasurableSet _ (borel Cantor) (H α)) ∧
      StrictMonoOn K (Set.Iio ω₁) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
        (φ : Multiplicative Cantor →* G), Continuous φ → Function.Injective φ →
        (∀ α < ω₁, @MeasurableSet _ (borel G) ((AddSubgroup.toSubgroup (K α)).map φ : Set G)) ∧
        StrictMonoOn (fun α => (AddSubgroup.toSubgroup (K α)).map φ) (Set.Iio ω₁) := by
  sorry

end OMA.S_mo_429597
