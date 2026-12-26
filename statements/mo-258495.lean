import Mathlib

/-!
# Squares fail above a strongly compact cardinal

Source: https://mathoverflow.net/questions/258495

The post asks whether the consistency of a strongly compact cardinal implies the consistency of a
Shelah cardinal. Lower bounds for the consistency strength of a strongly compact cardinal are obtained
from Solovay's theorem that it refutes square principles: canonical inner models satisfy these
principles, so they have to miss much of the universe. `main` is Solovay's theorem, for the
principle square(θ) with θ regular and for Jensen's square principle.
-/

namespace OMA.S_mo_258495

open Cardinal Order

universe u

/-- `κ` is strongly compact: it is regular, uncountable, and every `κ`-complete proper filter extends to
a `κ`-complete ultrafilter. -/
def StronglyCompact (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧ ℵ₀ < κ ∧ ∀ (I : Type u) (F : Filter I), F.NeBot → CardinalInterFilter F κ →
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ CardinalInterFilter (U : Filter I) κ

/-- `β` is a limit point of the set of ordinals `S`. -/
def LimPt (S : Set Ordinal.{u}) (β : Ordinal.{u}) : Prop :=
  β ≠ 0 ∧ ∀ ξ < β, ∃ η ∈ S, ξ < η ∧ η < β

/-- `S` is closed and unbounded in `δ`. -/
def ClubIn (δ : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  (∀ ξ ∈ S, ξ < δ) ∧ (∀ ξ < δ, ∃ η ∈ S, ξ < η) ∧ ∀ β < δ, LimPt S β → β ∈ S

/-- `C` is a coherent sequence of length `δ`: for every limit `α < δ` the set `C α` is closed and
unbounded in `α`, and `C β = C α ∩ β` for every limit point `β < α` of `C α`. -/
def Coherent (δ : Ordinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) : Prop :=
  ∀ α < δ, IsSuccLimit α → ClubIn α (C α) ∧ ∀ β < α, LimPt (C α) β → C β = C α ∩ Set.Iio β

/-- `E` is a thread through `C`: closed and unbounded in `δ`, and `C β = E ∩ β` for every limit point
`β < δ` of `E`. -/
def Thread (δ : Ordinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) (E : Set Ordinal.{u}) : Prop :=
  ClubIn δ E ∧ ∀ β < δ, LimPt E β → C β = E ∩ Set.Iio β

/-- The principle square(θ): there is a coherent sequence of length `θ` without a thread. -/
def SquareOf (θ : Cardinal.{u}) : Prop :=
  ∃ C, Coherent θ.ord C ∧ ¬ ∃ E, Thread θ.ord C E

/-- The set of ordinals `S` has order type at most `δ`. -/
def OrderTypeLE (S : Set Ordinal.{u}) (δ : Ordinal.{u}) : Prop :=
  ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMonoOn f S ∧ ∀ ξ ∈ S, f ξ < δ

/-- Jensen's principle square_λ: there is a coherent sequence of length `λ⁺` all of whose members have
order type at most `λ`. -/
def JensenSquare (μ : Cardinal.{u}) : Prop :=
  ∃ C, Coherent (succ μ).ord C ∧ ∀ α < (succ μ).ord, IsSuccLimit α → OrderTypeLE (C α) μ.ord

theorem main :
    ∀ κ : Cardinal.{u}, StronglyCompact κ →
      (∀ θ : Cardinal.{u}, θ.IsRegular → κ ≤ θ → ¬ SquareOf θ) ∧
      (∀ μ : Cardinal.{u}, κ ≤ μ → ¬ JensenSquare μ) := by
  sorry

end OMA.S_mo_258495
