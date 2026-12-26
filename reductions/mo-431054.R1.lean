import OMAStatements.S_mo_431054
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace OMA.R_mo_431054_R1

open Cardinal OMA.S_mo_431054

/-- Smaller families of strategies are bounded in an enumeration by the initial ordinal
of the continuum. A transfinite construction handles every bounded family. -/
def H1 : Prop := ∀ κ : Cardinal.{0}, κ < (𝔠 : Cardinal.{0}).ord.cof →
  ∃ A : Set (ℕ → ℕ),
    (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
    (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A)

/-- The remaining range is empty when the continuum is a regular cardinal. -/
def H2 : Prop := ∀ κ : Cardinal.{0}, (𝔠 : Cardinal.{0}).ord.cof ≤ κ → κ < 𝔠 →
  ∃ A : Set (ℕ → ℕ),
    (∀ S : Set Strategy, #S ≤ κ → ∃ t : Strategy, ∀ s ∈ S, play s t ∉ A) ∧
    (∀ T : Set Strategy, #T ≤ κ → ∃ s : Strategy, ∀ t ∈ T, play s t ∈ A)

theorem main : H1 → H2 → type_of% @OMA.S_mo_431054.main := by
  intro h₁ h₂ κ hκ
  rcases lt_or_ge κ (𝔠 : Cardinal.{0}).ord.cof with h | h
  · exact h₁ κ h
  · exact h₂ κ h hκ

end OMA.R_mo_431054_R1
