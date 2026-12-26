import Mathlib

/- Diamond obstruction for monochromatic uniformization. If kappa is regular uncountable and diamond holds at kappa, then every ladder system has a two colouring c such that each d fails to uniformize it on a stationary set, so no club of successes exists. Hence a positive consistency model must violate diamond at kappa (and in particular cannot satisfy V=L). The consistency question itself is not decided. -/
namespace OMA.S_mo_336612

def IsClubIn (κ : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  (∀ β < κ, ∃ γ ∈ C, β < γ ∧ γ < κ) ∧
  (∀ α < κ, Order.IsSuccLimit α → (∀ β < α, ∃ γ ∈ C, β < γ ∧ γ < α) → α ∈ C)

def IsStationaryIn (κ : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ C : Set Ordinal.{0}, IsClubIn κ C → ∃ α ∈ S, α ∈ C

def Diamond (κ : Ordinal.{0}) : Prop :=
  ∃ D : Ordinal.{0} → Set Ordinal.{0}, ∀ X : Set Ordinal.{0},
    IsStationaryIn κ {α | α < κ ∧ X ∩ Set.Iio α = D α}

def LadderSystem (κ : Ordinal.{0}) (A : Ordinal.{0} → Set Ordinal.{0}) : Prop :=
  ∀ α < κ, Order.IsSuccLimit α → A α ⊆ Set.Iio α ∧ ∀ β < α, ∃ γ ∈ A α, β ≤ γ

def EvEq (A : Set Ordinal.{0}) (α : Ordinal.{0}) (d : Ordinal.{0} → Bool) (i : Bool) : Prop :=
  ∃ β < α, ∀ γ ∈ A, β ≤ γ → d γ = i

theorem main : ∀ κ : Cardinal.{0}, κ.IsRegular → Cardinal.aleph0 < κ → Diamond κ.ord →
    ∀ A : Ordinal.{0} → Set Ordinal.{0}, LadderSystem κ.ord A →
    ∃ c : Ordinal.{0} → Bool, ∀ d : Ordinal.{0} → Bool,
      IsStationaryIn κ.ord {α | α < κ.ord ∧ Order.IsSuccLimit α ∧ ¬ EvEq (A α) α d (c α)} ∧
      ¬ ∃ C : Set Ordinal.{0}, IsClubIn κ.ord C ∧
        ∀ α ∈ C, α < κ.ord → Order.IsSuccLimit α → EvEq (A α) α d (c α) := by
  sorry

end OMA.S_mo_336612
