import Mathlib

/-!
# Is Refl(aleph_{omega+1}, aleph_omega) consistent?

Source: https://mathoverflow.net/questions/315216

Refl(kappa, mu) says that every stationary set S of countable subsets of kappa reflects to some
X contained in kappa with mu contained in X and X of size mu. The theorem main states that this
principle is false for kappa = aleph_{omega+1} and mu = aleph_omega, as a theorem of ZFC.
Club means closed under unions of increasing countable chains and cofinal under inclusion.
-/

namespace OMA.S_mo_315216

open Cardinal Ordinal Set

def IsClubIn (A : Set Ordinal.{0}) (C : Set (Set Ordinal.{0})) : Prop :=
  (∀ c ∈ C, c.Countable ∧ c ⊆ A) ∧
  (∀ y : Set Ordinal.{0}, y.Countable → y ⊆ A → ∃ c ∈ C, y ⊆ c) ∧
  (∀ u : ℕ → Set Ordinal.{0}, Monotone u → (∀ n, u n ∈ C) → (⋃ n, u n) ∈ C)

def IsStationaryIn (A : Set Ordinal.{0}) (S : Set (Set Ordinal.{0})) : Prop :=
  ∀ C, IsClubIn A C → ∃ x ∈ S, x ∈ C

def Refl : Prop :=
  ∀ S : Set (Set Ordinal.{0}),
    (∀ x ∈ S, x.Countable ∧ x ⊆ Iio (ℵ_ (ω + 1)).ord) →
    IsStationaryIn (Iio (ℵ_ (ω + 1)).ord) S →
    ∃ X : Set Ordinal.{0}, X ⊆ Iio (ℵ_ (ω + 1)).ord ∧ Iio (ℵ_ ω).ord ⊆ X ∧ #X = ℵ_ ω ∧
      IsStationaryIn X {x | x ∈ S ∧ x ⊆ X}

theorem main : ¬ Refl := by
  sorry

end OMA.S_mo_315216
