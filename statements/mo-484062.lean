import Mathlib

/-!
Source: https://mathoverflow.net/questions/484062
Credit: @Kay0k1

Preservation criterion for ordinary diamond under small chain-condition
forcing. A ground diamond guesses codes for membership witnesses indexed
below kappa. Evaluate each guess against the generic filter restricted
to the guessing stage. This yields extension diamond provided extension
clubs contain ground clubs, the pairing map is closed on a ground club,
and each new subset has a ground code with bounded witness indices at
each coordinate. The latter bounds model small deciding antichains.
The club and name facts are hypotheses, not a forcing construction.
No Laver diamond preservation is asserted.
-/

namespace OMA.S_mo_484062

variable {K : Type} [LinearOrder K]

def Guesses (subsets clubs : Set (Set K)) (d : K → Set K) : Prop :=
  ∀ X ∈ subsets, ∀ C ∈ clubs, ∃ a ∈ C, ∀ i, i < a → (i ∈ d a ↔ i ∈ X)

def readGuess (pair : K → K → K) (G : Set K) (d : K → Set K) (a : K) : Set K :=
  {i | i < a ∧ ∃ p ∈ G, p < a ∧ pair i p ∈ d a}

theorem main :
    ∀ (K : Type) [LinearOrder K] (old new clubs more : Set (Set K))
      (pair : K → K → K) (G : Set K) (d : K → Set K),
      Guesses old clubs d →
      (∀ C ∈ more, ∃ B ∈ clubs, B ⊆ C) →
      (∀ B ∈ clubs, ∀ D ∈ clubs, B ∩ D ∈ clubs) →
      {a | ∀ i < a, ∀ p < a, pair i p < a} ∈ clubs →
      (∀ X ∈ new, ∃ Y ∈ old, ∃ b : K → K,
        {a | ∀ i < a, b i < a} ∈ clubs ∧
        (∀ i, i ∈ X ↔ ∃ p ∈ G, pair i p ∈ Y) ∧
        (∀ i p, pair i p ∈ Y → p ≤ b i)) →
      Guesses new more (readGuess pair G d) := by
  sorry

end OMA.S_mo_484062
