import Mathlib

/-!
Source: https://mathoverflow.net/questions/385592
Credit: @Kay0k1

Games of length omega whose payoff depends only on the set of all moves played:
a player has a winning strategy exactly when the payoff side contains every nonempty countable set
closed under some finitary function. Determinacy is therefore equivalent to a club dichotomy.
-/

namespace OMA.S_mo_385592

def history {X : Type} (f : ℕ → X) (n : ℕ) : List X := (List.range n).map f

def IWins {X : Type} (A : Set (Set X)) : Prop :=
  ∃ σ : List X → X, ∀ f : ℕ → X,
    (∀ n, f (2 * n) = σ (history f (2 * n))) → Set.range f ∈ A

def IIWins {X : Type} (A : Set (Set X)) : Prop :=
  ∃ τ : List X → X, ∀ f : ℕ → X,
    (∀ n, f (2 * n + 1) = τ (history f (2 * n + 1))) → Set.range f ∉ A

def ContainsClub {X : Type} (A : Set (Set X)) : Prop :=
  ∃ F : List X → X, ∀ M : Set X, M.Countable → M.Nonempty →
    (∀ l : List X, (∀ x ∈ l, x ∈ M) → F l ∈ M) → M ∈ A

theorem main :
    ∀ (X : Type) [Nonempty X] (A : Set (Set X)),
      (IWins A ↔ ContainsClub A) ∧
      (IIWins A ↔ ContainsClub Aᶜ) ∧
      ((IWins A ∨ IIWins A) ↔ (ContainsClub A ∨ ContainsClub Aᶜ)) := by
  sorry

end OMA.S_mo_385592
