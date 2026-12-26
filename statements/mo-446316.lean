import Mathlib

/-!
# Simple open games of length omega_1: clocks, unbounded wins and arbitrary payoffs

Source: https://mathoverflow.net/questions/446316
Credit: @Kay0k1

The players choose `r a` in `K` for `a < ω_1`; player 1 moves at the stages `ω β + 2 n`, in
particular at limits.  For a set `X` of positions of countable length player 1 wins if some
initial segment `r | a`, `a < ω_1`, is not in `X`: this is the game `[X]` of the post.  The post asks
if determinacy of all these games with `X` in `L(ℝ)` is consistent relative to large cardinals, and
mentions the comparison with clopen games.  The theorem describes, in ZFC, what happens without
the restriction to `L(ℝ)`.

* `Win1 X`, `Win2 X`: player 1, player 2 has a winning strategy in `[X]`.
* `Clock C lt`: `lt` is a transitive relation with no strictly increasing sequence of length `ω_1`.
* `ClockWin X C lt`: player 1 wins the harder game in which at each stage he also plays an element
  of `C`; he must leave `X` while his elements of `C` are still strictly increasing.  This game is
  clopen: each run is decided at a countable stage.

The theorem.
1. Player 1 wins `[X]` iff he wins the clopen game for `X` and some clock.
2. Clocks given by a bound on the length are not enough: for one simple `X` player 1 wins every
   run of `[X]`, but for each `α < ω_1` player 2 can stay in `X` up to stage `α`.
3. There is `X`, for `K = {0, 1}`, for which `[X]` is not determined, although `X` is closed under
   limits and each run is decided at stage `ω + 1`.
-/

namespace OMA.S_mo_446316

open Ordinal

/-- The stages at which player 1 moves. -/
def Turn1 (a : Ordinal.{0}) : Prop := ∃ (β : Ordinal.{0}) (n : ℕ), a = ω * β + (2 * n : ℕ)

/-- The initial segment of length `a`. -/
def seg {K : Type*} (r : Ordinal.{0} → K) (a : Ordinal.{0}) : Set.Iio a → K := fun b => r b

/-- A set of positions. -/
abbrev Pos (K : Type) : Type 1 := (a : Ordinal.{0}) → (Set.Iio a → K) → Prop

abbrev Strategy (K : Type) : Type 1 := (a : Ordinal.{0}) → (Set.Iio a → K) → K

/-- The run `r` is won by player 1. -/
def Out {K : Type} (X : Pos K) (r : Ordinal.{0} → K) : Prop := ∃ a < ω_ 1, ¬ X a (seg r a)

def Win1 {K : Type} (X : Pos K) : Prop :=
  ∃ s : Strategy K, ∀ r, (∀ a < ω_ 1, Turn1 a → r a = s a (seg r a)) → Out X r

def Win2 {K : Type} (X : Pos K) : Prop :=
  ∃ s : Strategy K, ∀ r, (∀ a < ω_ 1, ¬ Turn1 a → r a = s a (seg r a)) → ¬ Out X r

def Clock (C : Type 1) (lt : C → C → Prop) : Prop :=
  (∀ x y z, lt x y → lt y z → lt x z) ∧
  ¬ ∃ g : Ordinal.{0} → C, ∀ a b, a < b → b < ω_ 1 → lt (g a) (g b)

/-- The clock values played before stage `a` are strictly increasing. -/
def Inc {C : Type 1} (lt : C → C → Prop) (c : Ordinal.{0} → C) (a : Ordinal.{0}) : Prop :=
  ∀ b b', b < b' → b' < a → lt (c b) (c b')

def ClockWin {K : Type} (X : Pos K) (C : Type 1) (lt : C → C → Prop) : Prop :=
  ∃ (s : (a : Ordinal.{0}) → (Set.Iio a → K) → (Set.Iio a → C) → K)
    (t : (a : Ordinal.{0}) → (Set.Iio a → K) → (Set.Iio a → C) → C),
    ∀ (r : Ordinal.{0} → K) (c : Ordinal.{0} → C),
      (∀ a < ω_ 1, c a = t a (seg r a) (seg c a)) →
      (∀ a < ω_ 1, Turn1 a → r a = s a (seg r a) (seg c a)) →
      ∃ a < ω_ 1, ¬ X a (seg r a) ∧ Inc lt c a

theorem main :
    (∀ (K : Type) [Nonempty K] (X : Pos K),
      (Win1 X ↔ ∃ (C : Type 1) (lt : C → C → Prop), Clock C lt ∧ ClockWin X C lt) ∧
      ∀ (C : Type 1) (lt : C → C → Prop), Clock C lt → ∀ (r : Ordinal.{0} → K) (c : Ordinal.{0} → C),
        ∃ a < ω_ 1, (¬ X a (seg r a) ∧ Inc lt c a) ∨ ¬ Inc lt c a) ∧
    (∃ X : Pos ℕ, (∀ r, Out X r) ∧ ∀ α < ω_ 1, ∀ s : Strategy ℕ, ∃ r : Ordinal.{0} → ℕ,
      (∀ a, Turn1 a → r a = s a (seg r a)) ∧ ∀ a ≤ α, X a (seg r a)) ∧
    ∃ X : Pos Bool, (∀ a, Order.IsSuccLimit a → ∀ r, (∀ b < a, X b (seg r b)) → X a (seg r a)) ∧
      (∀ r, Out X r ↔ ¬ X (ω + 1) (seg r (ω + 1))) ∧ ¬ Win1 X ∧ ¬ Win2 X := by
  sorry

end OMA.S_mo_446316
