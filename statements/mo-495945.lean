import Mathlib

/-!
# Gale–Stewart Open/Closed Determinacy and Transfinite Ordinal-Ranked Long Game Determinacy (`mo-495945`)

This file formalizes two foundational determinacy theorems directly addressing the
infinite-game and long-game setting of MathOverflow 495945 (Steel's long games /
$\Gamma$-$\mathrm{AD}^{\Sigma_n}$):

1. **Gale–Stewart Open and Closed Determinacy on Arbitrary Move Sets `A`:**
   For infinite length-$\omega$ two-player games on any move type `A` (instantiating
   both `A = ℕ` for classical $\mathrm{AD}$ and `A = ℝ` for $\mathrm{AD}_{\mathbb{R}}$):
   * At most one player has a winning strategy for any payoff `P : (ℕ → A) → Prop`.
   * Every open payoff `P` (in the product/Baire topology on `ℕ → A`) is determined.
   * Every closed payoff `P` (complement of an open payoff) is determined.

2. **Transfinite Ordinal-Ranked Long Game Determinacy:**
   For any two-player game `G` on a position space `Pos` equipped with a strictly
   decreasing ordinal rank `rank : Pos → Ordinal` (modeling clopen / terminating long
   games of arbitrary transfinite ordinal length $\theta$, including $\theta = \omega_1$),
   at every position `p : Pos`, at most one player has a winning strategy, and in fact
   there exist global positional strategies `σ₀, τ₀ : Pos → Pos` witnessing determinacy
   at every position `p : Pos`.

Source: https://mathoverflow.net/questions/495945
-/

universe u

namespace OMA.S_mo_495945

section GaleStewart

variable {A : Type*}

/-- A strategy for an infinite length-`ω` game on move set `A` chooses the next move
as a function of the turn number `n` and the prefix `Fin n → A` of previous moves. -/
abbrev Strategy (A : Type*) := ∀ n : ℕ, (Fin n → A) → A

/-- The prefix of length `n₀ + k` obtained by starting from `p : Fin n₀ → A` and playing
`σ` at even turns and `τ` at odd turns for `k` additional moves. -/
def playFromPrefix (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) :
    ∀ k : ℕ, Fin (n₀ + k) → A
  | 0 => p
  | k + 1 =>
    let prev := playFromPrefix σ τ n₀ p k
    Fin.snoc prev (if (n₀ + k) % 2 = 0 then σ (n₀ + k) prev else τ (n₀ + k) prev)

/-- The infinite play `ℕ → A` generated from initial prefix `p : Fin n₀ → A` by `σ` vs `τ`. -/
def playFrom (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (m : ℕ) : A :=
  playFromPrefix σ τ n₀ p (m + 1) ⟨m, by omega⟩

/-- The infinite play `ℕ → A` starting from the empty history `Fin 0 → A`. -/
def play (σ τ : Strategy A) : ℕ → A :=
  playFrom σ τ 0 Fin.elim0

/-- `σ` is a winning strategy for Player I for payoff `P : (ℕ → A) → Prop`. -/
def IsWinningI (P : (ℕ → A) → Prop) (σ : Strategy A) : Prop :=
  ∀ τ : Strategy A, P (play σ τ)

/-- `τ` is a winning strategy for Player II for payoff `P : (ℕ → A) → Prop`. -/
def IsWinningII (P : (ℕ → A) → Prop) (τ : Strategy A) : Prop :=
  ∀ σ : Strategy A, ¬ P (play σ τ)

/-- A payoff `P : (ℕ → A) → Prop` is determined if Player I or Player II has a winning strategy. -/
def IsDetermined (P : (ℕ → A) → Prop) : Prop :=
  (∃ σ : Strategy A, IsWinningI P σ) ∨ (∃ τ : Strategy A, IsWinningII P τ)

/-- Openness in the Baire/product topology on `ℕ → A`: every winning play is witnessed
by a finite prefix. -/
def IsOpenPayoff (P : (ℕ → A) → Prop) : Prop :=
  ∀ x : ℕ → A, P x → ∃ N : ℕ, ∀ y : ℕ → A, (∀ k < N, y k = x k) → P y

/-- Closedness in the Baire/product topology on `ℕ → A`: the complement is open. -/
def IsClosedPayoff (P : (ℕ → A) → Prop) : Prop :=
  IsOpenPayoff (fun x => ¬ P x)

end GaleStewart

section OrdinalRankedGames

/-- A two-player transfinite game whose moves strictly decrease an ordinal rank
(modeling terminating / clopen long games of arbitrary ordinal length). -/
structure RankedGame (Pos : Type u) where
  turnI : Pos → Prop
  step : Pos → Pos → Prop
  rank : Pos → Ordinal.{u}
  rank_lt : ∀ {p q}, step p q → rank q < rank p
  payoffI : Pos → Prop

noncomputable section

/-- Well-founded recursion defining whether strategy `σ : Pos → Pos` wins for Player I
from position `p : Pos` in an ordinal-ranked game `G`. -/
def WinsFromI {Pos : Type u} (G : RankedGame Pos) (σ : Pos → Pos) : Pos → Prop :=
  WellFounded.fix (InvImage.wf G.rank Ordinal.lt_wf) fun p ih =>
    open Classical in
    if ∃ q, G.step p q then
      if G.turnI p then
        ∃ h : G.step p (σ p), ih (σ p) (G.rank_lt h)
      else
        ∀ q (h : G.step p q), ih q (G.rank_lt h)
    else
      G.payoffI p

/-- Well-founded recursion defining whether strategy `τ : Pos → Pos` wins for Player II
from position `p : Pos` in an ordinal-ranked game `G`. -/
def WinsFromII {Pos : Type u} (G : RankedGame Pos) (τ : Pos → Pos) : Pos → Prop :=
  WellFounded.fix (InvImage.wf G.rank Ordinal.lt_wf) fun p ih =>
    open Classical in
    if ∃ q, G.step p q then
      if G.turnI p then
        ∀ q (h : G.step p q), ih q (G.rank_lt h)
      else
        ∃ h : G.step p (τ p), ih (τ p) (G.rank_lt h)
    else
      ¬ G.payoffI p

end

end OrdinalRankedGames

/-- **Main Theorem (mo-495945):**
1. *(Gale–Stewart Determinacy)* For any move type `A` and payoff `P : (ℕ → A) → Prop`:
   * At most one player has a winning strategy.
   * If `P` is open (`IsOpenPayoff P`), then `P` is determined (`IsDetermined P`).
   * If `P` is closed (`IsClosedPayoff P`), then `P` is determined (`IsDetermined P`).
2. *(Transfinite Ordinal-Ranked Long Game Determinacy)* For any ordinal-ranked game
   `G : RankedGame Pos`:
   * At every position `p`, at most one player has a winning strategy.
   * There exist global positional strategies `σ₀, τ₀ : Pos → Pos` such that for every
     position `p : Pos`, either `WinsFromI G σ₀ p` or `WinsFromII G τ₀ p`. -/
theorem main :
    (∀ (A : Type u) [Nonempty A] (P : (ℕ → A) → Prop),
      ¬ ((∃ σ : Strategy A, IsWinningI P σ) ∧ (∃ τ : Strategy A, IsWinningII P τ)) ∧
      (IsOpenPayoff P → IsDetermined P) ∧
      (IsClosedPayoff P → IsDetermined P)) ∧
    (∀ (Pos : Type u) (G : RankedGame Pos),
      (∀ p σ τ, ¬ (WinsFromI G σ p ∧ WinsFromII G τ p)) ∧
      (∃ σ₀ τ₀ : Pos → Pos, ∀ p : Pos, WinsFromI G σ₀ p ∨ WinsFromII G τ₀ p)) := by
  sorry

end OMA.S_mo_495945
