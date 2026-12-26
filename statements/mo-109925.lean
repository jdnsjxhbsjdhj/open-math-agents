import Mathlib

/-!
# Real games: how much Suslinness turns quasi-strategies into strategies

Source: https://mathoverflow.net/questions/109925
Credit: @Kay0k1

The post asks for a proof that ZF + AD + every set of reals is Suslin implies the axiom of determinacy for real games, and
which sets of reals need to be Suslin to show the determinacy of a particular real game.

The theorem treats the step from quasi-strategies to strategies and answers the second question for it.
1. Finite sequences of reals are coded by reals in an injective way.
2. Let q be a winning quasi-strategy of a player in a real game with any payoff.  If the single relation q (p, y) is
   the projection of a tree T on omega x omega x kappa, then the relation Sel T, defined from T by leftmost branches,
   is single-valued and is a winning strategy of the same player.
3. In a game which is open for one player, one of two explicit relations is a winning quasi-strategy: moving to a
   position of smaller rank for the open player, or avoiding all ranked positions for the other player.  By 2 the
   game is determined as soon as this one relation is Suslin.
4. In the game in which player 1 answers x with y and wins if Q x y, winning strategies are the same as uniformizing
   functions for Q.  So the uniformization of the one relation Q is also necessary.

Conventions.  A real is a function from omega to omega.  Player 0 moves at even positions and player 1 at odd ones.
A tree is a set of finite sequences, and kappa is a well-ordered type.  The strategy Sel T is given by an explicit
formula with parameter T, so that no choice is needed to define it.
Scope: the existence of winning quasi-strategies for all real games from AD is not proved here.
-/

namespace OMA.S_mo_109925

universe u

/-- The reals of descriptive set theory. -/
abbrev Re : Type := ℕ → ℕ

/-- The position after the first `n` moves of the play `a`. -/
def pos (a : ℕ → Re) (n : ℕ) : List Re := (List.range n).map a

/-- The position `p` can be reached when player `e` follows the relation `q`. -/
def Live (e : ℕ) (q : List Re → Re → Prop) (p : List Re) : Prop :=
  ∀ r y, (r ++ [y]) <+: p → r.length % 2 = e → q r y

/-- `q` is a winning quasi-strategy of player `e` in the game with payoff `W` for this player: there is a move
at each position which can be reached, and each play following `q` is in `W`. -/
def QuasiWins (e : ℕ) (q : List Re → Re → Prop) (W : Set (ℕ → Re)) : Prop :=
  (∀ p, Live e q p → p.length % 2 = e → ∃ y, q p y) ∧
    ∀ a : ℕ → Re, (∀ n, n % 2 = e → q (pos a n) (a n)) → a ∈ W

/-- `s` is a winning strategy: a winning quasi-strategy with exactly one move at each position which can be
reached. -/
def Wins (e : ℕ) (s : List Re → Re → Prop) (W : Set (ℕ → Re)) : Prop :=
  QuasiWins e s W ∧ ∀ p, Live e s p → p.length % 2 = e → ∃! y, s p y

/-- The code of a finite sequence of reals. -/
def code (p : List Re) : Re := fun n =>
  if h : n.unpair.1 < p.length then p[n.unpair.1] n.unpair.2 + 1 else 0

section
variable {κ : Type u} [LinearOrder κ]

/-- The branches of the section of the tree `T` at the real `x`. -/
def Br (T : Set (List (ℕ × ℕ × κ))) (x : Re) : Set (ℕ → ℕ × κ) :=
  {z | ∀ n, ((List.range n).map fun i => (x i, z i)) ∈ T}

/-- The projection of `T`, a binary relation on the reals. -/
def Proj (T : Set (List (ℕ × ℕ × κ))) (x y : Re) : Prop := ∃ f : ℕ → κ, (fun i => (y i, f i)) ∈ Br T x

/-- `z` is the leftmost branch of the section of `T` at `x`, for the lexicographic order of `ℕ × κ`. -/
def Leftmost (T : Set (List (ℕ × ℕ × κ))) (x : Re) (z : ℕ → ℕ × κ) : Prop :=
  z ∈ Br T x ∧ ∀ w ∈ Br T x, ∀ n, (∀ i < n, w i = z i) →
    (z n).1 < (w n).1 ∨ ((z n).1 = (w n).1 ∧ (z n).2 ≤ (w n).2)

/-- The strategy given by the leftmost branches of `T`. -/
def Sel (T : Set (List (ℕ × ℕ × κ))) (p : List Re) (y : Re) : Prop :=
  ∃ f : ℕ → κ, Leftmost T (code p) fun i => (y i, f i)

end

/-- The payoff of the open player: the set of plays which reach a position in `G`. -/
def Reach (G : Set (List Re)) : Set (ℕ → Re) := {a | ∃ n, pos a n ∈ G}

/-- The position `p` has rank at most `α` in the game in which player `e` wants to reach `G`. -/
def Ranked (G : Set (List Re)) (e : ℕ) (α : Ordinal.{0}) (p : List Re) : Prop :=
  (∃ r ∈ G, r <+: p) ∨
  (p.length % 2 = e ∧ ∃ y, ∃ β, ∃ _ : β < α, Ranked G e β (p ++ [y])) ∨
  (p.length % 2 ≠ e ∧ ∀ y, ∃ β, ∃ _ : β < α, Ranked G e β (p ++ [y]))
termination_by α

/-- The open player moves to a position of smaller rank, as long as `G` was not reached. -/
def Descend (G : Set (List Re)) (e : ℕ) (p : List Re) (y : Re) : Prop :=
  (∃ r ∈ G, r <+: p) ∨ ∃ β, Ranked G e β (p ++ [y]) ∧ ¬ Ranked G e β p

/-- The closed player avoids the positions which have a rank. -/
def Avoid (G : Set (List Re)) (e : ℕ) (p : List Re) (y : Re) : Prop := ∀ β, ¬ Ranked G e β (p ++ [y])

theorem main :
    -- 1. the coding
    Function.Injective code ∧
    -- 2. a Suslin winning quasi-strategy gives a winning strategy
    (∀ (κ : Type u) [LinearOrder κ] [WellFoundedLT κ] (T : Set (List (ℕ × ℕ × κ))) (e : ℕ)
      (q : List Re → Re → Prop) (W : Set (ℕ → Re)),
      (∀ p y, p.length % 2 = e → (q p y ↔ Proj T (code p) y)) → QuasiWins e q W → Wins e (Sel T) W) ∧
    -- 3. open games
    (∀ (G : Set (List Re)) (e : ℕ), e < 2 →
      QuasiWins e (Descend G e) (Reach G) ∨ QuasiWins (1 - e) (Avoid G e) (Reach G)ᶜ) ∧
    -- 4. strategies in games with two relevant moves are uniformizations
    (∀ Q : Re → Re → Prop,
      (∀ f : Re → Re, Wins 1 (fun p y => y = f (p.headD 0)) {a | Q (a 0) (a 1)} ↔ ∀ x, Q x (f x)) ∧
      ∀ s : List Re → Re → Prop, Wins 1 s {a | Q (a 0) (a 1)} → ∀ x, ∃! y, s [x] y ∧ Q x y) := by
  sorry

end OMA.S_mo_109925
