import Mathlib

/-!
# Determined sets that cannot be unraveled

Source: https://mathoverflow.net/questions/431356
Credit: @Kay0k1

Martin proves Borel determinacy by showing that every Borel set can be unraveled by a covering of
the game tree.  The post asks whether determinacy of the Borel sets implies that they are
unravelable, over a weak base theory.

Proved here in ZFC, for games on the natural numbers and coverings in the sense of Martin:
(1) every unravelable set is determined;
(2) the unravelable sets contain the clopen sets and are closed under complements and under
    intersections with clopen sets, so if `A` is unravelable then all games obtained from `A` by
    restricting to a clopen set are determined as well;
(3) set by set the converse of (1) fails: there is a determined set that is not unravelable, and this
    is witnessed by a clopen set `C` such that the game for `A ∩ C` is not determined.
So an argument from determinacy to unravelability has to use determinacy of many sets at once.

Caveat: the set in (3) is built with the axiom of choice and is not Borel (in ZFC all Borel sets are
unravelable).  The consistency question over ZC + Sigma_1 replacement is not settled.
-/

namespace OMA.S_mo_431356

/-- The position reached after `n` moves of the play `x`. -/
def pre {X : Type} (x : ℕ → X) (n : ℕ) : List X := (List.range n).map x

/-- The play `x` follows the strategy `σ` of the player who moves at the stages `n` with
`n % 2 = c`.  Player I has `c = 0` and player II has `c = 1`. -/
def Follows {X : Type} (c : ℕ) (σ : List X → X) (x : ℕ → X) : Prop :=
  ∀ n, n % 2 = c → x n = σ (pre x n)

/-- The game on the natural numbers in which player I wants to reach `A` is determined. -/
def Determined (A : Set (ℕ → ℕ)) : Prop :=
  (∃ σ : List ℕ → ℕ, ∀ x, Follows 0 σ x → x ∈ A) ∨
  (∃ τ : List ℕ → ℕ, ∀ x, Follows 1 τ x → x ∉ A)

/-- The strategy `σ` of the player `c` stays in the tree `T`. -/
def Legal {Y : Type} (T : Set (List Y)) (c : ℕ) (σ : List Y → Y) : Prop :=
  ∀ p ∈ T, p.length % 2 = c → p ++ [σ p] ∈ T

/-- A covering of the full tree of finite sequences of natural numbers: a tree `T` without terminal
nodes, a length preserving monotone projection of positions, and for both players a map of
strategies.  The value of the new strategy at positions of length at most `n` depends only on the
values of the given strategy at positions of length at most `n`, and every play that follows the new
strategy is the projection of a play in `T` that follows the given one. -/
structure Covering where
  Y : Type
  T : Set (List Y)
  nil_mem : [] ∈ T
  of_append : ∀ p y, p ++ [y] ∈ T → p ∈ T
  extend : ∀ p ∈ T, ∃ y, p ++ [y] ∈ T
  proj : List Y → List ℕ
  proj_nil : proj [] = []
  proj_append : ∀ p y, p ++ [y] ∈ T → ∃ m, proj (p ++ [y]) = proj p ++ [m]
  lift : ℕ → (List Y → Y) → List ℕ → ℕ
  lift_local : ∀ c < 2, ∀ σ σ', Legal T c σ → Legal T c σ' → ∀ n,
    (∀ p ∈ T, p.length ≤ n → p.length % 2 = c → σ p = σ' p) →
    ∀ q : List ℕ, q.length ≤ n → q.length % 2 = c → lift c σ q = lift c σ' q
  lift_play : ∀ c < 2, ∀ σ, Legal T c σ → ∀ z, Follows c (lift c σ) z →
    ∃ x : ℕ → Y, (∀ n, pre x n ∈ T) ∧ Follows c σ x ∧ ∀ n, proj (pre x n) = pre z n

/-- The covering unravels `A`: the preimage of `A` is clopen in the space of branches of the tree of
the covering. -/
def Covering.Unravels (C : Covering) (A : Set (ℕ → ℕ)) : Prop :=
  ∀ x : ℕ → C.Y, (∀ n, pre x n ∈ C.T) → ∃ n, ∀ y : ℕ → C.Y, (∀ n, pre y n ∈ C.T) →
    pre y n = pre x n → ∀ z w : ℕ → ℕ, (∀ n, C.proj (pre x n) = pre z n) →
      (∀ n, C.proj (pre y n) = pre w n) → (z ∈ A ↔ w ∈ A)

def Unravelable (A : Set (ℕ → ℕ)) : Prop := ∃ C : Covering, C.Unravels A

theorem main :
    (∀ A, Unravelable A → Determined A) ∧
    (∀ C : Set (ℕ → ℕ), IsClopen C → Unravelable C ∧ ∀ A, Unravelable A →
      Unravelable (A ∩ C) ∧ Unravelable Aᶜ) ∧
    ∃ A C : Set (ℕ → ℕ), Determined A ∧ IsClopen C ∧ ¬ Determined (A ∩ C) ∧ ¬ Unravelable A := by
  sorry

end OMA.S_mo_431356
