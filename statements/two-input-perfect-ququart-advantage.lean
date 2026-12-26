import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators ComplexOrder

namespace OMA.S_two_input_perfect_ququart_advantage

/-- A two-input prepare-and-measure game with finite input set `Fin nX`, finite output set `Fin nB`,
Bob's binary input `y : Fin 2`, promise relation `P`, and nonempty winning sets `A`. -/
structure TwoInputGame where
  nX : ℕ
  nB : ℕ
  hnX : 0 < nX
  hnB : 0 < nB
  promise : Fin nX → Fin 2 → Prop
  win : Fin nX → Fin 2 → Fin nB → Prop
  win_nonempty : ∀ x y, promise x y → ∃ b : Fin nB, win x y b

/-- A perfect four-dimensional quantum strategy (without shared entanglement) for a two-input game. -/
def HasPerfectQuantum4 (G : TwoInputGame) : Prop :=
  ∃ (ρ : Fin G.nX → Matrix (Fin 4) (Fin 4) ℂ)
    (M : Fin 2 → Fin G.nB → Matrix (Fin 4) (Fin 4) ℂ),
    (∀ x, (ρ x).PosSemidef ∧ Matrix.trace (ρ x) = 1) ∧
    (∀ y b, (M y b).PosSemidef) ∧
    (∀ y, ∑ b : Fin G.nB, M y b = 1) ∧
    (∀ x y b, G.promise x y → ¬ G.win x y b → Matrix.trace (ρ x * M y b) = 0)

/-- A perfect four-message classical strategy for a two-input game. -/
def HasPerfectClassical4 (G : TwoInputGame) : Prop :=
  ∃ (f : Fin G.nX → Fin 4) (g : Fin 4 → Fin 2 → Fin G.nB),
    ∀ x y, G.promise x y → G.win x y (g (f x) y)

/-- Open question (Cruzeiro 2026): does there exist a two-input prepare-and-measure game admitting
a perfect dimension-four quantum strategy and no perfect four-message classical strategy? -/
theorem main :
    ∃ G : TwoInputGame, HasPerfectQuantum4 G ∧ ¬ HasPerfectClassical4 G := by
  sorry

end OMA.S_two_input_perfect_ququart_advantage
