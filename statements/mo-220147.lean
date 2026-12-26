import Mathlib

/-!
Source: https://mathoverflow.net/questions/220147
Credit: @Kay0k1

Gromov link conditions and combinatorial Gauss-Bonnet obstruction for
2-dimensional cube (square) complexes modeling hyperbolic surfaces:
for the cyclic vertex link C_n (n >= 3), the CAT(0) link condition
(triangle-free) holds iff n >= 4, and the CAT(-1) link condition
(triangle-free and 4-cycle-free) holds iff n >= 5. Consequently, for any
finite 2D square complex with V vertices, E edges, and F squares satisfying
2*E = 4*F, if every vertex has degree >= 5 (the CAT(-1) link condition) then
4 * (V - E + F) <= -V (strictly negative Euler characteristic when V > 0).
-/

namespace OMA.S_mo_220147

def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a

def IsFourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a

def IsCATZero2Link {V : Type*} (G : SimpleGraph V) : Prop :=
  IsTriangleFree G

def IsCATNegOne2Link {V : Type*} (G : SimpleGraph V) : Prop :=
  IsTriangleFree G ∧ IsFourCycleFree G

def cycleG (n : ℕ) : SimpleGraph (ZMod n) where
  Adj a b := a ≠ b ∧ (b - a = 1 ∨ a - b = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
  (∀ n : ℕ, 3 ≤ n → (IsCATZero2Link (cycleG n) ↔ 4 ≤ n)) ∧
  (∀ n : ℕ, 3 ≤ n → (IsCATNegOne2Link (cycleG n) ↔ 5 ≤ n)) ∧
  (∀ (V E F : ℕ) (deg : Fin V → ℕ),
      E = 2 * F →
      (∑ v : Fin V, deg v) = 2 * E →
      (∀ v : Fin V, 5 ≤ deg v) →
      4 * ((V : ℤ) - E + F) ≤ -(V : ℤ)) := by
  sorry

end OMA.S_mo_220147
