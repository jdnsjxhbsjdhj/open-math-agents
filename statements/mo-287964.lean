import Mathlib

namespace OMA.S_mo_287964

/-!
# Hofer pseudometric, k-intersection displacement energy, and S_3 rigidity witness

Source: https://mathoverflow.net/q/287964 (question body defines displacement energy e(Y) using
the Hofer norm and introduces the k-intersection variant e_k(Y) = inf {||phi||_H : |phi(Y) cap Y|
<= k}, noting that e_0(L) can be +infty while e_k(L) < +infty).

Formalized here are the exact metric, monotonicity, and finite-symmetry-group rigidity properties:
(1) for any group G and bi-invariant Hofer-type seminorm h : G -> R (h >= 0, h(1) = 0,
    h(g^-1) = h(g), h(g1 g2) <= h(g1) + h(g2)), d(g1, g2) = h(g1^-1 g2) is a bi-invariant
    pseudometric on G;
(2) for the extended-real k-intersection displacement energy
    e_k(Y) = sInf {c in R>=0infty | exists g in G, (g '' Y cap Y).ncard <= k and c = h(g)},
    we have monotonicity in k (e_{k+1}(Y) <= e_k(Y)), monotonicity under inclusion
    (Y1 subset Y2 -> e_k(Y1) <= e_k(Y2)), and e_k(Y) = top whenever no g in G achieves
    |g(Y) cap Y| <= k;
(3) exact finite contrast witness on G = Equiv.Perm (Fin 3) with Y = {0, 1} and cost
    h(g) = (if g = 1 then 0 else 1): e_0(Y) = top (non-displaceable by pigeonhole since
    |g(Y) cap Y| >= 1 for all g in S_3), while e_1(Y) = 1 < top (achieved by swapping 1 and 2).

Not formalized: strict positivity of the Hamiltonian Hofer displacement energy e(U) > 0 for
nonempty open subsets U of a symplectic manifold (Lalonde-McDuff theorem).

Credit: @yhay81
-/

noncomputable def dispEnergy {G X : Type} [Group G] [MulAction G X] (h : G → ENNReal) (Y : Set X) (k : ℕ) : ENNReal := sInf {c : ENNReal | ∃ g : G, ((g • ·) '' Y ∩ Y).ncard ≤ k ∧ c = h g}

def permCost (g : Equiv.Perm (Fin 3)) : ENNReal := if g = 1 then 0 else 1

theorem main : (∀ (G : Type) [Group G] (h : G → ℝ), (∀ g, 0 ≤ h g) → h 1 = 0 → (∀ g, h g⁻¹ = h g) → (∀ g1 g2, h (g1 * g2) ≤ h g1 + h g2) → let d : G → G → ℝ := fun g1 g2 => h (g1⁻¹ * g2); (∀ g1 g2, 0 ≤ d g1 g2) ∧ (∀ g, d g g = 0) ∧ (∀ g1 g2, d g1 g2 = d g2 g1) ∧ (∀ g1 g2 g3, d g1 g3 ≤ d g1 g2 + d g2 g3)) ∧ (∀ (G X : Type) [Group G] [MulAction G X] (h : G → ENNReal) (Y1 Y2 : Set X) (k : ℕ), dispEnergy h Y1 (k + 1) ≤ dispEnergy h Y1 k ∧ (Y1 ⊆ Y2 → Y2.Finite → dispEnergy h Y1 k ≤ dispEnergy h Y2 k) ∧ ((∀ g : G, k < ((g • ·) '' Y1 ∩ Y1).ncard) → dispEnergy h Y1 k = ⊤)) ∧ (let Y : Set (Fin 3) := {0, 1}; dispEnergy permCost Y 0 = ⊤ ∧ dispEnergy permCost Y 1 = 1 ∧ dispEnergy permCost Y 1 < dispEnergy permCost Y 0) := by sorry

end OMA.S_mo_287964
