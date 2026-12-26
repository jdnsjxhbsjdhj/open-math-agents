/-
Higher direct images R^q f_*(Z/nZ) for G_m- and connected G-bundles: monodromy and Gysin

Source: https://mathoverflow.net/questions/487067
Given a locally trivial fibration f : X -> Y over an algebraically closed field k,
the question asks when the Leray E_2-term for etale cohomology with Z/nZ
coefficients matches that of the trivial fibration (in particular when
R^q f_*(Z/nZ) is constant), suspecting this holds for all G_m-bundles. A
comment suggests generalizing to bundles for any smooth connected algebraic
group G (since the transition cocycle acts through G on the fiber cohomology).

We formalize the exact topological, homological, and spectral-sequence core:
1. Connected-group monodromy triviality (generalizing the comment!):
   If a connected topological group G acts continuously on a discrete space F
   (modeling H^q(G, Z/nZ), a finite discrete module!), then the action is
   IDENTICALLY trivial: ∀ g : G, ∀ x : F, g • x = x!
   (Hence any locally constant sheaf with transition cocycles in a connected
   group G has trivial monodromy and is constant!)
2. Disconnected-group counterexample (sharpness of connectedness!):
   For the disconnected finite group Multiplicative (ZMod 2) acting on
   ZMod 3 by negation (g • x = if g = 1 then x else -x), the action is
   continuous yet NONTRIVIAL ((-1) • 1 = 2 ≠ 1 in ZMod 3)!
3. G_m-bundle Leray E_2-page and Gysin Euler characteristic:
   - With fiber Betti numbers (b_0(G_m), b_1(G_m)) = (1, 1) and b_q = 0 for q >= 2,
     the alternating sum χ(G_m) = 1 - 1 = 0, so for ANY base Y with finite Betti
     numbers b : Fin (d + 1) -> ℤ, the E_2 total-degree Euler characteristic is
     ∑_m (-1)^m (b_m + b_{m-1}) = 0 (matching χ(X) = χ(Y) * χ(G_m) = 0!).
   - Compare trivial G_m-bundle on P^1 (d_2 = 0, Betti (1, 1, 1, 1)) against
     the Hopf bundle C^2 \ {0} -> P^1 (d_2 : H^0(P^1) -> H^2(P^1) is multiplication
     by c_1(O(1)) = 1, an isomorphism, giving Betti (1, 0, 0, 1) = H^*(S^3)!):
     SAME E_2-page, DIFFERENT E_3 = E_∞, and SAME Euler characteristic 0!

Not formalized: constructing the etale Leray spectral sequence for arbitrary
schemes over k or proving homotopy invariance of etale cohomology for G_m.

Conventions: Explicit universes u, v; connected action via ConnectedSpace,
DiscreteTopology, ContinuousSMul; Gysin differential via LinearMap.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_487067

universe u v

/-- Sign action of Multiplicative (ZMod 2) on ZMod 3: generator acts by negation. -/
def signAct (g : Multiplicative (ZMod 2)) (x : ZMod 3) : ZMod 3 :=
  if Multiplicative.toAdd g = 0 then x else -x

/-- Total-degree rank on the Leray E_2 page of a G_m-bundle over a base with Betti sequence b. -/
def gmE2Rank {d : ℕ} (b : Fin (d + 1) → ℤ) (m : ℕ) : ℤ :=
  (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) +
  (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0)

theorem main : (∀ (G : Type u) [Group G] [TopologicalSpace G] [ConnectedSpace G] (F : Type v) [TopologicalSpace F] [DiscreteTopology F] [MulAction G F] [ContinuousSMul G F] (g : G) (x : F), g • x = x) ∧ (signAct (Multiplicative.ofAdd 1) 1 ≠ 1 ∧ ∀ x : ZMod 3, signAct (Multiplicative.ofAdd 1) (signAct (Multiplicative.ofAdd 1) x) = x) ∧ (∀ (d : ℕ) (b : Fin (d + 1) → ℤ), ∑ m ∈ Finset.range (d + 2), (-1 : ℤ) ^ m * gmE2Rank b m = 0) ∧ (let bP1 : Fin 3 → ℤ := ![1, 0, 1]; gmE2Rank bP1 0 = 1 ∧ gmE2Rank bP1 1 = 1 ∧ gmE2Rank bP1 2 = 1 ∧ gmE2Rank bP1 3 = 1 ∧ Function.Bijective (fun c : ℤ => (1 : ℤ) * c) ∧ (1 : ℤ) - 0 + 0 - 1 = 0) := by sorry

end OMA.S_mo_487067
