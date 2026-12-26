import Mathlib

/-!
# Planar Tree Dessins d'Enfants and Galois Orbit-Stabilizer Invariants

Source: https://mathoverflow.net/questions/3840 (question body on dessins
d'enfants arising as connected trees from Seiberg–Witten curves and the action
of `Gal(ℚ̄/ℚ)` on trees).

This statement formalizes two exact pillars of bipartite tree dessins and
their Galois orbits:
1. **Bipartite handshaking and tree Euler formula:** for any finite bipartite
   graph given by black vertices `B`, white vertices `W`, and edges `E` with
   endpoints `src : E → B` and `dst : E → W`,
   `∑ b : B, Nat.card {e : E // src e = b} = Nat.card E` and
   `∑ w : W, Nat.card {e : E // dst e = w} = Nat.card E`; and if the dessin
   is a planar tree (`f = 1`, `v - e + f = 2`, `v = b + w`), then
   `b + w = e + 1` (and for `e ≥ 1`, `b ≥ 1` and `w ≥ 1`).
2. **Galois orbit-stabilizer and passport invariance:** for any finite group
   `G` acting on a set `X` (modeling a finite Galois quotient acting on dessins
   of a fixed degree), every `x : X` satisfies
   `Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G`,
   and any `G`-invariant passport map `inv : X → P` (such as edge count and
   bipartite degree multisets) is constant on every orbit.

What is not formalized: Belyi's theorem, Seiberg–Witten curves of pure
`U(N)` gauge theory, or the faithfulness of the `Gal(ℚ̄/ℚ)` action on trees.

Credit: @yhay81
-/

namespace OMA.S_mo_3840

theorem main : (∀ (B W E : Type) [Fintype B] [Fintype W] [Fintype E] (src : E → B) (dst : E → W), (∑ b : B, Nat.card {e : E // src e = b}) = Nat.card E ∧ (∑ w : W, Nat.card {e : E // dst e = w}) = Nat.card E) ∧ (∀ b w e f : ℕ, f = 1 → (b + w : ℤ) - (e : ℤ) + (f : ℤ) = 2 → b + w = e + 1) ∧ (∀ (G X P : Type) [Group G] [Finite G] [MulAction G X] (inv : X → P), (∀ (g : G) (x : X), inv (g • x) = inv x) → ∀ x : X, Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G ∧ ∀ y ∈ MulAction.orbit G x, inv y = inv x) := by sorry

end OMA.S_mo_3840
