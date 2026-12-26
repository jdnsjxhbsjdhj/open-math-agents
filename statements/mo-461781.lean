import Mathlib

/-!
# Weyl-Orbit Fibers of the Unramified Satake Parameter Map

Source: https://mathoverflow.net/questions/461781 (question body studying the
fibers of the unramified local Langlands map `LL_ur : Π_ur(G) → Φ_ur(G)` via
the Satake isomorphism and Weyl-group action on a maximal torus `T`).

For a finite group `W` (the Weyl group) acting on a set `T` (unramified
characters of a maximal torus `T(F)`), let `q : T → Quotient (MulAction.orbitRel W T)`
be the Satake quotient map:
1. `q` is surjective, and `q t₁ = q t₂ ↔ ∃ w : W, w • t₁ = t₂`.
2. For every `t : T`, the fiber `{s : T | q s = q t}` equals `MulAction.orbit W t`,
   and satisfies the orbit-stabilizer identity
   `Nat.card (MulAction.orbit W t) * Nat.card (MulAction.stabilizer W t) = Nat.card W`.
3. Regular parameter: if `MulAction.stabilizer W t = ⊥`, then the fiber has
   cardinality `Nat.card W`; fixed parameter: if `∀ w : W, w • t = t`, then the
   fiber is the singleton `{t}`.

What is not formalized: non-archimedean local fields, reductive groups, the
Satake isomorphism, or the relation between `L`-packets and Weyl orbits.

Credit: @yhay81
-/

namespace OMA.S_mo_461781

theorem main : ∀ (W T : Type) [Group W] [Finite W] [MulAction W T], let q : T → Quotient (MulAction.orbitRel W T) := Quotient.mk (MulAction.orbitRel W T); Function.Surjective q ∧ (∀ t₁ t₂ : T, q t₁ = q t₂ ↔ ∃ w : W, w • t₁ = t₂) ∧ (∀ t : T, {s : T | q s = q t} = MulAction.orbit W t ∧ Nat.card (MulAction.orbit W t) * Nat.card (MulAction.stabilizer W t) = Nat.card W ∧ (MulAction.stabilizer W t = ⊥ → Nat.card (MulAction.orbit W t) = Nat.card W) ∧ ((∀ w : W, w • t = t) → MulAction.orbit W t = {t})) := by sorry

end OMA.S_mo_461781
