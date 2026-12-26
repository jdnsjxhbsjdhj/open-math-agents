import Mathlib

/-!
# Full `2`-Torsion Descent Target `(a, b, c) ∈ G³` with `a * b * c = 1`

Source: https://mathoverflow.net/questions/484523 (question body on the
biquadratic field extension associated to multiplication by `2` on an elliptic
curve with rational `2`-torsion `E[2] ⊂ E(K)`).

This statement formalizes three exact algebraic facts of `2`-descent:
1. **Product-is-square identity:** over any field `K`, if
   `y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)` with `x ≠ e₁`, `x ≠ e₂`, `x ≠ e₃`,
   then the class of `(x - e₁) * (x - e₂) * (x - e₃)` in the square-class group
   `Kˣ ⧸ (MonoidHom.mk' (fun u : Kˣ ↦ u ^ 2) _).range` is `1`, and every
   element of that quotient has order dividing `2`.
2. **Biquadratic kernel isomorphism:** for any commutative group `G` (in
   particular `G = Kˣ ⧸ Kˣ²`), the kernel of the product map
   `μ : G × G × G →* G`, `(a, b, c) ↦ a * b * c`, is isomorphic to `G × G`
   (so for `G = ZMod 2` multiplicative, the kernel has order `4`, giving a
   Klein-`4` biquadratic group).
3. **Discriminant nonvanishing for distinct `2`-torsion:** if `e₁, e₂, e₃ : K`
   are pairwise distinct, then `((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 ≠ 0`.

What is not formalized: the full `2`-descent homomorphism `E(K) / 2E(K) ↪ (Kˣ / Kˣ²)²`
or generalizations to multiplication by `n`.

Credit: @yhay81
-/

namespace OMA.S_mo_484523

theorem main : (∀ (K : Type) [Field K] (e₁ e₂ e₃ x y : K) (hx1 : x - e₁ ≠ 0) (hx2 : x - e₂ ≠ 0) (hx3 : x - e₃ ≠ 0), let sq : Kˣ →* Kˣ := { toFun := fun u ↦ u ^ 2, map_one' := one_pow 2, map_mul' := fun a b ↦ mul_pow a b 2 }; y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) → (QuotientGroup.mk (Units.mk0 (x - e₁) hx1 * Units.mk0 (x - e₂) hx2 * Units.mk0 (x - e₃) hx3) : Kˣ ⧸ sq.range) = 1 ∧ (∀ q : Kˣ ⧸ sq.range, q ^ 2 = 1)) ∧ (∀ (G : Type) [CommGroup G], let μ : G × G × G →* G := { toFun := fun p ↦ p.1 * p.2.1 * p.2.2, map_one' := by simp, map_mul' := fun p q ↦ by dsimp only [Prod.fst_mul, Prod.snd_mul]; ac_rfl }; Nonempty (μ.ker ≃* G × G)) ∧ (∀ (K : Type) [Field K] (e₁ e₂ e₃ : K), e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ → ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 ≠ 0) := by sorry

end OMA.S_mo_484523
