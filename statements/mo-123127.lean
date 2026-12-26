import Mathlib

/-!
# Pseudo-Reductive Non-Reductive Weil Restriction Groups of Small Dimension

Source: https://mathoverflow.net/q/123127
The question asks whether there exist pseudo-reductive (but not reductive) linear algebraic groups
of small dimension over an imperfect field `k` of positive characteristic `p`, mentioning Weil
restrictions of scalars from purely inseparable field extensions of `k`.

This formalization establishes the Weil restriction `G = R_{L/k}(G_m)` for a simple purely
inseparable extension `L = k[X]/(X^p - a)` over any imperfect field `k` of prime characteristic `p`
with `a ∈ k \ k^p`:
1. `X^p - a` is irreducible over `k`, so `L = k[X]/(X^p - a)` is a field of degree `p` over `k`
   (dimension `p` as a `k`-algebraic group, hence dimension `2` when `p = 2`).
2. `L` is purely inseparable over `k` (`∀ x : L, x^p ∈ range(k → L)`), and the `k`-points `G(k) = Lˣ`
   contain no nontrivial `p`-torsion (`∀ u : Lˣ, u^p = 1 → u = 1`), while the quotient `Lˣ / kˣ`
   is nontrivial of exponent dividing `p`.
3. Base change to `L` yields an `L`-algebra isomorphism `L ⊗_k L ≃ₐ[L] L[ε]/(ε^p)` sending
   `1 ⊗ α ↦ α + ε`. The kernel `U` of the augmentation `(L[ε]/(ε^p))ˣ →* Lˣ` (`ε ↦ 0`) is a
   nontrivial normal unipotent subgroup (`∀ u ∈ U, (u.val - 1)^p = 0`, `1 + ε ∈ U`, `1 + ε ≠ 1`),
   showing `G_L` is not reductive; yet `U` meets the `k`-points `{ 1 ⊗ x | x ∈ Lˣ }` trivially.
4. When `p = 2`, `dim_k L = 2` and `G_L ≃* Lˣ × Multiplicative L` (i.e., `G_m × G_a`).
5. An explicit witness exists for `p = 2` over `k = RatFunc (ZMod 2)` with `a = RatFunc.X`.

Not formalized: Totaro's dimension-2 commutative extensions over arbitrary odd characteristic `p`,
nor the scheme-theoretic classification of Conrad-Gabber-Prasad.

Credit: @yhay81
-/

namespace OMA.S_mo_123127

/-- The defining polynomial `X^p - C a` for a simple purely inseparable extension. -/
noncomputable def insepPoly (p : ℕ) {k : Type} [Field k] (a : k) : Polynomial k :=
  Polynomial.X ^ p - Polynomial.C a

/-- The truncated polynomial ring `L[ε]/(ε^p)`. -/
abbrev TruncPoly (p : ℕ) (L : Type) [CommRing L] : Type :=
  Polynomial L ⧸ (Ideal.span { Polynomial.X ^ p } : Ideal (Polynomial L))

theorem main : (∀ (p : ℕ) [Fact (Nat.Prime p)] (k : Type) [Field k] [CharP k p] (a : k), (¬ ∃ b : k, b ^ p = a) → Irreducible (insepPoly p a) ∧ (let L := AdjoinRoot (insepPoly p a); Module.finrank k L = p ∧ (∀ x : L, x ^ p ∈ Set.range (algebraMap k L)) ∧ (∀ u : Lˣ, u ^ p = 1 → u = 1) ∧ (∃ x : Lˣ, (x : L) ∉ Set.range (algebraMap k L) ∧ ((x ^ p : Lˣ) : L) ∈ Set.range (algebraMap k L)) ∧ (∃ e : TensorProduct k L L ≃ₐ[L] TruncPoly p L, (∀ x : L, e (TensorProduct.tmul k x 1) = algebraMap L (TruncPoly p L) x) ∧ e (TensorProduct.tmul k 1 (AdjoinRoot.root (insepPoly p a))) = algebraMap L (TruncPoly p L) (AdjoinRoot.root (insepPoly p a)) + Ideal.Quotient.mk (Ideal.span { Polynomial.X ^ p } : Ideal (Polynomial L)) Polynomial.X ∧ (∃ aug : (TruncPoly p L)ˣ →* Lˣ, (∀ l : Lˣ, aug (Units.map (algebraMap L (TruncPoly p L)).toMonoidHom l) = l) ∧ (∀ u : (TruncPoly p L)ˣ, u ∈ aug.ker → (u.val - 1) ^ p = 0) ∧ (∃ u : (TruncPoly p L)ˣ, u ∈ aug.ker ∧ u ≠ 1) ∧ (∀ x : Lˣ, Units.map e.toRingHom.toMonoidHom (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L)).toRingHom.toMonoidHom x) ∈ aug.ker → x = 1))))) ∧ (∀ (k : Type) [Field k] [CharP k 2] (a : k), (¬ ∃ b : k, b ^ 2 = a) → Module.finrank k (AdjoinRoot (insepPoly 2 a)) = 2 ∧ Nonempty ((TruncPoly 2 (AdjoinRoot (insepPoly 2 a)))ˣ ≃* (AdjoinRoot (insepPoly 2 a))ˣ × Multiplicative (AdjoinRoot (insepPoly 2 a)))) ∧ (∃ a : RatFunc (ZMod 2), ¬ ∃ b : RatFunc (ZMod 2), b ^ 2 = a) := by sorry

end OMA.S_mo_123127
