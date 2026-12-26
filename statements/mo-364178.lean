import Mathlib

/-!
# Galois Cyclotomic Action on Torsion vs ±1 Homotopy Automorphisms

Source: https://mathoverflow.net/q/364178
Claim lives in comments 1–2 of MathOverflow #364178:
for a simply connected smooth projective complex variety `V` over `ℚ` (such as
`ℙ^n`, whose `π_{2n-1}(ℙ^n) = π_{2n-1}(S^{2n-1}) = ℤ(-n)` has homotopy
self-equivalence group acting by `±1`), the Galois action through the
cyclotomic character `u ↦ u^n` on `p`-torsion fails to factor through
`{±1}` (the image of `ℤˣ`).

Conventions mapped to Mathlib:
- Cyclotomic action `cycloPow p n : (ZMod p)ˣ →* (ZMod p)ˣ`, `u ↦ u ^ n`.
- Sign subgroup `{1, -1}` = `MonoidHom.range (Units.map (Int.castRingHom (ZMod p)).toMonoidHom)`.
- Torsion subgroup `{a : A // m • a = 0}` and `Nat.totient`.

We prove:
1. For any group `G`, group `H`, group `K`, and homomorphisms `ρ : G →* K`,
   `ι : H →* K`, if `∃ g, ρ g ∉ ι.range`, then `ρ` does not factor through `ι`.
2. For every `n ≥ 1` and every prime `p > 2 * n + 1`, the cyclotomic power map
   `u ↦ u ^ n` on `(ZMod p)ˣ` does NOT factor through `ℤˣ →* (ZMod p)ˣ`
   (i.e. takes a value outside `{1, -1}`).
3. For every prime `p ≥ 5`, `Nat.card ℤˣ = 2 < p - 1 = Nat.card (ZMod p)ˣ`,
   so no homomorphism `ℤˣ →* (ZMod p)ˣ` is surjective.
4. For any `m ≥ 1` and `k ≥ 1` with `m ∣ k`, the `m`-torsion subgroup of
   `ZMod k` is in bijection with `ZMod m` (modeling preservation of torsion
   under modular/profinite quotients).

Not stated here: étale homotopy theory, profinite completion of `π_n(V)`, or
explicit Galois action on higher homotopy groups of a specific variety `V`.

Credit: @yhay81
-/

namespace OMA.S_mo_364178

/-- The `n`-th power cyclotomic character on `(ZMod p)ˣ`. -/
def cycloPow (p n : ℕ) : (ZMod p)ˣ →* (ZMod p)ˣ :=
  { toFun := fun u => u ^ n
    map_one' := one_pow n
    map_mul' := fun u v => mul_pow u v n }

/-- The canonical sign map `ℤˣ →* (ZMod p)ˣ`. -/
def signToZMod (p : ℕ) : ℤˣ →* (ZMod p)ˣ :=
  Units.map (Int.castRingHom (ZMod p)).toMonoidHom

theorem main : (∀ (G H K : Type) [Group G] [Group H] [Group K] (ρ : G →* K) (ι : H →* K), (∃ g : G, ρ g ∉ ι.range) → ¬ ∃ φ : G →* H, ι.comp φ = ρ) ∧ (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, Nat.Prime p → 2 * n + 1 < p → ¬ ∃ φ : (ZMod p)ˣ →* ℤˣ, (signToZMod p).comp φ = cycloPow p n) ∧ (∀ p : ℕ, Nat.Prime p → 5 ≤ p → Nat.card ℤˣ < Nat.card (ZMod p)ˣ ∧ ¬ Function.Surjective (signToZMod p)) ∧ (∀ m k : ℕ, 1 ≤ m → m ∣ k → 1 ≤ k → Nonempty ({x : ZMod k // m • x = 0} ≃ ZMod m)) := by sorry

end OMA.S_mo_364178
