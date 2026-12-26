import Mathlib

/-!
# Universal Property of Abelianization and Degree-`1` Inflation–Restriction

Source: https://mathoverflow.net/questions/393126 (question body on connecting
the idele class group and étale cohomology via `G_k^{ab} = G_k / [G_k, G_k]`
and the Lyndon–Hochschild–Serre spectral sequence
`H^p(G/N, H^q(N, M)) → H^{p+q}(G, M)`).

This statement formalizes two exact group-cohomological pillars:
1. **Universal property of `G ⧸ commutator G`:** for any group `G`, commutative
   group `A`, and homomorphism `φ : G →* A`, we have `commutator G ≤ φ.ker` and
   there exists a unique homomorphism `ψ : (G ⧸ commutator G) →* A` satisfying
   `∀ g : G, ψ (QuotientGroup.mk g) = φ g`.
2. **Exactness of degree-`1` inflation–restriction at the cocycle level:** for
   any group `G`, normal subgroup `N : Subgroup G` (`[N.Normal]`), additive
   commutative group `M` with `[DistribMulAction G M]`, and `1`-cocycle
   `c : G → M` (`∀ g h, c (g * h) = c g + g • c h`), if `c` vanishes on `N`
   (`∀ n ∈ N, c n = 0`), then:
   - `c` takes values in `N`-invariants (`∀ g, ∀ n ∈ N, n • c g = c g`),
   - `c` is constant on left `N`-cosets (`∀ g, ∀ n ∈ N, c (g * n) = c g`), and
   - `c` descends uniquely to a `1`-cocycle `c̄ : (G ⧸ N) → M` satisfying
     `c̄ (QuotientGroup.mk g) = c g` and the quotient cocycle law
     `c̄ (q₁ * q₂) = c̄ q₁ + q₁ • c̄ q₂` (written via lifts `g₁, g₂`).

What is not formalized: profinite completions, global class field theory
`Ĉ_k ≅ G_k^{ab}`, or the full Lyndon–Hochschild–Serre spectral sequence.

Credit: @yhay81
-/

namespace OMA.S_mo_393126

theorem main : (∀ (G A : Type) [Group G] [CommGroup A] (φ : G →* A), commutator G ≤ φ.ker ∧ ∃! ψ : (G ⧸ commutator G) →* A, ∀ g : G, ψ (QuotientGroup.mk g) = φ g) ∧ (∀ (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] (N : Subgroup G) [N.Normal] (c : G → M), (∀ g h : G, c (g * h) = c g + g • c h) → (∀ n : G, n ∈ N → c n = 0) → (∀ (g n : G), n ∈ N → n • c g = c g) ∧ (∀ (g n : G), n ∈ N → c (g * n) = c g) ∧ (∃! cbar : (G ⧸ N) → M, (∀ g : G, cbar (QuotientGroup.mk g) = c g) ∧ (∀ g₁ g₂ : G, cbar (QuotientGroup.mk g₁ * QuotientGroup.mk g₂) = cbar (QuotientGroup.mk g₁) + g₁ • cbar (QuotientGroup.mk g₂)))) := by sorry

end OMA.S_mo_393126
