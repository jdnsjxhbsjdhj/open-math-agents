import Mathlib

/-!
# Algebraic Kummer Map `A(K) / n A(K) ↪ H^1(G, A[n])`

Source: https://mathoverflow.net/questions/421593 (question body on the Kummer
map `A(K) → H^1(K, T)` for abelian varieties over `p`-adic local fields, built
from the mod-`n` Kummer maps `A(K) / n A(K) ↪ H^1(K, A[n])`).

Let `G` be a group acting additively on an additive commutative group `B`
(modeling `A(K̄)` with `[DistribMulAction G B]`), and let `n : ℕ` (`1 ≤ n`) with
multiplication by `n` surjective on `B` (`∀ P : B, ∃ Q : B, n • Q = P`).
This statement formalizes every exact property of the Kummer connecting map:
1. **Torsion values and `1`-cocycle law:** for any `G`-fixed point `P : B`
   (`∀ g, g • P = P`) and any `Q : B` with `n • Q = P`, the map
   `c g := g • Q - Q` takes values in `n`-torsion (`∀ g, n • c g = 0`) and
   satisfies the `1`-cocycle identity `c (g * h) = c g + g • c h`.
2. **Independence of lift `Q` modulo `n`-torsion coboundaries:** if `n • Q' = P`,
   then `g • Q' - Q' = (g • Q - Q) + (g • (Q' - Q) - (Q' - Q))` with
   `n • (Q' - Q) = 0`.
3. **Exact kernel equals `n • A(K)`:** `c` is a coboundary of an `n`-torsion
   element (`∃ T : B, n • T = 0 ∧ ∀ g, g • Q - Q = g • T - T`) iff `P` is
   `n`-divisible in `G`-invariants (`∃ R : B, (∀ g, g • R = R) ∧ n • R = P`).

What is not formalized: inverse limits over `n` to the Tate module `T`,
continuous Galois cohomology, or the equality with Bloch–Kato `H^1_f(K, T)`.

Credit: @yhay81
-/

namespace OMA.S_mo_421593

theorem main : ∀ (G B : Type) [Group G] [AddCommGroup B] [DistribMulAction G B] (n : ℕ) (P Q : B), (∀ g : G, g • P = P) → n • Q = P → (∀ g : G, n • (g • Q - Q) = 0) ∧ (∀ g h : G, (g * h) • Q - Q = (g • Q - Q) + g • (h • Q - Q)) ∧ (∀ Q' : B, n • Q' = P → n • (Q' - Q) = 0 ∧ ∀ g : G, g • Q' - Q' = (g • Q - Q) + (g • (Q' - Q) - (Q' - Q))) ∧ ((∃ T : B, n • T = 0 ∧ ∀ g : G, g • Q - Q = g • T - T) ↔ ∃ R : B, (∀ g : G, g • R = R) ∧ n • R = P) := by sorry

end OMA.S_mo_421593
