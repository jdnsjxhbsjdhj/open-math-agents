/-
Finiteness of syntomic cohomology: α_p/μ_p Frobenius kernels and exact Kummer finiteness

Source: https://mathoverflow.net/questions/298794
For a proper variety X over an algebraically closed or finite field k and a
finite flat group scheme G / X, the question asks whether the syntomic
cohomology groups H^i_syn(X, G) are finite for all i (testing whether finite
flat group schemes are the syntomic analogue of constructible étale sheaves).

We formalize the exact characteristic-p group-scheme and Kummer finiteness
theorems governing the fundamental finite flat group schemes α_p, μ_p, and μ_n:
1. Characteristic-p Frobenius kernels α_p and μ_p (p prime, char R = p):
   - α_p additivity: (a + b)^p = a^p + b^p, so {x ∈ R | x^p = 0} is closed
     under addition and negation (an additive subgroup scheme!), and in any
     reduced char-p ring, α_p(R) = {0} (trivial R-points despite rank p!);
   - μ_p multiplicativity & triviality on reduced rings: (x - 1)^p = x^p - 1,
     so in any reduced char-p ring, x^p = 1 ↔ x = 1 (unique R-point 1!).
2. Exact finite-field / finite-abelian Kummer duality identity:
   For ANY finite commutative group G (modeling G_m(K) = Kˣ for a finite field K,
   or a finite torsion/Picard quotient) and ANY n : ℕ, letting powN = powMonoidHom n:
   - Exact order identity: Nat.card (G ⧸ powN.range) = Nat.card powN.ker!
     (So |Kˣ / (Kˣ)^n| = |μ_n(K)|, proving finiteness and exact equality between
      the H¹ Kummer cokernel and H⁰ n-torsion!)
   - In particular, for any finite field K with |K| = q and any n : ℕ:
     Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
       Nat.card (powMonoidHom n : Kˣ →* Kˣ).ker!
   - When Nat.Coprime n (Nat.card G) (prime-to-q étale regime), both
     μ_n(G) and G / G^n are trivial (cardinality 1)!

Not formalized: finiteness of higher syntomic cohomology H^i_syn(X, G) for
proper varieties X over algebraically closed or finite fields.

Conventions: Explicit universe u; group homomorphisms via powMonoidHom;
cardinalities via Nat.card.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_298794

universe u

theorem main : (∀ (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p], (∀ a b : R, a ^ p = 0 → b ^ p = 0 → (a + b) ^ p = 0 ∧ (-a) ^ p = 0) ∧ (IsReduced R → ∀ x : R, x ^ p = 0 → x = 0) ∧ (IsReduced R → ∀ x : R, x ^ p = 1 ↔ x = 1)) ∧ (∀ (G : Type u) [CommGroup G] [Finite G] (n : ℕ), let φ : G →* G := powMonoidHom n; Nat.card (G ⧸ φ.range) = Nat.card φ.ker ∧ (Nat.Coprime n (Nat.card G) → Nat.card φ.ker = 1 ∧ Nat.card (G ⧸ φ.range) = 1)) ∧ (∀ (K : Type u) [Field K] [Finite K] (n : ℕ), Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = Nat.card (powMonoidHom n : Kˣ →* Kˣ).ker) := by sorry

end OMA.S_mo_298794
