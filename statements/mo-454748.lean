import Mathlib

/-!
# Quotient-Lattice Isogenies, Norm Splitting, and `p`-Torsion Index `p ^ 2`

Source: https://mathoverflow.net/questions/454748 (question body on the CM
elliptic curve isogeny `ℂ / Λ → ℂ / 𝔭̄ Λ` for a split prime `p 𝒪_K = 𝔭 𝔭̄`).

This statement formalizes three exact algebraic pillars:
1. **Kernel of a lattice-inclusion isogeny:** for any additive commutative
   group `A` and subgroups `Λ₁ ≤ Λ₂ ≤ A`, the natural projection
   `A ⧸ Λ₁ →+ A ⧸ Λ₂` is surjective and its kernel is additively isomorphic to
   `Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂` (realizing `ker(ℂ / Λ₁ → ℂ / Λ₂) ≅ Λ₂ / Λ₁`).
2. **Brahmagupta–Fibonacci norm multiplicativity and splitting `p = π π̄`:** for
   all integers `D a b c d : ℤ`,
   `(a ^ 2 + D * b ^ 2) * (c ^ 2 + D * d ^ 2) = (a * c - D * b * d) ^ 2 + D * (a * d + b * c) ^ 2`,
   and setting `π(a, b) = (a, b)` and `π̄(a, b) = (a, -b)` yields
   `(a * a - D * b * (-b), a * (-b) + b * a) = (a ^ 2 + D * b ^ 2, 0)`.
3. **Index of `p Λ` in a rank-`2` lattice:** for every `p : ℕ` with `1 ≤ p`,
   the quotient `(ℤ × ℤ) ⧸ {(p * x, p * y)}` has exact cardinality `p ^ 2`
   (matching `|E[p]| = p ^ 2`).

What is not formalized: Hilbert class fields, elliptic curve reduction modulo
primes above `p`, or Silverman's Lemma I.4.5.

Credit: @yhay81
-/

namespace OMA.S_mo_454748

theorem main : (∀ (A : Type) [AddCommGroup A] (L₁ L₂ : AddSubgroup A), L₁ ≤ L₂ → ∃ π : (A ⧸ L₁) →+ (A ⧸ L₂), Function.Surjective π ∧ (∀ x : A, π (QuotientAddGroup.mk x) = QuotientAddGroup.mk x) ∧ Nonempty (π.ker ≃+ (L₂ ⧸ L₁.addSubgroupOf L₂))) ∧ (∀ D a b c d : ℤ, (a ^ 2 + D * b ^ 2) * (c ^ 2 + D * d ^ 2) = (a * c - D * b * d) ^ 2 + D * (a * d + b * c) ^ 2 ∧ (a * a - D * b * (-b) = a ^ 2 + D * b ^ 2 ∧ a * (-b) + b * a = 0)) ∧ (∀ p : ℕ, 1 ≤ p → let pL : AddSubgroup (ℤ × ℤ) := { carrier := {q | (p : ℤ) ∣ q.1 ∧ (p : ℤ) ∣ q.2}, add_mem' := fun ha hb ↦ ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩, zero_mem' := ⟨dvd_zero _, dvd_zero _⟩, neg_mem' := fun ha ↦ ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩ }; Nat.card ((ℤ × ℤ) ⧸ pL) = p ^ 2) := by sorry

end OMA.S_mo_454748
