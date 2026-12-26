import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1 of step
-- Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1
-- Credit: @bigdegenenergy

/-!
# Splitting the AGP reservoir into group combinatorics and prime production

The parent step asks for a prime reservoir P with a common multiple M of the
values p - 1, a product-one threshold n, and a binomial ratio. In Section 4 of
Alford, Granville and Pomerance (Annals of Math. 139, 1994) the modulus is
M = k * L with k coprime to L. Every reservoir prime is one modulo k, and
the threshold n comes from the bound of van Emde Boas and Kruyswijk in the
unit group of ZMod L.

* `H1` is that group bound, stated for natural numbers coprime to L: any
  family of more than that many such numbers has a nonempty subfamily
  with product one modulo L. Here the threshold is the floor of
  `m * (1 + log (phi L / m))` with m the exponent of the unit group.
  (AGP Theorem 1.1; van Emde Boas and Kruyswijk 1969; Meshulam 1990.)
* `H2` is the analytic prime production of AGP Section 4, with the
  threshold fixed to that threshold.

The proof combines the two with the Chinese remainder theorem: a product of
primes that are one modulo k is one modulo k, and it is one modulo L by `H1`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Davenport bound of van Emde Boas and Kruyswijk in the units modulo `L`. -/
def H1 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ), (∀ p ∈ S, Nat.Coprime p L) → (⌊((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
      (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ)))⌋₊) < S.card →
    ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD L]

/-- AGP Section 4 prime production with modulus `k * L` and the threshold of `H1`. -/
def H2 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ (k L b t : ℕ) (P : Finset ℕ),
    Nat.Coprime k L ∧ 0 < b ∧ (⌊((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
      (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ)))⌋₊) + 2 ≤ t ∧ t ≤ P.card ∧ ((b^t : ℕ) : ℝ) ≤ X ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p - 1 ∣ k * L ∧ p ≡ 1 [MOD k] ∧ Nat.Coprime p L) ∧
    X^(2/7 : ℝ) * (P.card.choose (⌊((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
      (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ)))⌋₊) : ℝ) < (P.card.choose t : ℝ)

private lemma prod_one_mod {I : Finset ℕ} {k : ℕ} (h : ∀ p ∈ I, p ≡ 1 [MOD k]) :
    (∏ p ∈ I, p) ≡ 1 [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
  refine Finset.prod_eq_one (fun p hp => ?_)
  have := (ZMod.natCast_eq_natCast_iff p 1 k).mpr (h p hp)
  simpa using this

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1.H1 := by
  intro dav source
  filter_upwards [source] with X hx
  obtain ⟨k, L, b, t, P, cop, hb, ht, hP, cap, pr, ratio⟩ := hx
  refine ⟨k * L, b, _, t, P, hb, ht, hP, cap,
    fun p hp => ⟨(pr p hp).1, (pr p hp).2.1, (pr p hp).2.2.1⟩, ?_, ratio⟩
  intro S hS hc
  obtain ⟨I, hI, ne, one⟩ := dav L S (fun p hp => (pr p (hS hp)).2.2.2.2) hc
  refine ⟨I, hI, ne, ?_⟩
  have modk : (∏ p ∈ I, p) ≡ 1 [MOD k] :=
    prod_one_mod (fun p hp => (pr p (hS (hI hp))).2.2.2.1)
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨modk, one⟩

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1
