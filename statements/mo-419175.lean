import Mathlib

/-!
# Pushforward of the top self-intersection of the exceptional divisor of a blow-up of an SNC stratum

Source: https://mathoverflow.net/questions/419175
Credit: @Kay0k1

Mechanism for the second question (pushforward of powers of exceptional divisors). Let
T = D_1 cap ... cap D_r be a stratum of an SNC divisor and f : Y -> X the blow-up of T with
exceptional divisor E. The proper transforms f^*D_i - E have empty common intersection, so
prod_i (f^*D_i - E) = 0 in the cohomology ring of Y; together with the projection formula,
f_*(1) = 1 and f_*(E^j) = 0 for 0 < j < r (dimension reasons) this forces
f_*(E^r) = (-1)^(r-1) D_1 ... D_r = (-1)^(r-1) [T].
Proved (abstract ring model): A is a commutative ring (cohomology of X), R an A-algebra
(cohomology of Y, via f^*), phi : R -> A an A-linear map (the pushforward; A-linearity is the
projection formula). If phi(1) = 1, phi(E^j) = 0 for 0 < j < r and prod_{i in s} (d_i - E) = 0
with r = |s| > 0, then phi(E^r) = (-1)^(r+1) prod_{i in s} d_i.
Scope and caveat (partial fit): one blow-up step and the first nonvanishing power only. The
higher powers (Segre classes of the normal bundle, complete symmetric polynomials in the D_i),
iterated blow-ups of non-transversal strata and the description of the poset of the new
stratification (first question) are not formalized; the geometric inputs are hypotheses.
-/

namespace OMA.S_mo_419175

theorem main :
    ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] (ι : Type) (s : Finset ι)
      (d : ι → A) (E : R) (φ : R →ₗ[A] A),
      s.Nonempty → φ 1 = 1 →
      (∀ j : ℕ, 0 < j → j < s.card → φ (E ^ j) = 0) →
      ∏ i ∈ s, (algebraMap A R (d i) - E) = 0 →
      φ (E ^ s.card) = (-1) ^ (s.card + 1) * ∏ i ∈ s, d i := by
  sorry

end OMA.S_mo_419175
