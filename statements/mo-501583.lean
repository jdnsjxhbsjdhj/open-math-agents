import Mathlib

/- Formal-group isomorphism criterion and split-prime localization unit lemma underlying
ramification of CM elliptic curve isogenies [p_1] : hat(E) -> hat(E^{p_1}) at a place v
above bar(p_1).
1. Split-prime localization unit criterion: in any commutative ring R with prime ideal P,
   any element p1 not in P becomes a unit in Localization.AtPrime P; in particular, if
   IsCoprime p1 p2 and p2 in P, then p1 is a unit in Localization.AtPrime P; and in ideal
   form, if I sup J = top and J <= P, then I contains an element becoming a unit in
   Localization.AtPrime P.
2. Formal power series composition psComp f g(X) = sum_k (coeff k f) * g(X)^k over any
   commutative ring R: proves constantCoeff (psComp f g) = constantCoeff f and the chain
   rule coeff 1 (psComp f g) = coeff 1 f * coeff 1 g when constantCoeff g = 0.
3. Compositional right-inverse theorem (Silverman IV.2.3): over any commutative ring R,
   if f in PowerSeries R has constantCoeff f = 0 and IsUnit (coeff 1 f), then there exists
   g in PowerSeries R with constantCoeff g = 0, IsUnit (coeff 1 g), and psComp f g = X.
Scope note: this formalizes the split-prime localization unit mechanism and the formal
power series inverse criterion for formal-group isomorphisms, not the construction of
the CM isogeny [p_1] or the ramification analysis of H_F(Q, E[p_1])/H_F. -/
namespace OMA.S_mo_501583

/-- Formal power series composition f(g(X)) defined coefficientwise for g with zero
constant term: the coefficient of X^n is sum_{k <= n} (coeff k f) * (coeff n (g^k)). -/
noncomputable def psComp {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k)

theorem main :
    (∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] (p1 p2 : R),
      IsCoprime p1 p2 → p2 ∈ P →
      p1 ∉ P ∧ IsUnit (algebraMap R (Localization.AtPrime P) p1)) ∧
    (∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] (I J : Ideal R),
      I ⊔ J = ⊤ → J ≤ P →
      ∃ a ∈ I, IsUnit (algebraMap R (Localization.AtPrime P) a)) ∧
    (∀ (R : Type*) [CommRing R] (f g : PowerSeries R),
      PowerSeries.constantCoeff g = 0 →
      PowerSeries.constantCoeff (psComp f g) = PowerSeries.constantCoeff f ∧
      PowerSeries.coeff 1 (psComp f g) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 g) ∧
    (∀ (R : Type*) [CommRing R] (f : PowerSeries R),
      PowerSeries.constantCoeff f = 0 →
      IsUnit (PowerSeries.coeff 1 f) →
      ∃ g : PowerSeries R,
        PowerSeries.constantCoeff g = 0 ∧
        IsUnit (PowerSeries.coeff 1 g) ∧
        psComp f g = PowerSeries.X) := by
  sorry

end OMA.S_mo_501583
