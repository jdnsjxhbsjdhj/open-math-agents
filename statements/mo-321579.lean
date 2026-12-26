import Mathlib

/- Algebraic core of Harris-Taylor Lemma II.2.4 on partial images of Drinfeld level structures. Given a finite abelian group A, a subgroup M, a commutative ring R, and a map alpha : A -> R modeling evaluation of a 1-dimensional group scheme parameter, the partial Drinfeld divisor f_M = prod_{a in M} (X - alpha(a)) divides f_A = prod_{a in A} (X - alpha(a)), satisfies the coset factorization f_A = prod_{c in A/M} prod_{m in M} (X - alpha(c+m)), is shift-invariant under alpha(m) when alpha is additive, and vanishes modulo a jointly injective family of residue maps (density principle). Caveat: this formalizes the polynomial divisor, shift-invariance, and density-vanishing core, without the full scheme-theoretic construction of p-divisible groups or finite flat group schemes. -/
namespace OMA.S_mo_321579

open Polynomial Finset

noncomputable def drinfeldDivisor {A R : Type*} [CommRing R] (s : Finset A) (alpha : A → R) : R[X] :=
  ∏ a ∈ s, (X - C (alpha a))

theorem main : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (M : AddSubgroup A) [DecidablePred (· ∈ M)]
    (R : Type) [CommRing R] [Nontrivial R]
    (alpha : A → R),
    let sM : Finset A := Finset.univ.filter (· ∈ M)
    drinfeldDivisor sM alpha ∣ drinfeldDivisor Finset.univ alpha
    ∧ (drinfeldDivisor sM alpha).Monic
    ∧ (drinfeldDivisor sM alpha).natDegree = sM.card
    ∧ ((∀ x y, alpha (x + y) = alpha x + alpha y) →
        ∀ m ∈ M, (drinfeldDivisor sM alpha).comp (X + C (alpha m)) = drinfeldDivisor sM alpha)
    ∧ (∀ (S : Type) (K : S → Type) [∀ s, CommRing (K s)]
        (phi : ∀ s, R →+* K s),
        (∀ r : R, (∀ s, phi s r = 0) → r = 0) →
        ∀ P : R[X], (∀ s, P.map (phi s) = 0) → P = 0) := by
  sorry

end OMA.S_mo_321579
