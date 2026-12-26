import Mathlib

/-!
# Logification universal property and pointed vs unpointed pre-log structures

Source: https://mathoverflow.net/questions/402828
Credit: @Kay0k1

A (multiplicative) pre-log structure on a commutative ring R is a commutative monoid M equipped
with a monoid homomorphism alpha : M ->* R; it is a log structure if alpha restricts to a
bijection from alpha^(-1)(R^x) onto R^x. Connes-Consani F_1-geometry uses pointed commutative
monoids (CommMonoidWithZero), raising the question of how unpointed and pointed log structures
relate.

We prove:
1. Logification exists and is a left adjoint: for every commutative ring R and every pre-log
   structure alpha : M ->* R, there is a log structure alpha^a : M^a ->* R and a monoid
   homomorphism iota : M ->* M^a with alpha^a.comp iota = alpha such that for every log
   structure beta : N ->* R and every monoid homomorphism f : M ->* N with beta.comp f = alpha,
   there is a unique monoid homomorphism g : M^a ->* N satisfying beta.comp g = alpha^a and
   g.comp iota = f.
2. Pointed vs unpointed comparison: extending any pre-log structure alpha : M ->* R to a pointed
   monoid homomorphism alpha_0 : WithZero M ->*0 R (sending 0 to 0) on any nontrivial
   commutative ring R never adds 0 to the unit preimage, and the coercion M -> WithZero M
   induces a bijection between {m : M // IsUnit (alpha m)} and {x : WithZero M // IsUnit (alpha_0 x)}.

Scope: exact algebraic universal property of logification on stalks/rings and pointed-vs-unpointed
unit-preimage equivalence on nontrivial rings. Does not develop log smoothness, log differentials,
or the sheaf-theoretic comparison of M-schemes and M_0-schemes.
-/

namespace OMA.S_mo_402828

def IsLogStructure {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : Prop :=
  ∀ r : Rˣ, ∃! m : M, α m = (r : R)

theorem main :
    -- (1) Universal property of logification M -> M^a on any commutative ring R
    (∀ (R M : Type) [CommRing R] [CommMonoid M] (α : M →* R),
      ∃ (Ma : Type) (_ : CommMonoid Ma) (αa : Ma →* R) (ι : M →* Ma),
        IsLogStructure αa ∧
        αa.comp ι = α ∧
        ∀ (N : Type) [CommMonoid N] (β : N →* R),
          IsLogStructure β →
          ∀ (f : M →* N), β.comp f = α →
            ∃! (g : Ma →* N), β.comp g = αa ∧ g.comp ι = f) ∧
    -- (2) Adjoining an absorbing zero on a nontrivial ring preserves the unit preimage
    (∀ (R M : Type) [CommRing R] [Nontrivial R] [CommMonoid M] (α : M →* R),
      let α₀ : WithZero M →*₀ R := WithZero.lift' α
      ¬ IsUnit (α₀ 0) ∧
      Function.Bijective
        (fun u : {m : M // IsUnit (α m)} =>
          (⟨(u.1 : WithZero M), by simpa [α₀] using u.2⟩ :
            {x : WithZero M // IsUnit (α₀ x)}))) := by
  sorry

end OMA.S_mo_402828
