import Mathlib

/-!
# Algebraic formal completion of a vector bundle along its zero section (MO 260968)

Source: https://mathoverflow.net/questions/260968
Claim lives in: the answer ("Instead of trying to adapt Hartshorne's definition for formal
completion of noetherian schemes ... consider the symmetric algebra bundle Sym^•(N^*) -> Y of the
conormal bundle N^* -> Y and formally complete this bundle. The local sections of the completion
widehat{Sym^•(N^*)} are then given in local coordinates by f = sum_{l >= 0} f_{i_1...i_l}(y)
w^{i_1}...w^{i_l}, where y_1,...,y_l are some local coordinates on Y and w_1,...,w_m, m = codim(Y)
are the local coordinates on the fibres of N ... It is an exercise to show that in the algebraic
case widehat{Sym^•(N^*)} = O_{hat N} which is precisely Hartshorne's definition of formal
completion of a noetherian scheme.") and the question body asking whether the noetherian condition
is needed for the formal completion (epsilon, lim_<- O_N / I^n) along the zero section.

Conventions mapped to Mathlib:
- Over an arbitrary commutative ring `R : Type u` (with no noetherian hypothesis), a trivialized
  conormal bundle `N^*` of rank `m : ℕ` on `Spec R` is modeled by an `R`-module `M : Type u`
  equipped with a basis `b : Module.Basis (Fin m) R M`.
- The coordinate ring of the total space `N = Spec(Sym^•_R(M))` is `SymmetricAlgebra R M`.
- The vanishing ideal of the zero section `ε : Spec R ↪ Spec(Sym^•_R(M))` is
  `augIdeal R M := Ideal.span (Set.range (SymmetricAlgebra.ι R M))`, which equals the kernel of
  the zero-section evaluation map `SymmetricAlgebra.algebraMapInv`.
- Under `SymmetricAlgebra.equivMvPolynomial b : SymmetricAlgebra R M ≃ₐ[R] MvPolynomial (Fin m) R`,
  `augIdeal R M` corresponds to `coordIdeal R m := Ideal.span (Set.range MvPolynomial.X)`.
- The formal completion `O_{hat N}` is `AdicCompletion (augIdeal R M) (SymmetricAlgebra R M)`.
- The completed symmetric algebra bundle `widehat{Sym^•(N^*)}` is modeled both in fiber
  coordinates as `MvPowerSeries (Fin m) R` and intrinsically as the direct product of homogeneous
  components `∀ l : ℕ, MvPolynomial.homogeneousSubmodule (Fin m) R l` with Cauchy multiplication.

Statement:
For any universe `u`, any commutative ring `R : Type u` (not assumed noetherian), any `m : ℕ`, any
`R`-module `M : Type u`, and any basis `b : Module.Basis (Fin m) R M`:
1. `augIdeal R M = RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := M)).toRingHom`
   (the augmentation ideal is precisely the vanishing ideal of the zero section).
2. For every `n : ℕ`, `Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (augIdeal R M ^ n) = coordIdeal R m ^ n`,
   inducing an `R`-algebra equivalence
   `(SymmetricAlgebra R M ⧸ augIdeal R M ^ n) ≃ₐ[R] (MvPolynomial (Fin m) R ⧸ coordIdeal R m ^ n)`,
   and `p ∈ coordIdeal R m ^ n ↔ ∀ d ∈ p.support, n ≤ d.sum (fun _ k => k)`.
3. There exists an `R`-algebra isomorphism
   `ψ : AdicCompletion (augIdeal R M) (SymmetricAlgebra R M) ≃ₐ[R] MvPowerSeries (Fin m) R`
   mapping `AdicCompletion.of (augIdeal R M) (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M (b i))`
   to `MvPowerSeries.X i` and compatible with every truncation modulo `coordIdeal R m ^ n`.
4. There exists an `R`-linear isomorphism
   `γ : AdicCompletion (augIdeal R M) (SymmetricAlgebra R M) ≃ₗ[R] (∀ l : ℕ, MvPolynomial.homogeneousSubmodule (Fin m) R l)`
   identifying each element with its sequence of homogeneous degree-`l` components in `ψ` and
   satisfying the graded Cauchy product formula
   `(γ (x * y) l).1 = ∑ i ∈ Finset.range (l + 1), (γ x i).1 * (γ y (l - i)).1`.

What is not stated:
This proves the affine algebraic comparison `O_{hat N} ≃ widehat{Sym^•(N^*)}` (in coordinates and
as a graded product) for any commutative ring `R` without noetherian hypotheses. It does not treat
the complex-analytic topology, Stein compacts, or non-noetherian flatness theorems (EGA III) asked
about in the question and comments.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_260968

def augIdeal (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    Ideal (SymmetricAlgebra R M) :=
  Ideal.span (Set.range (SymmetricAlgebra.ι R M))

noncomputable def coordIdeal (R : Type u) [CommRing R] (m : ℕ) : Ideal (MvPolynomial (Fin m) R) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R))

theorem main : ∀ (R : Type u) [CommRing R] (m : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (b : Module.Basis (Fin m) R M), augIdeal R M = RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := M)).toRingHom ∧ (∀ n : ℕ, Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (augIdeal R M ^ n) = coordIdeal R m ^ n ∧ Nonempty ((SymmetricAlgebra R M ⧸ augIdeal R M ^ n) ≃ₐ[R] (MvPolynomial (Fin m) R ⧸ coordIdeal R m ^ n)) ∧ ∀ p : MvPolynomial (Fin m) R, p ∈ coordIdeal R m ^ n ↔ ∀ d ∈ p.support, n ≤ d.sum (fun _ k => k)) ∧ ∃ ψ : AdicCompletion (augIdeal R M) (SymmetricAlgebra R M) ≃ₐ[R] MvPowerSeries (Fin m) R, (∀ i : Fin m, ψ (AdicCompletion.of (augIdeal R M) (SymmetricAlgebra R M) (SymmetricAlgebra.ι R M (b i))) = MvPowerSeries.X i) ∧ (∀ (n : ℕ) (x : AdicCompletion (augIdeal R M) (SymmetricAlgebra R M)) (s : SymmetricAlgebra R M), AdicCompletion.evalₐ (augIdeal R M) n x = Ideal.Quotient.mk (augIdeal R M ^ n) s → MvPowerSeries.truncTotal n (ψ x) - SymmetricAlgebra.equivMvPolynomial b s ∈ coordIdeal R m ^ n) ∧ ∃ γ : AdicCompletion (augIdeal R M) (SymmetricAlgebra R M) ≃ₗ[R] (∀ l : ℕ, MvPolynomial.homogeneousSubmodule (Fin m) R l), (∀ x l d, MvPolynomial.coeff d (γ x l).1 = if d.sum (fun _ k => k) = l then MvPowerSeries.coeff d (ψ x) else 0) ∧ (∀ x y l, (γ (x * y) l).1 = ∑ i ∈ Finset.range (l + 1), (γ x i).1 * (γ y (l - i)).1) := by sorry

end OMA.S_mo_260968
