import Mathlib

/-!
# MathOverflow 141086: Gabber-Ramero Ideal vs. Different Ideal for Finite Flat LCI Morphisms

For a commutative ring `A`, `F = A[X_0, ..., X_{n-1}]`, and a presentation `B = F / J` of a
finite flat local complete intersection (lci) morphism `Spec B -> Spec A` (so the cotangent
complex `L_{B/A}` is quasi-isomorphic to `[J/J^2 -> B ⊗_F Ω^1_{F/A}]` with `J/J^2` locally free
of rank `n` over `B`), Gabber and Ramero define the ideal
`H_{B/A} = Ann_F Ext^1_B(L_{B/A}, J/J^2)` (where `Ext^1_B(L_{B/A}, J/J^2)` is canonically
`End_B(J/J^2) / ∂^* Hom_B(B ⊗_F Ω^1_{F/A}, J/J^2)`), whose image in `B` is `H̄_{B/A}`.

This statement establishes the exact comparison between `H_{B/A}` (and its image `H̄_{B/A}` in `B`)
and both standard interpretations of the different ideal `δ_{B/A}` supporting `Ω^1_{B/A}`: the
Kähler different (0-th Fitting ideal `Fitt_0(Ω^1_{B/A})`, formalized as `kaehlerDifferent`) and
the scheme-theoretic annihilator `Ann_B(Ω^1_{B/A})` (formalized as `omegaAnnIdeal`):

1. **Universal comparison**: whenever `J/J^2` is locally free of rank `n` over `B`,
   `J ≤ H_{B/A}`, `π(H_{B/A}) = H̄_{B/A}`,
   `Fitt_0(Ω^1_{B/A}) ≤ H̄_{B/A}`, `(H̄_{B/A})^n ≤ Fitt_0(Ω^1_{B/A})`,
   `Fitt_0(Ω^1_{B/A}) ≤ Ann_B(Ω^1_{B/A})`, `(Ann_B(Ω^1_{B/A}))^n ≤ Fitt_0(Ω^1_{B/A})`,
   all three ideals have the same radical (hence identical topological support in `Spec B`),
   and for `n = 1` all three ideals coincide.
2. **Regular-different equality**: whenever `Fitt_0(Ω^1_{B/A})` has trivial annihilator in `B`
   (e.g., when `B` is generically étale over `A` and `A`-torsion-free),
   `H̄_{B/A} = Ann_B(Ω^1_{B/A})`.
3. **Sharpness (strict inclusion `Fitt_0 < H̄ = Ann`)**: there exists a finite free rank-4 global
   complete intersection (`n = 2`) with regular Kähler different for which
   `Fitt_0(Ω^1_{B/A}) < H̄_{B/A} = Ann_B(Ω^1_{B/A})`.
4. **Sharpness (`Ann ≰ H̄`)**: there exists a finite free rank-4 global complete intersection
   (`n = 2`) for which `Ann_B(Ω^1_{B/A}) ≰ H̄_{B/A}`.
5. **Sharpness (`H̄ ≰ Ann`)**: there exists a finite free rank-4 global complete intersection
   (`n = 2`) for which `H̄_{B/A} ≰ Ann_B(Ω^1_{B/A})`.
-/

namespace OMA.S_mo_141086

noncomputable abbrev quotExtension (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    Algebra.Extension A (MvPolynomial (Fin n) A ⧸ J) :=
  Algebra.Extension.mk (MvPolynomial (Fin n) A)
    (Function.surjInv Ideal.Quotient.mk_surjective)
    (Function.surjInv_eq Ideal.Quotient.mk_surjective)

abbrev Ext1Cotangent (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) : Type :=
  ((quotExtension A n J).Cotangent →ₗ[MvPolynomial (Fin n) A ⧸ J]
      (quotExtension A n J).Cotangent) ⧸
    LinearMap.range
      (LinearMap.lcomp (MvPolynomial (Fin n) A ⧸ J)
        (quotExtension A n J).Cotangent (quotExtension A n J).cotangentComplex)

noncomputable def gabberRameroIdealB (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    Ideal (MvPolynomial (Fin n) A ⧸ J) :=
  Module.annihilator (MvPolynomial (Fin n) A ⧸ J) (Ext1Cotangent A n J)

noncomputable def gabberRameroIdealF (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    Ideal (MvPolynomial (Fin n) A) :=
  (gabberRameroIdealB A n J).comap (Ideal.Quotient.mk J)

noncomputable def omegaAnnIdeal (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    Ideal (MvPolynomial (Fin n) A ⧸ J) :=
  Module.annihilator (MvPolynomial (Fin n) A ⧸ J)
    (KaehlerDifferential A (MvPolynomial (Fin n) A ⧸ J))

noncomputable def mvPolyCoordFB (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    KaehlerDifferential A (MvPolynomial (Fin n) A) →ₗ[MvPolynomial (Fin n) A]
      (Fin n → MvPolynomial (Fin n) A ⧸ J) :=
  (LinearMap.compLeft
      (Algebra.linearMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ J))
      (Fin n)).comp
    ((Finsupp.linearEquivFunOnFinite (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A) (Fin n)).toLinearMap.comp
      (KaehlerDifferential.mvPolynomialBasis A (Fin n)).repr.toLinearMap)

noncomputable def cotangentSpaceCoordFun (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    (quotExtension A n J).CotangentSpace →ₗ[MvPolynomial (Fin n) A ⧸ J]
      (Fin n → MvPolynomial (Fin n) A ⧸ J) :=
  LinearMap.liftBaseChange (MvPolynomial (Fin n) A ⧸ J) (mvPolyCoordFB A n J)

noncomputable def kaehlerDifferent (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    Ideal (MvPolynomial (Fin n) A ⧸ J) :=
  Ideal.span {d : MvPolynomial (Fin n) A ⧸ J |
    ∃ v : Fin n → (quotExtension A n J).Cotangent,
      d = (Matrix.of fun i j =>
        cotangentSpaceCoordFun A n J
          ((quotExtension A n J).cotangentComplex (v j)) i).det}

def IsLocallyFreeRank (B : Type) [CommRing B] (n : ℕ) (M : Type)
    [AddCommGroup M] [Module B M] : Prop :=
  ∃ s : Finset B, Ideal.span (s : Set B) = ⊤ ∧
    ∀ g ∈ s, Nonempty
      (LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
        (Fin n → Localization.Away g))

def IsGlobalCompleteIntersection (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) : Prop :=
  ∃ f : Fin n → MvPolynomial (Fin n) A,
    J = Ideal.span (Set.range f) ∧
    ∀ i : Fin n, ∀ x : MvPolynomial (Fin n) A,
      x * f i ∈ Ideal.span {f j | j < i} →
      x ∈ Ideal.span {f j | j < i}

def IsFiniteFlatGlobalLCI (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) : Prop :=
  Module.Finite A (MvPolynomial (Fin n) A ⧸ J) ∧
  Module.Flat A (MvPolynomial (Fin n) A ⧸ J) ∧
  IsGlobalCompleteIntersection A n J ∧
  IsLocallyFreeRank (MvPolynomial (Fin n) A ⧸ J) n (quotExtension A n J).Cotangent


theorem main :
    (∀ (A : Type) [CommRing A] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) A)),
      IsLocallyFreeRank (MvPolynomial (Fin n) A ⧸ J) n (quotExtension A n J).Cotangent →
      (J ≤ gabberRameroIdealF A n J ∧
        Ideal.map (Ideal.Quotient.mk J) (gabberRameroIdealF A n J) =
          gabberRameroIdealB A n J) ∧
      kaehlerDifferent A n J ≤ gabberRameroIdealB A n J ∧
      (gabberRameroIdealB A n J) ^ n ≤ kaehlerDifferent A n J ∧
      kaehlerDifferent A n J ≤ omegaAnnIdeal A n J ∧
      (omegaAnnIdeal A n J) ^ n ≤ kaehlerDifferent A n J ∧
      (gabberRameroIdealB A n J).radical = (omegaAnnIdeal A n J).radical ∧
      (gabberRameroIdealB A n J).radical = (kaehlerDifferent A n J).radical ∧
      (n = 1 →
        gabberRameroIdealB A n J = omegaAnnIdeal A n J ∧
        omegaAnnIdeal A n J = kaehlerDifferent A n J)) ∧
    (∀ (A : Type) [CommRing A] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) A)),
      IsLocallyFreeRank (MvPolynomial (Fin n) A ⧸ J) n (quotExtension A n J).Cotangent →
      (∀ x : MvPolynomial (Fin n) A ⧸ J,
        (∀ d ∈ kaehlerDifferent A n J, d * x = 0) → x = 0) →
      gabberRameroIdealB A n J = omegaAnnIdeal A n J) ∧
    (∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      (∀ x : MvPolynomial (Fin 2) A ⧸ J,
        (∀ d ∈ kaehlerDifferent A 2 J, d * x = 0) → x = 0) ∧
      gabberRameroIdealB A 2 J = omegaAnnIdeal A 2 J ∧
      kaehlerDifferent A 2 J < gabberRameroIdealB A 2 J) ∧
    (∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      ¬ (omegaAnnIdeal A 2 J ≤ gabberRameroIdealB A 2 J)) ∧
    (∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      ¬ (gabberRameroIdealB A 2 J ≤ omegaAnnIdeal A 2 J)) := by
  sorry

end OMA.S_mo_141086
