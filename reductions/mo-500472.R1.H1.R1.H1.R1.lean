import OMAReductions.R_mo_500472_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.R_mo_500472_R1_H1_R1_H1_R1

-- A curve has a plane model from a separating transcendence basis.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    (n m : ℕ) (r : Fin m → MvPolynomial (Fin n) F),
    let I := Ideal.span (Set.range (fun i ↦ (r i).map (algebraMap F (AlgebraicClosure F))))
    I.IsPrime → ¬ I.IsMaximal →
    ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure F) ⧸ I) ≤ 1 →
    ∃ f : F[X][X], f.Monic ∧ 0 < f.natDegree ∧
      Irreducible (f.map
        ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
          (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) ∧ (f.map (algebraMap F[X] (RatFunc F))).Separable ∧
      ∃ y : Fin n → AdjoinRoot (f.map (algebraMap F[X] (RatFunc F))), ∀ i, MvPolynomial.aeval y (r i) = 0

-- One denominator suffices for the coordinates of a generic point.
def H2 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X][X]), f.Monic →
    ∀ (n m : ℕ) (r : Fin m → MvPolynomial (Fin n) F),
    (∃ y : Fin n → AdjoinRoot (f.map (algebraMap F[X] (RatFunc F))), ∀ i, MvPolynomial.aeval y (r i) = 0) →
    ∃ d : F[X], d ≠ 0 ∧
      ∃ y : Fin n → Localization.Away (AdjoinRoot.of f d),
        ∀ i, MvPolynomial.aeval y (r i) = 0

-- A plane model of degree at least five has a solvable specialization.
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Algebra (RatFunc (ZMod p)) F],
    FiniteDimensional (RatFunc (ZMod p)) F →
    IsGalois (RatFunc (ZMod p)) F →
    Group.IsSolvable (F ≃ₐ[RatFunc (ZMod p)] F) →
    ∀ (f : F[X][X]) (d : F[X]), f.Monic → 4 < f.natDegree →
      Irreducible (f.map
        ((algebraMap (AlgebraicClosure F)[X] (RatFunc (AlgebraicClosure F))).comp
          (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))) → (f.map (algebraMap F[X] (RatFunc F))).Separable → d ≠ 0 →
      ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
        FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) ∧
        ∃ a z : E, Polynomial.aeval a d ≠ 0 ∧
          f.eval₂ (Polynomial.aeval a).toRingHom z = 0

-- Over an infinite field a separable specialization avoids any given divisor.
def H4 : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (f : F[X][X]) (d : F[X]),
    (f.map (algebraMap F[X] (RatFunc F))).Separable → d ≠ 0 →
    ∃ a : F, d.eval a ≠ 0 ∧ (f.map (Polynomial.evalRingHom a)).Separable

private theorem pointOfSpecialization {F E : Type} [Field F] [Field E] [Algebra F E]
    {f : F[X][X]} {d : F[X]} {n m : ℕ} {r : Fin m → MvPolynomial (Fin n) F}
    (y : Fin n → Localization.Away (AdjoinRoot.of f d))
    (hy : ∀ i, MvPolynomial.aeval y (r i) = 0)
    (a z : E) (hd : Polynomial.aeval a d ≠ 0)
    (hz : f.eval₂ (Polynomial.aeval a).toRingHom z = 0) :
    ∃ x : Fin n → E, ∀ i, MvPolynomial.aeval x (r i) = 0 := by
  let e := AdjoinRoot.liftAlgHom f (Polynomial.aeval a) z hz
  have hu : IsUnit (e (AdjoinRoot.of f d)) := by
    rw [show e (AdjoinRoot.of f d) = Polynomial.aeval a d from
      AdjoinRoot.liftAlgHom_of f (Polynomial.aeval a) z hz d]
    exact hd.isUnit
  let k : Localization.Away (AdjoinRoot.of f d) →ₐ[F] E :=
    IsLocalization.Away.liftAlgHom (AdjoinRoot.of f d) hu
  refine ⟨fun j ↦ k (y j), fun i ↦ ?_⟩
  rw [← MvPolynomial.comp_aeval_apply y k, hy, map_zero]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_500472_R1_H1_R1.H1 := by
  intro hPlane hClear hArithmetic hSpec p hp F hField hAlg hFin hGal hSol n m r
    I hPrime hMax hDim hLow
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : CharP F p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  obtain ⟨f, hf, hPos, hGeom, hSep, ht⟩ := hPlane p F n m r hPrime hMax hDim
  obtain ⟨d, hd, y, hy⟩ := hClear F f hf n m r ht
  by_cases hLarge : 4 < f.natDegree
  · obtain ⟨E, _, _, hFinE, hGalE, hSolE, a, z, ha, hz⟩ :=
      hArithmetic p F hFin hGal hSol f d hf hLarge hGeom hSep hd
    exact ⟨E, inferInstance, inferInstance, hFinE, hGalE, hSolE,
      pointOfSpecialization y hy a z ha hz⟩
  · exfalso
    have : Infinite (RatFunc (ZMod p)) :=
      Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
    have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
    obtain ⟨a, ha, hsep⟩ := hSpec F f d hSep hd
    let q := f.map (Polynomial.evalRingHom a)
    have hDeg : q.natDegree = f.natDegree := hf.natDegree_map _
    apply hLow
    refine ⟨q, hsep, hDeg.symm ▸ hPos, hDeg.symm ▸ Nat.le_of_not_gt hLarge,
      fun E _ _ z hz ↦ ?_⟩
    let a' := algebraMap F E a
    have hRing : (Polynomial.aeval a').toRingHom =
        (algebraMap F E).comp (Polynomial.evalRingHom a) := by
      apply RingHom.ext
      intro b
      exact Polynomial.eval₂_at_apply (algebraMap F E) a
    refine pointOfSpecialization y hy a' z ?_ ?_
    · change (Polynomial.aeval a').toRingHom d ≠ 0
      rw [hRing, RingHom.comp_apply, Polynomial.coe_evalRingHom]
      exact fun h ↦ ha ((algebraMap F E).injective (h.trans (map_zero _).symm))
    · rwa [hRing, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]

end OMA.R_mo_500472_R1_H1_R1_H1_R1
