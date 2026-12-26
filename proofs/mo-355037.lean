import OMAStatements.S_mo_355037
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open CategoryTheory AlgebraicGeometry

namespace MO355037Proof

open OMA.S_mo_355037 MvPolynomial

/-! ### Module 1: Counterexample `(X0, S0)` -/

abbrev Poly3 : Type := MvPolynomial (Fin 3) ℂ

noncomputable def fPoly : Poly3 :=
  MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ^ 3

noncomputable abbrev fIdeal : Ideal Poly3 := Ideal.span {fPoly}

abbrev SurfRing : Type := Poly3 ⧸ fIdeal

private lemma not_sq_cusp_cube :
    ∀ r : MvPolynomial (Fin 2) ℂ,
      r ^ 2 ≠ (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3) ^ 3 := by
  intro r hr
  let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![0, Polynomial.X]
  have h1 := congr_arg ev hr
  have h2 : ev ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3) ^ 3) = -(Polynomial.X ^ 9) := by
    simp [ev]
    ring
  rw [map_pow, h2] at h1
  have hdeg := congr_arg Polynomial.natDegree h1
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow] at hdeg
  omega

private lemma irreducible_fPoly : Irreducible fPoly := by
  let e := MvPolynomial.finSuccEquiv ℂ 2
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  set g : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3
  have he : e.toMulEquiv fPoly = Polynomial.X ^ 2 - Polynomial.C (g ^ 3) := by
    change e fPoly = _
    have h0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have h1 : e (MvPolynomial.X (Fin.succ (0 : Fin 2))) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ
    have h2 : e (MvPolynomial.X (Fin.succ (1 : Fin 2))) = Polynomial.C (MvPolynomial.X 1) :=
      MvPolynomial.finSuccEquiv_X_succ
    have hf : fPoly = MvPolynomial.X 0 ^ 2 -
        (MvPolynomial.X (Fin.succ (0 : Fin 2)) ^ 2 -
          MvPolynomial.X (Fin.succ (1 : Fin 2)) ^ 3) ^ 3 := rfl
    rw [hf]
    simp only [map_sub, map_pow, h0, h1, h2, g]
  rw [he]
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (g ^ 3) :
      Polynomial (MvPolynomial (Fin 2) ℂ)).Monic := by
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (g ^ 3) :
      Polynomial (MvPolynomial (Fin 2) ℂ)).natDegree = 2 := by
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.natDegree_X_pow_add_C
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab
      exact hmonic.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab
      exact hmonic.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab]
      exact hmonic.leadingCoeff
    by_cases hda : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
      have hlc' : a.coeff 0 * b.leadingCoeff = 1 := by
        rw [← hda]
        exact hlc
      exact (IsUnit.of_mul_eq_one b.leadingCoeff hlc').map Polynomial.C
    · by_cases hdb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
        have hlc' : a.leadingCoeff * b.coeff 0 = 1 := by
          rw [← hdb]
          exact hlc
        exact (IsUnit.of_mul_eq_one_right a.leadingCoeff hlc').map Polynomial.C
      · exfalso
        have hda1 : a.natDegree = 1 := by omega
        have hdb1 : b.natDegree = 1 := by omega
        set la := a.leadingCoeff
        set ca := a.coeff 0
        set lb := b.leadingCoeff
        set cb := b.coeff 0
        have ha_eq : a = Polynomial.C la * Polynomial.X + Polynomial.C ca := by
          ext n
          match n with
          | 0 => simp [ca]
          | 1 => simp [la, Polynomial.leadingCoeff, hda1]
          | n + 2 =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
        have hb_eq : b = Polynomial.C lb * Polynomial.X + Polynomial.C cb := by
          ext n
          match n with
          | 0 => simp [cb]
          | 1 => simp [lb, Polynomial.leadingCoeff, hdb1]
          | n + 2 =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n + 2)]
        have hprod_eq : a * b =
            Polynomial.C (la * lb) * Polynomial.X ^ 2 +
            Polynomial.C (la * cb + ca * lb) * Polynomial.X +
            Polynomial.C (ca * cb) := by
          rw [ha_eq, hb_eq]
          simp only [map_add, map_mul]
          ring
        rw [hprod_eq] at hab
        have hc1 := congr_arg (fun p => Polynomial.coeff p 1) hab
        have hc0 := congr_arg (fun p => Polynomial.coeff p 0) hab
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc1 hc0
        norm_num at hc1 hc0
        have hsum0 : ca * lb + la * cb = 0 := by linear_combination -hc1
        have hprod0 : ca * cb = -(g ^ 3) := by linear_combination -hc0
        have hmul : (ca * lb) ^ 2 = g ^ 3 := by
          calc (ca * lb) ^ 2 = (ca * lb) * (ca * lb) := sq _
            _ = (ca * lb) * (-(la * cb)) := by rw [eq_neg_of_add_eq_zero_left hsum0]
            _ = -((la * lb) * (ca * cb)) := by ring
            _ = -(1 * (-(g ^ 3))) := by rw [hlc, hprod0]
            _ = g ^ 3 := by ring
        exact not_sq_cusp_cube (ca * lb) hmul

private lemma prime_fPoly : Prime fPoly :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_fPoly

private lemma isPrime_fIdeal : fIdeal.IsPrime := by
  rw [Ideal.span_singleton_prime prime_fPoly.ne_zero]
  exact prime_fPoly

instance : IsDomain SurfRing :=
  (Ideal.Quotient.isDomain_iff_prime fIdeal).mpr isPrime_fIdeal

noncomputable abbrev X0 : Scheme.{0} := Spec (CommRingCat.of Poly3)
noncomputable def sX0 : X0 ⟶ SpecC := Spec.map (CommRingCat.ofHom MvPolynomial.C)
noncomputable abbrev S0 : Scheme.{0} := Spec (CommRingCat.of SurfRing)
noncomputable def iS0 : S0 ⟶ X0 := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk fIdeal))

instance : IsClosedImmersion iS0 :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private lemma isStandardSmooth_poly3 :
    Algebra.IsStandardSmoothOfRelativeDimension 3 ℂ Poly3 := by
  let P0 : Algebra.PreSubmersivePresentation ℂ (Poly3 ⧸ Ideal.span (Set.range (PEmpty.elim :
      PEmpty.{1} → Poly3))) (Fin 3) PEmpty.{1} :=
    Algebra.PreSubmersivePresentation.naive PEmpty.elim (fun x => x.elim)
  have hjac : IsUnit P0.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one
  let P1 : Algebra.SubmersivePresentation ℂ _ (Fin 3) PEmpty.{1} := ⟨P0, hjac⟩
  have hspan : Ideal.span (Set.range (PEmpty.elim : PEmpty.{1} → Poly3)) = ⊥ := by
    simp
  let e : (Poly3 ⧸ Ideal.span (Set.range (PEmpty.elim : PEmpty.{1} → Poly3))) ≃ₐ[ℂ] Poly3 :=
    (Ideal.quotientEquivAlgOfEq ℂ hspan).trans
      (AlgEquiv.ofRingEquiv (f := RingEquiv.quotientBot Poly3) (fun _ => rfl))
  let P : Algebra.SubmersivePresentation ℂ Poly3 (Fin 3) PEmpty.{1} := P1.ofAlgEquiv e
  refine P.isStandardSmoothOfRelativeDimension ?_
  simp [Algebra.Presentation.dimension]

private lemma smooth3_sX0 : SmoothOfRelativeDimension 3 sX0 := by
  dsimp only [sX0, X0, SpecC]
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 3) (R := ℂ) (S := Poly3)).mpr
      isStandardSmooth_poly3)

noncomputable def xSurf : SurfRing := Ideal.Quotient.mk fIdeal (MvPolynomial.X 0)

private lemma xSurf_ne_zero : xSurf ≠ 0 := by
  intro h
  have hmem : MvPolynomial.X 0 ∈ fIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  let ev : Poly3 →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 0, 0]
  have h1 := congr_arg ev hq
  have hf : ev fPoly = Polynomial.X ^ 2 := by
    simp [ev, fPoly]
  rw [map_mul, hf] at h1
  have hX : ev (MvPolynomial.X 0) = Polynomial.X := by simp [ev]
  rw [hX] at h1
  have hc1 := congr_arg (fun p => Polynomial.coeff p 1) h1
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow_mul'] at hc1

private noncomputable def rel4 : Fin 2 → MvPolynomial (Fin 4) ℂ
  | 0 => MvPolynomial.rename Fin.castSucc fPoly
  | 1 => MvPolynomial.X 0 * MvPolynomial.X 3 - 1

private noncomputable def locXEquiv :
    (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) ≃ₐ[ℂ]
      Localization.Away xSurf := by
  let toLoc : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Localization.Away xSurf :=
    MvPolynomial.aeval ![
      algebraMap SurfRing _ (Ideal.Quotient.mk fIdeal (MvPolynomial.X 0)),
      algebraMap SurfRing _ (Ideal.Quotient.mk fIdeal (MvPolynomial.X 1)),
      algebraMap SurfRing _ (Ideal.Quotient.mk fIdeal (MvPolynomial.X 2)),
      IsLocalization.Away.invSelf xSurf]
  have hker : Ideal.span (Set.range rel4) ≤ RingHom.ker toLoc.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change toLoc (MvPolynomial.rename Fin.castSucc fPoly) = 0
      have hcomp : toLoc.comp (MvPolynomial.rename Fin.castSucc) =
          (IsScalarTower.toAlgHom ℂ SurfRing (Localization.Away xSurf)).comp
            (Ideal.Quotient.mkₐ ℂ fIdeal) := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j <;> simp [toLoc, IsScalarTower.toAlgHom]
      have := AlgHom.congr_fun hcomp fPoly
      simpa [AlgHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
        using this
    · change toLoc (MvPolynomial.X 0 * MvPolynomial.X 3 - 1) = 0
      simp only [map_sub, map_mul, map_one, toLoc, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_three]
      change algebraMap SurfRing (Localization.Away xSurf) xSurf *
        IsLocalization.Away.invSelf xSurf - 1 = 0
      rw [IsLocalization.Away.mul_invSelf, sub_self]
  let fwd : (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) →ₐ[ℂ]
      Localization.Away xSurf :=
    Ideal.Quotient.liftₐ _ toLoc fun a ha => hker ha
  let polyToQuot : Poly3 →ₐ[ℂ] (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) :=
    (Ideal.Quotient.mkₐ ℂ _).comp (MvPolynomial.rename Fin.castSucc)
  have hf0 : ∀ a ∈ fIdeal, polyToQuot a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    simp only [polyToQuot, AlgHom.comp_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk]
    have h0 : Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (rel4 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
    change Ideal.Quotient.mk _ (rel4 0) * _ = 0
    rw [h0, zero_mul]
  let surfToQuot : SurfRing →ₐ[ℂ] (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) :=
    Ideal.Quotient.liftₐ fIdeal polyToQuot hf0
  have hrel1 : Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X 0) *
      Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X 3) = 1 := by
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (rel4 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
    rw [← map_mul]
    exact sub_eq_zero.mp (by simpa [rel4] using h1)
  have hsurfX0 : surfToQuot xSurf =
      Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X 0) := by
    change Ideal.Quotient.mk (Ideal.span (Set.range rel4))
      (MvPolynomial.rename Fin.castSucc (MvPolynomial.X 0)) = _
    simp [MvPolynomial.rename_X]
  have hxUnit : IsUnit (surfToQuot xSurf) := by
    rw [hsurfX0]
    exact IsUnit.of_mul_eq_one _ hrel1
  have hpow : ∀ y : Submonoid.powers xSurf, IsUnit (surfToQuot y.1) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hxUnit.pow n
  let bwd : Localization.Away xSurf →ₐ[ℂ]
      (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers xSurf) hpow
  have hbwd_eq : ∀ s : SurfRing, bwd (algebraMap SurfRing (Localization.Away xSurf) s) =
      surfToQuot s := fun s => IsLocalization.lift_eq _ s
  have hfwd_mk : ∀ p : MvPolynomial (Fin 4) ℂ,
      fwd (Ideal.Quotient.mk (Ideal.span (Set.range rel4)) p) = toLoc p := fun _ => rfl
  have hsurf_mk : ∀ p : Poly3,
      surfToQuot (Ideal.Quotient.mk fIdeal p) =
        Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.rename Fin.castSucc p) :=
    fun _ => rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers xSurf)
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    change fwd (bwd (algebraMap SurfRing (Localization.Away xSurf)
      (Ideal.Quotient.mk fIdeal (MvPolynomial.X j)))) = _
    rw [hbwd_eq, hsurf_mk, hfwd_mk]
    fin_cases j <;> simp [toLoc] <;> rfl
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    change bwd (fwd (Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X j))) = _
    rw [hfwd_mk]
    fin_cases j
    · simp only [toLoc, MvPolynomial.aeval_X]
      change bwd (algebraMap SurfRing (Localization.Away xSurf)
        (Ideal.Quotient.mk fIdeal (MvPolynomial.X 0))) = _
      rw [hbwd_eq, hsurf_mk]
      simp [MvPolynomial.rename_X]
    · simp only [toLoc, MvPolynomial.aeval_X]
      change bwd (algebraMap SurfRing (Localization.Away xSurf)
        (Ideal.Quotient.mk fIdeal (MvPolynomial.X 1))) = _
      rw [hbwd_eq, hsurf_mk]
      simp [MvPolynomial.rename_X]
    · simp only [toLoc, MvPolynomial.aeval_X]
      change bwd (algebraMap SurfRing (Localization.Away xSurf)
        (Ideal.Quotient.mk fIdeal (MvPolynomial.X 2))) = _
      rw [hbwd_eq, hsurf_mk]
      simp [MvPolynomial.rename_X]
    · simp only [toLoc, MvPolynomial.aeval_X]
      change bwd (IsLocalization.Away.invSelf xSurf) =
        Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X 3)
      have hmul : surfToQuot xSurf * bwd (IsLocalization.Away.invSelf xSurf) = 1 := by
        have h2 := congr_arg bwd (IsLocalization.Away.mul_invSelf xSurf)
        rw [map_mul, map_one, hbwd_eq] at h2
        exact h2
      have hmul2 : surfToQuot xSurf *
          Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (MvPolynomial.X 3) = 1 := by
        rw [hsurfX0]
        exact hrel1
      exact hxUnit.mul_left_cancel (hmul.trans hmul2.symm)

private lemma isStandardSmooth_locX :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ (Localization.Away xSurf) := by
  let aMap : Fin 2 → Fin 4 := ![0, 3]
  have haInj : Function.Injective aMap := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [aMap] at hij ⊢
  let P0 : Algebra.PreSubmersivePresentation ℂ
      (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) (Fin 4) (Fin 2) :=
    Algebra.PreSubmersivePresentation.naive aMap haInj
  have hjac : IsUnit P0.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    simp only [P0, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, aMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, rel4]
    have hp00 : MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.rename Fin.castSucc fPoly) =
        2 * MvPolynomial.X 0 := by
      simp [fPoly, MvPolynomial.pderiv_X]
    have hp10 : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.rename Fin.castSucc fPoly) = 0 := by
      apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
      intro hmem
      have := MvPolynomial.vars_rename Fin.castSucc fPoly hmem
      rcases Finset.mem_image.mp this with ⟨k, _, hk⟩
      fin_cases k <;> simp at hk
    have hp01 : MvPolynomial.pderiv (0 : Fin 4) (MvPolynomial.X 0 * MvPolynomial.X 3 - 1 :
        MvPolynomial (Fin 4) ℂ) = MvPolynomial.X 3 := by
      simp [MvPolynomial.pderiv_X]
    have hp11 : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.X 0 * MvPolynomial.X 3 - 1 :
        MvPolynomial (Fin 4) ℂ) = MvPolynomial.X 0 := by
      simp [MvPolynomial.pderiv_X]
    rw [hp00, hp10, hp01, hp11, mul_zero, sub_zero, map_mul, map_mul, map_ofNat]
    have h2 : IsUnit (2 : MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) :=
      IsUnit.of_mul_eq_one (algebraMap ℂ _ (2⁻¹)) (by
        have h2c : (2 : MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) =
            algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
        rw [h2c, ← map_mul]
        norm_num)
    have hX0 : IsUnit (algebraMap (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range rel4)) (MvPolynomial.X 0)) := by
      apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (MvPolynomial.X 3))
      have h1 : Ideal.Quotient.mk (Ideal.span (Set.range rel4)) (rel4 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
      change Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 3) = 1
      rw [← map_mul]
      exact sub_eq_zero.mp (by simpa [rel4] using h1)
    exact (h2.mul hX0).mul hX0
  let P : Algebra.SubmersivePresentation ℂ (Localization.Away xSurf) (Fin 4) (Fin 2) :=
    (⟨P0, hjac⟩ : Algebra.SubmersivePresentation ℂ _ (Fin 4) (Fin 2)).ofAlgEquiv locXEquiv
  refine P.isStandardSmoothOfRelativeDimension ?_
  simp [Algebra.Presentation.dimension]

private lemma exists_smooth2_open_S0 :
    ∃ (U : S0.Opens), Nonempty U ∧ SmoothOfRelativeDimension 2 (U.ι ≫ iS0 ≫ sX0) := by
  let fLoc : Spec (CommRingCat.of (Localization.Away xSurf)) ⟶ S0 :=
    Spec.map (CommRingCat.ofHom (algebraMap SurfRing (Localization.Away xSurf)))
  have hopen : IsOpenImmersion fLoc :=
    IsOpenImmersion.of_isLocalization xSurf
  let U : S0.Opens := fLoc.opensRange
  refine ⟨U, ?_, ?_⟩
  · have hdom : IsDomain (Localization.Away xSurf) :=
      IsLocalization.isDomain_localization
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero xSurf_ne_zero))
    let pt : PrimeSpectrum (Localization.Away xSurf) := ⟨⊥, Ideal.isPrime_bot⟩
    exact ⟨⟨fLoc.base pt, ⟨pt, rfl⟩⟩⟩
  · have hcomp : fLoc ≫ iS0 ≫ sX0 =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away xSurf))) := by
      dsimp only [fLoc, iS0, sX0]
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    have hspec : SmoothOfRelativeDimension 2 (fLoc ≫ iS0 ≫ sX0) := by
      rw [hcomp]
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 2) (R := ℂ)
          (S := Localization.Away xSurf)).mpr isStandardSmooth_locX)
    let eU : Spec (CommRingCat.of (Localization.Away xSurf)) ≅ U.toScheme :=
      IsOpenImmersion.isoOfRangeEq fLoc U.ι (by simp [U])
    have heU : eU.inv ≫ fLoc = U.ι := by
      have := IsOpenImmersion.isoOfRangeEq_hom_fac fLoc U.ι (by simp [U])
      rw [← Category.id_comp U.ι, ← eU.inv_hom_id, Category.assoc, this]
    rw [← heU, Category.assoc]
    have : SmoothOfRelativeDimension (0 + 2) (eU.inv ≫ fLoc ≫ iS0 ≫ sX0) :=
      @smoothOfRelativeDimension_comp _ _ _ _ _ _ _ inferInstance hspec
    simpa using this

/-! ### Module 2: Non-normality of `S0` at the origin `p0S` -/

noncomputable def ev0Poly : Poly3 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![0, 0, 0]

private lemma ev0Poly_fPoly : ev0Poly fPoly = 0 := by
  simp [ev0Poly, fPoly]

noncomputable def ev0Surf : SurfRing →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ fIdeal ev0Poly fun a ha => by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    simp [ev0Poly_fPoly]

noncomputable def p0X : X0 := ⟨RingHom.ker ev0Poly.toRingHom, RingHom.ker_isPrime _⟩
noncomputable def p0S : S0 := ⟨RingHom.ker ev0Surf.toRingHom, RingHom.ker_isPrime _⟩

private lemma iS0_p0S : iS0.base p0S = p0X := by
  apply PrimeSpectrum.ext
  ext q
  change ev0Surf (Ideal.Quotient.mk fIdeal q) = 0 ↔ ev0Poly q = 0
  rfl

private lemma not_isIntegrallyClosed_stalk_p0S :
    ¬ IsIntegrallyClosed (S0.presheaf.stalk p0S) := by
  intro hIC
  let _algStalk : Algebra SurfRing (S0.presheaf.stalk p0S) :=
    (StructureSheaf.toStalk SurfRing p0S).hom.toAlgebra
  have _hp0S : p0S.asIdeal.IsPrime := p0S.isPrime
  have _hloc : IsLocalization.AtPrime (S0.presheaf.stalk p0S) p0S.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk SurfRing p0S
  let K := FractionRing SurfRing
  let φ : S0.presheaf.stalk p0S →+* K :=
    IsLocalization.lift (M := p0S.asIdeal.primeCompl)
      (g := algebraMap SurfRing K) fun y =>
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (p0S.asIdeal.primeCompl_le_nonZeroDivisors y.2)).isUnit
  let _algK : Algebra (S0.presheaf.stalk p0S) K := φ.toAlgebra
  have hcomp : ∀ r : SurfRing,
      algebraMap (S0.presheaf.stalk p0S) K (algebraMap SurfRing (S0.presheaf.stalk p0S) r) =
        algebraMap SurfRing K r := fun r => IsLocalization.lift_eq _ r
  have _htower : IsScalarTower SurfRing (S0.presheaf.stalk p0S) K :=
    IsScalarTower.of_algebraMap_eq (fun r => (hcomp r).symm)
  have _hfrac : IsFractionRing (S0.presheaf.stalk p0S) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p0S.asIdeal.primeCompl
      (S0.presheaf.stalk p0S) K
  let yzSurf : SurfRing := Ideal.Quotient.mk fIdeal (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3)
  have hyz_ne : yzSurf ≠ 0 := by
    intro h0
    have hmem : MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3 ∈ fIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    let ev : Poly3 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![1, 1, 0]
    have h1 := congr_arg ev hq
    simp [ev, fPoly] at h1
  have hyz_K_ne : algebraMap SurfRing K yzSurf ≠ 0 := by
    intro h0
    exact hyz_ne (IsFractionRing.injective SurfRing K (by simpa using h0))
  let u : K := algebraMap SurfRing K xSurf / algebraMap SurfRing K yzSurf
  have hu_int : IsIntegral (S0.presheaf.stalk p0S) u := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap SurfRing (S0.presheaf.stalk p0S) yzSurf),
      ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg]
      exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have hrel : xSurf ^ 2 = yzSurf ^ 3 := by
        apply sub_eq_zero.mp
        change Ideal.Quotient.mk fIdeal fPoly = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hrelK : algebraMap SurfRing K xSurf ^ 2 = algebraMap SurfRing K yzSurf ^ 3 := by
        simpa [map_pow] using congr_arg (algebraMap SurfRing K) hrel
      dsimp [u]
      rw [div_pow, hrelK, hcomp, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hyz_K_ne),
        sub_self]
  obtain ⟨s, hs⟩ := (isIntegrallyClosed_iff K).mp hIC hu_int
  obtain ⟨⟨g, h, hh⟩, hs_eq⟩ := IsLocalization.surj p0S.asIdeal.primeCompl s
  have hmulK : algebraMap SurfRing K h * algebraMap SurfRing K xSurf =
      algebraMap SurfRing K g * algebraMap SurfRing K yzSurf := by
    have h1 := congr_arg (algebraMap (S0.presheaf.stalk p0S) K) hs_eq
    rw [map_mul, hs, hcomp, hcomp] at h1
    have h2 := congr_arg (· * algebraMap SurfRing K yzSurf) h1
    dsimp [u] at h2
    rw [mul_comm (algebraMap SurfRing K xSurf / _) _, mul_assoc,
      div_mul_cancel₀ _ hyz_K_ne] at h2
    exact h2
  have hmulS : h * xSurf = g * yzSurf := by
    apply IsFractionRing.injective SurfRing K
    simpa [map_mul] using hmulK
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective h
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hmem : H * MvPolynomial.X 0 - G * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ∈
      fIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [xSurf, yzSurf, sub_eq_zero] using hmulS
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨Q, hQ⟩
  let ev : Poly3 →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 0, 0]
  have h1 := congr_arg ev hQ
  have h1' : ev H * Polynomial.X = Polynomial.X ^ 2 * ev Q := by
    simpa [ev, fPoly] using h1
  have h1'' : (ev H - Polynomial.X * ev Q) * Polynomial.X = 0 := by
    linear_combination h1'
  have h2 : ev H = Polynomial.X * ev Q :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1'').resolve_right Polynomial.X_ne_zero)
  have h3 := congr_arg (Polynomial.eval 0) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at h3
  have hev0 : Polynomial.eval 0 (ev H) = ev0Poly H := by
    change (Polynomial.aeval (0 : ℂ)).comp ev H = ev0Poly H
    have hcomp2 : (Polynomial.aeval (0 : ℂ)).comp ev = ev0Poly := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j <;> simp [ev, ev0Poly]
    exact AlgHom.congr_fun hcomp2 H
  rw [hev0] at h3
  have hnotmem : ev0Surf (Ideal.Quotient.mk fIdeal H) ≠ 0 := hh
  exact hnotmem h3

/-! ### Module 3: Blow-up and Strict Transform Isomorphism Away from the Center -/

private lemma pullback_unit_of_disjoint {X : Scheme.{0}} {I : X.IdealSheafData}
    {U : X.Opens} (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    ∀ t : U.toScheme, ∃ (V : X.affineOpens) (W : U.toScheme.affineOpens)
      (_ : t ∈ W.1) (h : W.1 ≤ U.ι ⁻¹ᵁ V.1),
      Ideal.map (U.ι.appLE V.1 W.1 h).hom (I.ideal V) = ⊤ := by
  intro t
  have ht_not : t.1 ∉ (I.support : Set X) := Set.disjoint_left.mp hdisj t.2
  obtain ⟨_, ⟨V, hVaff, rfl⟩, htV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open t.2 U.isOpen
  have ht_not_zl : t.1 ∉ X.zeroLocus (U := V) (I.ideal ⟨V, hVaff⟩) := fun hzl =>
    ht_not ((I.mem_support_iff_of_mem (U := ⟨V, hVaff⟩) htV).mpr hzl)
  rw [Scheme.mem_zeroLocus_iff] at ht_not_zl
  push Not at ht_not_zl
  obtain ⟨r, hrI, hr_open⟩ := ht_not_zl
  let W0 : X.Opens := X.basicOpen r
  have hW0_le_V : W0 ≤ V := X.basicOpen_le r
  let W : U.toScheme.Opens := U.ι ⁻¹ᵁ W0
  have hW_aff : IsAffineOpen W :=
    (hVaff.basicOpen r).preimage_of_isOpenImmersion U.ι (by
      simpa [Scheme.Opens.opensRange_ι] using hW0_le_V.trans hVU)
  have htW : t ∈ W := hr_open
  have hWV : W ≤ U.ι ⁻¹ᵁ V := Scheme.Hom.preimage_mono U.ι hW0_le_V
  refine ⟨⟨V, hVaff⟩, ⟨W, hW_aff⟩, htW, hWV, ?_⟩
  have hunit : IsUnit ((U.ι.appLE V W hWV).hom r) := by
    have h1 : IsUnit (X.presheaf.map (homOfLE hW0_le_V).op r) :=
      X.toRingedSpace.isUnit_res_basicOpen r
    have h2 : U.ι.appLE V W hWV = X.presheaf.map (homOfLE hW0_le_V).op ≫ U.ι.app W0 :=
      (U.ι.naturality (homOfLE hW0_le_V).op).symm
    rw [h2]
    exact h1.map (U.ι.app W0).hom
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hrI) hunit

private lemma pullbackIsCartier_of_disjoint {X : Scheme.{0}} {I : X.IdealSheafData}
    {U : X.Opens} (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    PullbackIsCartier U.ι I := by
  intro t
  obtain ⟨V, W, htW, hWV, htop⟩ := pullback_unit_of_disjoint hdisj t
  exact ⟨V, W, htW, hWV, 1, one_mem _, by rw [Ideal.span_singleton_one, htop]⟩

private lemma pullbackIsCartier_comp_of_unit {T' T X : Scheme.{0}} (a : T' ⟶ T)
    (g : T ⟶ X) (I : X.IdealSheafData)
    (hg : ∀ t : T, ∃ (U : X.affineOpens) (W : T.affineOpens) (_ : t ∈ W.1) (h : W.1 ≤ g ⁻¹ᵁ U.1),
      Ideal.map (g.appLE U.1 W.1 h).hom (I.ideal U) = ⊤) :
    PullbackIsCartier (a ≫ g) I := by
  intro t'
  obtain ⟨U, W, htW, hWU, htop⟩ := hg (a.base t')
  obtain ⟨_, ⟨W', hW'aff, rfl⟩, ht'W', hW'le⟩ :=
    T'.isBasis_affineOpens.exists_subset_of_mem_open htW (a ⁻¹ᵁ W.1).isOpen
  have hW'U : W' ≤ (a ≫ g) ⁻¹ᵁ U.1 := by
    refine le_trans hW'le ?_
    rw [Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono a hWU
  refine ⟨U, ⟨W', hW'aff⟩, ht'W', hW'U, 1, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  have hfac : (a ≫ g).appLE U.1 W' hW'U = g.appLE U.1 W.1 hWU ≫ a.appLE W.1 W' hW'le := by
    rw [Scheme.Hom.comp_appLE]
    dsimp only [Scheme.Hom.appLE]
    rw [Category.assoc]
    congr 1
    have hnat := a.naturality (homOfLE hWU).op
    rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]
    rfl
  rw [hfac, CommRingCat.hom_comp, ← Ideal.map_map, htop, Ideal.map_top]

private lemma blowup_isIso_restrict {X' X : Scheme.{0}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (hbl : IsBlowupAlong π I) {U : X.Opens}
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    IsIso (π ∣_ U) := by
  have hcartU : PullbackIsCartier U.ι I := pullbackIsCartier_of_disjoint hdisj
  obtain ⟨s, hs, _⟩ := hbl.universal U.ι hcartU
  have hs_range : Set.range s.base ⊆ (π ⁻¹ᵁ U : Set X') := by
    rintro _ ⟨x, rfl⟩
    change π.base (s.base x) ∈ U
    have := congr_fun (congr_arg (fun f : U.toScheme ⟶ X => (f.base : U → X)) hs) x
    simpa using this ▸ x.2
  let s' : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (π ⁻¹ᵁ U).ι s (by simpa [Scheme.Opens.opensRange_ι] using hs_range)
  have hs'_ι : s' ≫ (π ⁻¹ᵁ U).ι = s := IsOpenImmersion.lift_fac _ _ _
  have hcomp1 : s' ≫ (π ∣_ U) = 𝟙 U.toScheme := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs'_ι, hs,
      Category.id_comp]
  have hcomp2 : (π ∣_ U) ≫ s' = 𝟙 (π ⁻¹ᵁ U).toScheme := by
    have hcart' : PullbackIsCartier ((π ⁻¹ᵁ U).ι ≫ π) I := by
      rw [← morphismRestrict_ι]
      exact pullbackIsCartier_comp_of_unit (π ∣_ U) U.ι I (pullback_unit_of_disjoint hdisj)
    obtain ⟨_, _, huniq⟩ := hbl.universal ((π ⁻¹ᵁ U).ι ≫ π) hcart'
    have h1 := huniq ((π ∣_ U) ≫ s' ≫ (π ⁻¹ᵁ U).ι) (by
      show ((π ∣_ U) ≫ s' ≫ (π ⁻¹ᵁ U).ι) ≫ π = (π ⁻¹ᵁ U).ι ≫ π
      rw [Category.assoc, Category.assoc, ← Category.assoc s', hs'_ι, hs, morphismRestrict_ι])
    have h2 := huniq (π ⁻¹ᵁ U).ι rfl
    rw [← cancel_mono (π ⁻¹ᵁ U).ι, Category.id_comp, Category.assoc]
    exact h1.trans h2.symm
  exact ⟨⟨s', hcomp2, hcomp1⟩⟩

private lemma strictTransform_isIso_restrict {X' X S S' : Scheme.{0}}
    {π : X' ⟶ X} {I : X.IdealSheafData} {iS : S ⟶ X} {iS' : S' ⟶ X'} {f : S' ⟶ S}
    (hbl : IsBlowupAlong π I) (hst : IsStrictTransform π I iS iS' f)
    [IsClosedImmersion iS] [IsReduced S] {U : X.Opens}
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    IsIso (f ∣_ (iS ⁻¹ᵁ U)) := by
  have : IsClosedImmersion iS' := hst.closedImmersion
  have : IsIso (π ∣_ U) := blowup_isIso_restrict hbl hdisj
  have hpre_eq : f ⁻¹ᵁ (iS ⁻¹ᵁ U) = iS' ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hst.comm]
  let ePre : (f ⁻¹ᵁ (iS ⁻¹ᵁ U)).toScheme ≅ (iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).toScheme :=
    IsOpenImmersion.isoOfRangeEq (f ⁻¹ᵁ (iS ⁻¹ᵁ U)).ι (iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).ι
      (by simp [hpre_eq])
  have hePre : ePre.hom ≫ (iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).ι = (f ⁻¹ᵁ (iS ⁻¹ᵁ U)).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hcomm_res : (f ∣_ (iS ⁻¹ᵁ U)) ≫ (iS ∣_ U) =
      ePre.hom ≫ (iS' ∣_ (π ⁻¹ᵁ U)) ≫ (π ∣_ U) := by
    rw [← cancel_mono U.ι]
    calc ((f ∣_ (iS ⁻¹ᵁ U)) ≫ (iS ∣_ U)) ≫ U.ι
        = (f ∣_ (iS ⁻¹ᵁ U)) ≫ (iS ⁻¹ᵁ U).ι ≫ iS := by rw [Category.assoc, morphismRestrict_ι]
      _ = (f ⁻¹ᵁ (iS ⁻¹ᵁ U)).ι ≫ f ≫ iS := by
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      _ = (f ⁻¹ᵁ (iS ⁻¹ᵁ U)).ι ≫ iS' ≫ π := by rw [hst.comm]
      _ = ePre.hom ≫ (iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).ι ≫ iS' ≫ π := by rw [← hePre, Category.assoc]
      _ = ePre.hom ≫ ((iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).ι ≫ iS') ≫ π := by
            rw [← Category.assoc (iS' ⁻¹ᵁ (π ⁻¹ᵁ U)).ι]
      _ = ePre.hom ≫ ((iS' ∣_ (π ⁻¹ᵁ U)) ≫ (π ⁻¹ᵁ U).ι) ≫ π := by
            rw [← morphismRestrict_ι]
      _ = (ePre.hom ≫ (iS' ∣_ (π ⁻¹ᵁ U)) ≫ (π ∣_ U)) ≫ U.ι := by
            rw [Category.assoc (iS' ∣_ (π ⁻¹ᵁ U)), ← morphismRestrict_ι,
              ← Category.assoc (iS' ∣_ (π ⁻¹ᵁ U)), ← Category.assoc ePre.hom]
  have : IsClosedImmersion ((f ∣_ (iS ⁻¹ᵁ U)) ≫ (iS ∣_ U)) := by
    rw [hcomm_res]
    infer_instance
  have : IsClosedImmersion (f ∣_ (iS ⁻¹ᵁ U)) :=
    IsClosedImmersion.of_comp (f ∣_ (iS ⁻¹ᵁ U)) (iS ∣_ U)
  have hsurj : Surjective (f ∣_ (iS ⁻¹ᵁ U)) := by
    rw [surjective_iff]
    intro ⟨s, hsU⟩
    have hs_not : iS.base s ∉ (I.support : Set X) := Set.disjoint_left.mp hdisj hsU
    have hs_in : iS.base s ∈ Set.range iS.base \ (I.support : Set X) := ⟨⟨s, rfl⟩, hs_not⟩
    have hπ_surj : Function.Surjective (π ∣_ U).base :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π ∣_ U)))).surjective
    obtain ⟨⟨x', hx'U⟩, hx'eq⟩ := hπ_surj ⟨iS.base s, hsU⟩
    have hπx' : π.base x' = iS.base s := by
      have := congr_arg (fun z : (U : Set X) => z.1) hx'eq
      exact (morphismRestrict_base_coe π U ⟨x', hx'U⟩).symm.trans this
    have hx'_mem : x' ∈ Set.range iS'.base := by
      rw [hst.range_eq]
      exact subset_closure (by simpa [hπx'] using hs_in)
    obtain ⟨s', hs'⟩ := hx'_mem
    have hfs'_in : s' ∈ f ⁻¹ᵁ (iS ⁻¹ᵁ U) := by
      change iS.base (f.base s') ∈ U
      have h1 : iS.base (f.base s') = π.base (iS'.base s') := by
        have := congr_fun (congr_arg (fun g : S' ⟶ X => (g.base : S' → X)) hst.comm) s'
        simpa using this
      rw [h1, hs', hπx']
      exact hsU
    refine ⟨⟨s', hfs'_in⟩, Subtype.ext ?_⟩
    have hinj : Function.Injective iS.base := iS.isClosedEmbedding.injective
    apply hinj
    have h1 : iS.base (f.base s') = π.base (iS'.base s') := by
      have := congr_fun (congr_arg (fun g : S' ⟶ X => (g.base : S' → X)) hst.comm) s'
      simpa using this
    have hcoe := morphismRestrict_base_coe f (iS ⁻¹ᵁ U) ⟨s', hfs'_in⟩
    exact (congr_arg iS.base hcoe).trans (by rw [h1, hs', hπx'])
  exact isIso_of_isClosedImmersion_of_surjective (f ∣_ (iS ⁻¹ᵁ U))

/-! ### Module 4: Formal Power Series Newton/Hensel Solver and Cusp Cancellation -/

abbrev PS1 : Type := PowerSeries ℂ
abbrev PS2 : Type := PowerSeries PS1

private lemma constantCoeff_aeval_PS2 (A : Fin 3 → PS2) (p : Poly3) :
    PowerSeries.constantCoeff (MvPolynomial.aeval A p) =
      MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    change PowerSeries.constantCoeff (c • (1 : PS2)) = c • (1 : PS1)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_one, mul_one, mul_one]
    rfl
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p m ihp => simp only [map_mul, MvPolynomial.aeval_X, ihp]

private lemma constantCoeff_aeval_PS1 (α : Fin 3 → PS1) (p : Poly3) :
    PowerSeries.constantCoeff (MvPolynomial.aeval α p) =
      MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (α i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    change PowerSeries.constantCoeff (PowerSeries.C c) = c
    exact PowerSeries.constantCoeff_C c
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p m ihp => simp only [map_mul, MvPolynomial.aeval_X, ihp]

private lemma derivative_aeval_PS1 (α : Fin 3 → PS1) (p : Poly3) :
    PowerSeries.derivative ℂ (MvPolynomial.aeval α p) =
      ∑ j : Fin 3, MvPolynomial.aeval α (MvPolynomial.pderiv j p) *
        PowerSeries.derivative ℂ (α j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    change PowerSeries.derivative ℂ (PowerSeries.C c) = 0
    exact PowerSeries.derivative_C
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, add_mul, Finset.sum_add_distrib]
  | mul_X p m ihp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ihp, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add]
    simp only [add_mul, Finset.sum_add_distrib]
    have hdelta : ∑ j : Fin 3, MvPolynomial.aeval α p *
        MvPolynomial.aeval α ((Pi.single j (1 : Poly3) : Fin 3 → Poly3) m) *
          PowerSeries.derivative ℂ (α j) =
        MvPolynomial.aeval α p * PowerSeries.derivative ℂ (α m) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        simp [Pi.single_eq_of_ne (Ne.symm hjm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hdelta]
    have hswap : ∑ j : Fin 3, α m * MvPolynomial.aeval α (MvPolynomial.pderiv j p) *
        PowerSeries.derivative ℂ (α j) =
        α m * ∑ j : Fin 3, MvPolynomial.aeval α (MvPolynomial.pderiv j p) *
          PowerSeries.derivative ℂ (α j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]

private lemma coeff_aeval_eq_of_coeff_eq {A B : Fin 3 → PS2} {n : ℕ}
    (h : ∀ j k, k ≤ n → PowerSeries.coeff k (A j) = PowerSeries.coeff k (B j)) (p : Poly3) :
    ∀ k, k ≤ n → PowerSeries.coeff k (MvPolynomial.aeval A p) =
      PowerSeries.coeff k (MvPolynomial.aeval B p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro k _
    simp only [MvPolynomial.aeval_C]
  | add p q ihp ihq =>
    intro k hk
    simp only [map_add, ihp k hk, ihq k hk]
  | mul_X p m ihp =>
    intro k hk
    simp only [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : x.1 ≤ n := by
      have := Finset.mem_antidiagonal.mp hx; omega
    have hx2 : x.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hx; omega
    rw [ihp x.1 hx1, h m x.2 hx2]

private lemma coeff_C_mul_X_pow {r : PS1} {n k : ℕ} :
    PowerSeries.coeff k (PowerSeries.C r * (PowerSeries.X : PS2) ^ n) =
      if k = n then r else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_mul_C_mul_X_pow_lt {φ : PS2} {r : PS1} {n k : ℕ} (hk : k < n) :
    PowerSeries.coeff k (φ * (PowerSeries.C r * PowerSeries.X ^ n)) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx2 : x.2 ≤ k := by
    have := Finset.mem_antidiagonal.mp hx; omega
  rw [coeff_C_mul_X_pow, if_neg (by omega), mul_zero]

private lemma coeff_mul_C_mul_X_pow_eq {φ : PS2} {r : PS1} {n : ℕ} :
    PowerSeries.coeff n (φ * (PowerSeries.C r * PowerSeries.X ^ n)) =
      PowerSeries.constantCoeff φ * r := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (0, n)]
  · rw [coeff_C_mul_X_pow, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hx2 : x.2 ≠ n := by
      intro h2
      apply hne
      ext
      · dsimp; omega
      · exact h2
    rw [coeff_C_mul_X_pow, if_neg hx2, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

private lemma coeff_aeval_add_X_pow_mul {A : Fin 3 → PS2} {b : Fin 3 → PS1} {n : ℕ}
    (hn : 0 < n) (p : Poly3) :
    let A' : Fin 3 → PS2 := fun j => A j + PowerSeries.C (b j) * PowerSeries.X ^ n
    (∀ k, k < n → PowerSeries.coeff k (MvPolynomial.aeval A' p) =
      PowerSeries.coeff k (MvPolynomial.aeval A p)) ∧
    PowerSeries.coeff n (MvPolynomial.aeval A' p) =
      PowerSeries.coeff n (MvPolynomial.aeval A p) +
        ∑ j : Fin 3, MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i))
          (MvPolynomial.pderiv j p) * b j := by
  intro A'
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun k _ => by simp only [MvPolynomial.aeval_C], ?_⟩
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  | add p q ihp ihq =>
    refine ⟨fun k hk => by simp only [map_add, ihp.1 k hk, ihq.1 k hk], ?_⟩
    simp only [map_add, ihp.2, ihq.2, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p m ihp =>
    have hconst_p : PowerSeries.constantCoeff (MvPolynomial.aeval A' p) =
        MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i)) p := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ihp.1 0 hn,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_PS2]
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [map_mul, MvPolynomial.aeval_X]
      dsimp only [A']
      rw [mul_add, map_add, coeff_mul_C_mul_X_pow_lt hk, add_zero]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hx1 : x.1 < n := by
        have := Finset.mem_antidiagonal.mp hx; omega
      rw [ihp.1 x.1 hx1]
    · simp only [map_mul, MvPolynomial.aeval_X]
      dsimp only [A']
      rw [mul_add, map_add, coeff_mul_C_mul_X_pow_eq, hconst_p]
      have hterm1 : PowerSeries.coeff n (MvPolynomial.aeval A' p * A m) =
          PowerSeries.coeff n (MvPolynomial.aeval A p * A m) +
            (∑ j : Fin 3, MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i))
              (MvPolynomial.pderiv j p) * b j) * PowerSeries.constantCoeff (A m) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        have hsplit : ∀ f : ℕ × ℕ → PS1,
            ∑ x ∈ Finset.antidiagonal n, f x =
              f (n, 0) + ∑ x ∈ (Finset.antidiagonal n).erase (n, 0), f x := fun f =>
          (Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (add_zero n))).symm
        rw [hsplit, hsplit]
        have hrest : ∑ x ∈ (Finset.antidiagonal n).erase (n, 0),
            PowerSeries.coeff x.1 (MvPolynomial.aeval A' p) * PowerSeries.coeff x.2 (A m) =
            ∑ x ∈ (Finset.antidiagonal n).erase (n, 0),
              PowerSeries.coeff x.1 (MvPolynomial.aeval A p) * PowerSeries.coeff x.2 (A m) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hmem := Finset.mem_of_mem_erase hx
          have hne := Finset.ne_of_mem_erase hx
          rw [Finset.mem_antidiagonal] at hmem
          have hx1 : x.1 < n := by
            by_contra hge
            have h1 : x.1 = n := by omega
            have h2 : x.2 = 0 := by omega
            exact hne (Prod.ext h1 h2)
          rw [ihp.1 x.1 hx1]
        rw [hrest, ihp.2, PowerSeries.coeff_zero_eq_constantCoeff]
        ring
      rw [hterm1]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
      have hdelta : ∑ j : Fin 3, MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i)) p *
          MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i))
            ((Pi.single j (1 : Poly3) : Fin 3 → Poly3) m) * b j =
          MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i)) p * b m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [hdelta, Finset.sum_mul]
      have hsum_eq : ∑ j : Fin 3,
          MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i))
            (MvPolynomial.pderiv j p) * b j * PowerSeries.constantCoeff (A m) =
          ∑ j : Fin 3,
            MvPolynomial.aeval (fun i => PowerSeries.constantCoeff (A i))
              (MvPolynomial.pderiv j p) * PowerSeries.constantCoeff (A m) * b j := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq]
      ring

private noncomputable def newtonTrunc (G : Fin 3 → Poly3) (α : Fin 3 → PS1)
    (Jinv : Matrix (Fin 3) (Fin 3) PS1) (target : ℕ → Fin 3 → PS1) : ℕ → Fin 3 → PS2
  | 0 => fun j => PowerSeries.C (α j)
  | n + 1 =>
    let prev := newtonTrunc G α Jinv target n
    let step := Jinv.mulVec fun i =>
      target (n + 1) i - PowerSeries.coeff (n + 1) (MvPolynomial.aeval prev (G i))
    fun j => prev j + PowerSeries.C (step j) * PowerSeries.X ^ (n + 1)

private lemma coeff_newtonTrunc_le (G : Fin 3 → Poly3) (α : Fin 3 → PS1)
    (Jinv : Matrix (Fin 3) (Fin 3) PS1) (target : ℕ → Fin 3 → PS1) :
    ∀ {n m : ℕ}, n ≤ m → ∀ j k, k ≤ n →
      PowerSeries.coeff k (newtonTrunc G α Jinv target m j) =
        PowerSeries.coeff k (newtonTrunc G α Jinv target n j) := by
  intro n m hnm
  induction hnm with
  | refl => intro _ _ _; rfl
  | @step m' hnm ih =>
    intro j k hk
    change PowerSeries.coeff k (newtonTrunc G α Jinv target m' j +
      PowerSeries.C _ * PowerSeries.X ^ (m' + 1)) = _
    have hkne : k ≠ m' + 1 := by
      have := le_trans hk hnm
      omega
    rw [map_add, coeff_C_mul_X_pow, if_neg hkne, add_zero]
    exact ih j k hk

private lemma constantCoeff_newtonTrunc (G : Fin 3 → Poly3) (α : Fin 3 → PS1)
    (Jinv : Matrix (Fin 3) (Fin 3) PS1) (target : ℕ → Fin 3 → PS1) (n : ℕ) (j : Fin 3) :
    PowerSeries.constantCoeff (newtonTrunc G α Jinv target n j) = α j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_newtonTrunc_le G α Jinv target (Nat.zero_le n) j 0 le_rfl]
  change PowerSeries.coeff 0 (PowerSeries.C (α j)) = α j
  simp

private lemma aeval_C_PS2 (α : Fin 3 → PS1) (p : Poly3) :
    MvPolynomial.aeval (fun l => (PowerSeries.C (α l) : PS2)) p =
      PowerSeries.C (MvPolynomial.aeval α p) := by
  let φ : PS1 →ₐ[ℂ] PS2 :=
    { toRingHom := PowerSeries.C
      commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }
  have hcomp : φ.comp (MvPolynomial.aeval α) =
      MvPolynomial.aeval (fun l => (PowerSeries.C (α l) : PS2)) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  exact (AlgHom.congr_fun hcomp p).symm

private lemma solve_formal_system (G : Fin 3 → Poly3) (α : Fin 3 → PS1)
    (Jinv : Matrix (Fin 3) (Fin 3) PS1) (target : ℕ → Fin 3 → PS1)
    (hJinv : Matrix.of (fun i j => MvPolynomial.aeval α (MvPolynomial.pderiv j (G i))) * Jinv = 1)
    (h0 : ∀ i, MvPolynomial.aeval α (G i) = target 0 i) :
    let Γ : Fin 3 → PS2 :=
      fun j => PowerSeries.mk (fun n => PowerSeries.coeff n (newtonTrunc G α Jinv target n j))
    (∀ j, PowerSeries.constantCoeff (Γ j) = α j) ∧
    (∀ i, MvPolynomial.aeval Γ (G i) = PowerSeries.mk (fun n => target n i)) ∧
    (∀ j, PowerSeries.coeff 1 (Γ j) = (Jinv.mulVec (fun i => target 1 i)) j) := by
  set tr := newtonTrunc G α Jinv target
  set Γ : Fin 3 → PS2 := fun j => PowerSeries.mk (fun n => PowerSeries.coeff n (tr n j))
  have hconst : ∀ j, PowerSeries.constantCoeff (Γ j) = α j := by
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_newtonTrunc G α Jinv target 0 j
  have hcoeff1 : ∀ j, PowerSeries.coeff 1 (Γ j) = (Jinv.mulVec (fun i => target 1 i)) j := by
    intro j
    rw [PowerSeries.coeff_mk]
    change PowerSeries.coeff 1 (PowerSeries.C (α j) +
      PowerSeries.C ((Jinv.mulVec fun i =>
        target 1 i -
          PowerSeries.coeff 1 (MvPolynomial.aeval (fun l => PowerSeries.C (α l)) (G i))) j) *
      PowerSeries.X ^ 1) = _
    rw [map_add, PowerSeries.coeff_C, if_neg (by norm_num), zero_add, coeff_C_mul_X_pow,
      if_pos rfl]
    congr 1
    funext i
    rw [aeval_C_PS2, PowerSeries.coeff_C, if_neg (by norm_num), sub_zero]
  refine ⟨hconst, ?_, hcoeff1⟩
  intro i
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_PS2]
    have : (fun l => PowerSeries.constantCoeff (Γ l)) = α := funext hconst
    rw [this, h0 i]
  | succ m =>
    have hagree : ∀ j k, k ≤ m + 1 →
        PowerSeries.coeff k (Γ j) = PowerSeries.coeff k (tr (m + 1) j) := by
      intro j k hk
      rw [PowerSeries.coeff_mk]
      exact (coeff_newtonTrunc_le G α Jinv target hk j k le_rfl).symm
    rw [coeff_aeval_eq_of_coeff_eq hagree (G i) (m + 1) le_rfl]
    let step : Fin 3 → PS1 := Jinv.mulVec fun r =>
      target (m + 1) r - PowerSeries.coeff (m + 1) (MvPolynomial.aeval (tr m) (G r))
    have htaylor := (coeff_aeval_add_X_pow_mul (A := tr m) (b := step) (Nat.succ_pos m) (G i)).2
    change PowerSeries.coeff (m + 1) (MvPolynomial.aeval
      (fun j => tr m j + PowerSeries.C (step j) * PowerSeries.X ^ (m + 1)) (G i)) = _
    rw [htaylor]
    have hAconst : (fun l => PowerSeries.constantCoeff (tr m l)) = α :=
      funext (constantCoeff_newtonTrunc G α Jinv target m)
    rw [hAconst]
    set J : Matrix (Fin 3) (Fin 3) PS1 :=
      Matrix.of (fun r j => MvPolynomial.aeval α (MvPolynomial.pderiv j (G r)))
    have hsum_eq : ∑ j : Fin 3, MvPolynomial.aeval α (MvPolynomial.pderiv j (G i)) * step j =
        (J.mulVec step) i := rfl
    rw [hsum_eq]
    dsimp only [step]
    rw [Matrix.mulVec_mulVec, hJinv, Matrix.one_mulVec]
    ring

private lemma X_pow_dvd_of_mul_dvd {A B C : PS2} (hA : PowerSeries.constantCoeff A ≠ 0) :
    ∀ N : ℕ, PowerSeries.X ^ N * C = A * B → ∃ B' : PS2, B = PowerSeries.X ^ N * B' ∧ C = A * B'
  | 0, h => ⟨B, by simp, by simpa using h⟩
  | N + 1, h => by
    have hconst := congr_arg PowerSeries.constantCoeff h
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero N),
      zero_mul] at hconst
    have hB0 : PowerSeries.constantCoeff B = 0 :=
      (mul_eq_zero.mp hconst.symm).resolve_left hA
    obtain ⟨B1, hB1⟩ := PowerSeries.X_dvd_iff.mpr hB0
    have h' : PowerSeries.X * (PowerSeries.X ^ N * C) = PowerSeries.X * (A * B1) := by
      calc PowerSeries.X * (PowerSeries.X ^ N * C)
          = PowerSeries.X ^ (N + 1) * C := by rw [pow_succ', mul_assoc]
        _ = A * B := h
        _ = A * (PowerSeries.X * B1) := by rw [hB1]
        _ = PowerSeries.X * (A * B1) := by ring
    have h'' : PowerSeries.X ^ N * C = A * B1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero h'
    obtain ⟨B', hB'1, hB'2⟩ := X_pow_dvd_of_mul_dvd hA N h''
    refine ⟨B', ?_, hB'2⟩
    rw [hB1, hB'1, pow_succ', mul_assoc]

private lemma no_smooth_curve_in_cusp (α : Fin 3 → PS1)
    (h0 : ∀ j, PowerSeries.constantCoeff (α j) = 0)
    (hgrad : ∀ j, MvPolynomial.aeval α (MvPolynomial.pderiv j fPoly) = 0) :
    ∀ j, PowerSeries.coeff 1 (α j) = 0 := by
  have hp0 : MvPolynomial.pderiv (0 : Fin 3) fPoly = 2 * MvPolynomial.X 0 := by
    simp [fPoly, MvPolynomial.pderiv_X]
  have hp1 : MvPolynomial.pderiv (1 : Fin 3) fPoly =
      -(6 * MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ^ 2) := by
    simp [fPoly, MvPolynomial.pderiv_X]
    ring
  have hp2 : MvPolynomial.pderiv (2 : Fin 3) fPoly =
      9 * MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ^ 2 := by
    simp [fPoly, MvPolynomial.pderiv_X]
    ring
  have hnat_ne : ∀ m : ℕ, m ≠ 0 → (m : PS1) ≠ 0 := by
    intro m hm h0
    have := congr_arg PowerSeries.constantCoeff h0
    simp only [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact hm this
  have hα0 : α 0 = 0 := by
    have := hgrad 0
    rw [hp0, map_mul, map_ofNat, MvPolynomial.aeval_X] at this
    exact (mul_eq_zero.mp this).resolve_left (hnat_ne 2 (by norm_num))
  have hα12 : ∀ j : Fin 3, j ≠ 0 → PowerSeries.coeff 1 (α j) = 0 := by
    set w := α 1 ^ 2 - α 2 ^ 3
    by_cases hw : w = 0
    · have heq : α 1 ^ 2 = α 2 ^ 3 := sub_eq_zero.mp hw
      by_cases h2 : α 2 = 0
      · have h1 : α 1 = 0 := by
          rw [h2, zero_pow (by norm_num)] at heq
          exact eq_zero_of_pow_eq_zero heq
        intro j hj; fin_cases j
        · exact absurd rfl hj
        · simp [h1]
        · simp [h2]
      · have h1 : α 1 ≠ 0 := by
          intro h10
          rw [h10, zero_pow (by norm_num)] at heq
          exact h2 (eq_zero_of_pow_eq_zero heq.symm)
        have hord1_ge : 1 ≤ (α 1).order.toNat := by
          have hne := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (h0 1)
          have hfin := PowerSeries.order_finite_iff_ne_zero.mpr h1
          have hcoe := PowerSeries.coe_toNat_order h1
          by_contra hlt
          have hz : (α 1).order.toNat = 0 := by omega
          rw [hz, Nat.cast_zero] at hcoe
          exact hne hcoe.symm
        have hord2_ge : 1 ≤ (α 2).order.toNat := by
          have hne := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (h0 2)
          have hcoe := PowerSeries.coe_toNat_order h2
          by_contra hlt
          have hz : (α 2).order.toNat = 0 := by omega
          rw [hz, Nat.cast_zero] at hcoe
          exact hne hcoe.symm
        have hord_eq : 2 * (α 1).order.toNat = 3 * (α 2).order.toNat := by
          have ho := congr_arg PowerSeries.order heq
          rw [sq, PowerSeries.order_mul, pow_succ, sq, PowerSeries.order_mul,
            PowerSeries.order_mul] at ho
          rw [← PowerSeries.coe_toNat_order h1, ← PowerSeries.coe_toNat_order h2] at ho
          norm_cast at ho
          omega
        have hc1 : PowerSeries.coeff 1 (α 1) = 0 :=
          PowerSeries.coeff_of_lt_order_toNat 1 (by omega)
        have hc2 : PowerSeries.coeff 1 (α 2) = 0 :=
          PowerSeries.coeff_of_lt_order_toNat 1 (by omega)
        intro j hj; fin_cases j
        · exact absurd rfl hj
        · exact hc1
        · exact hc2
    · have h1eq := hgrad 1
      rw [hp1, map_neg, map_mul, map_mul, map_ofNat, MvPolynomial.aeval_X, map_pow, map_sub,
        map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h1eq
      have h1 : α 1 = 0 := by
        have := neg_eq_zero.mp h1eq
        have := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hw)
        exact (mul_eq_zero.mp this).resolve_left (hnat_ne 6 (by norm_num))
      have h2eq := hgrad 2
      rw [hp2, map_mul, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X, map_pow, map_sub,
        map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h2eq
      have h2 : α 2 = 0 := by
        have := (mul_eq_zero.mp h2eq).resolve_right (pow_ne_zero 2 hw)
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (hnat_ne 9 (by norm_num)))
      intro j hj; fin_cases j
      · exact absurd rfl hj
      · simp [h1]
      · simp [h2]
  intro j
  by_cases hj : j = 0
  · subst hj; simp [hα0]
  · exact hα12 j hj

private lemma eval_strict_zero_for_cofinite_lambda (u v : Poly3) (k0 : Fin 3) (α : Fin 3 → PS1)
    (h0 : ∀ j, PowerSeries.constantCoeff (α j) = 0)
    (hk0_1 : PowerSeries.coeff 1 (α k0) = 1)
    (hu0 : MvPolynomial.aeval α u = 0)
    (hv0 : MvPolynomial.aeval α v = 0)
    (Jinv : Matrix (Fin 3) (Fin 3) PS1)
    (hJinv_R : Matrix.of (fun i j => MvPolynomial.aeval α
      (MvPolynomial.pderiv j (![u, v, MvPolynomial.X k0] i))) * Jinv = 1)
    (hJinv_L : Jinv * Matrix.of (fun i j => MvPolynomial.aeval α
      (MvPolynomial.pderiv j (![u, v, MvPolynomial.X k0] i))) = 1) :
    let G : Fin 3 → Poly3 := ![u, v, MvPolynomial.X k0]
    let target (lam : ℂ) : ℕ → Fin 3 → PS1 := fun n =>
      match n with
      | 0 => ![0, 0, α k0]
      | 1 => ![PowerSeries.C lam, 1, 0]
      | _ + 2 => 0
    let Γ (lam : ℂ) : Fin 3 → PS2 :=
      fun j => PowerSeries.mk (fun n => PowerSeries.coeff n (newtonTrunc G α Jinv (target lam) n j))
    ∃ bad : Set ℂ, bad.Subsingleton ∧
      ∀ lam : ℂ, lam ∉ bad →
        ∀ (n N : ℕ) (u_unit g_val r_val : PS2),
          0 < n → IsUnit u_unit →
          u_unit * PowerSeries.X ^ N * g_val ^ n = MvPolynomial.aeval (Γ lam) fPoly * r_val →
          PowerSeries.constantCoeff (PowerSeries.constantCoeff g_val) = 0 := by
  intro G target Γ
  have hf_zero : MvPolynomial.aeval (fun _ : Fin 3 => (0 : ℂ)) fPoly = 0 := by
    simp [fPoly]
  have hct_f : ∀ lam, PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (MvPolynomial.aeval (Γ lam) fPoly)) = 0 := by
    intro lam
    have hsolve := solve_formal_system G α Jinv (target lam) hJinv_R (by
      intro i; fin_cases i
      · exact hu0
      · exact hv0
      · simp [G, target])
    rw [constantCoeff_aeval_PS2]
    have hαeq : (fun j => PowerSeries.constantCoeff (Γ lam j)) = α := funext hsolve.1
    rw [hαeq, constantCoeff_aeval_PS1]
    have h0eq : (fun j => PowerSeries.constantCoeff (α j)) = fun _ => 0 := funext h0
    rw [h0eq, hf_zero]
  by_cases hF0 : MvPolynomial.aeval α fPoly ≠ 0
  · refine ⟨∅, Set.subsingleton_empty, fun lam _ n N u_unit g_val r_val hn hu_unit heq => ?_⟩
    have hsolve := solve_formal_system G α Jinv (target lam) hJinv_R (by
      intro i; fin_cases i
      · exact hu0
      · exact hv0
      · simp [G, target])
    have hconstF : PowerSeries.constantCoeff (MvPolynomial.aeval (Γ lam) fPoly) ≠ 0 := by
      rw [constantCoeff_aeval_PS2]
      have hαeq : (fun j => PowerSeries.constantCoeff (Γ lam j)) = α := funext hsolve.1
      rwa [hαeq]
    have heq' : PowerSeries.X ^ N * (u_unit * g_val ^ n) =
        MvPolynomial.aeval (Γ lam) fPoly * r_val := by
      linear_combination heq
    obtain ⟨r', _, hr'⟩ := X_pow_dvd_of_mul_dvd hconstF N heq'
    let ct : PS2 →+* ℂ := PowerSeries.constantCoeff.comp PowerSeries.constantCoeff
    have hct := congr_arg ct hr'
    simp only [map_mul, map_pow] at hct
    have hctf0 : ct (MvPolynomial.aeval (Γ lam) fPoly) = 0 := hct_f lam
    rw [hctf0, zero_mul] at hct
    have hu_ne : ct u_unit ≠ 0 := (hu_unit.map ct).ne_zero
    have hgpow : ct g_val ^ n = 0 := (mul_eq_zero.mp hct).resolve_left hu_ne
    exact eq_zero_of_pow_eq_zero hgpow
  · push Not at hF0
    set J : Matrix (Fin 3) (Fin 3) PS1 :=
      Matrix.of (fun i j => MvPolynomial.aeval α (MvPolynomial.pderiv j (G i)))
    set gradF : Fin 3 → PS1 := fun j => MvPolynomial.aeval α (MvPolynomial.pderiv j fPoly)
    set e1 : Fin 3 → PS1 := Jinv.mulVec ![1, 0, 0]
    set e2 : Fin 3 → PS1 := Jinv.mulVec ![0, 1, 0]
    set e3 : Fin 3 → PS1 := Jinv.mulVec ![0, 0, 1]
    set A1 : PS1 := ∑ j : Fin 3, gradF j * e1 j
    set A2 : PS1 := ∑ j : Fin 3, gradF j * e2 j
    set A3 : PS1 := ∑ j : Fin 3, gradF j * e3 j
    have hA3 : A3 = 0 := by
      have hJα' : J.mulVec (fun j => PowerSeries.derivative ℂ (α j)) =
          PowerSeries.derivative ℂ (α k0) • ![0, 0, 1] := by
        funext i
        change ∑ j : Fin 3, MvPolynomial.aeval α (MvPolynomial.pderiv j (G i)) *
          PowerSeries.derivative ℂ (α j) = _
        rw [← derivative_aeval_PS1]
        fin_cases i
        · change PowerSeries.derivative ℂ (MvPolynomial.aeval α u) =
            PowerSeries.derivative ℂ (α k0) * 0
          rw [hu0, map_zero, mul_zero]
        · change PowerSeries.derivative ℂ (MvPolynomial.aeval α v) =
            PowerSeries.derivative ℂ (α k0) * 0
          rw [hv0, map_zero, mul_zero]
        · change PowerSeries.derivative ℂ (MvPolynomial.aeval α (MvPolynomial.X k0)) =
            PowerSeries.derivative ℂ (α k0) * 1
          rw [MvPolynomial.aeval_X, mul_one]
      have hα' : (fun j => PowerSeries.derivative ℂ (α j)) =
          PowerSeries.derivative ℂ (α k0) • e3 := by
        calc (fun j => PowerSeries.derivative ℂ (α j))
            = (1 : Matrix (Fin 3) (Fin 3) PS1).mulVec _ := (Matrix.one_mulVec _).symm
          _ = (Jinv * J).mulVec _ := by rw [hJinv_L]
          _ = Jinv.mulVec (J.mulVec _) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Jinv.mulVec (PowerSeries.derivative ℂ (α k0) • ![0, 0, 1]) := by rw [hJα']
          _ = PowerSeries.derivative ℂ (α k0) • e3 := Matrix.mulVec_smul _ _ _
      have hderiv0 : PowerSeries.derivative ℂ (MvPolynomial.aeval α fPoly) = 0 := by
        rw [hF0, map_zero]
      have hα'_pt : ∀ j, PowerSeries.derivative ℂ (α j) =
          PowerSeries.derivative ℂ (α k0) * e3 j := fun j => congr_fun hα' j
      rw [derivative_aeval_PS1] at hderiv0
      have hderiv0' : ∑ j : Fin 3, MvPolynomial.aeval α (MvPolynomial.pderiv j fPoly) *
          (PowerSeries.derivative ℂ (α k0) * e3 j) = 0 := by
        rw [← hderiv0]
        exact Finset.sum_congr rfl fun j _ => by rw [hα'_pt j]
      have hfac : PowerSeries.derivative ℂ (α k0) * A3 = 0 := by
        rw [← hderiv0', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [gradF]
        ring
      have hd_ne : PowerSeries.derivative ℂ (α k0) ≠ 0 := by
        intro hd0
        have hc0 := congr_arg (PowerSeries.coeff 0) hd0
        rw [PowerSeries.coeff_derivative, map_zero, Nat.cast_zero, zero_add, hk0_1] at hc0
        norm_num at hc0
      exact (mul_eq_zero.mp hfac).resolve_left hd_ne
    have hA12 : A1 ≠ 0 ∨ A2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hJt : Jinv.transpose.mulVec gradF = 0 := by
        funext i
        change ∑ j : Fin 3, Jinv j i * gradF j = 0
        fin_cases i
        · change ∑ j : Fin 3, Jinv j 0 * gradF j = 0
          have : ∑ j : Fin 3, Jinv j 0 * gradF j = A1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have : e1 j = Jinv j 0 := by
              simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            rw [this, mul_comm]
          rw [this, hboth.1]
        · change ∑ j : Fin 3, Jinv j 1 * gradF j = 0
          have : ∑ j : Fin 3, Jinv j 1 * gradF j = A2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have : e2 j = Jinv j 1 := by
              simp [e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            rw [this, mul_comm]
          rw [this, hboth.2]
        · change ∑ j : Fin 3, Jinv j 2 * gradF j = 0
          have : ∑ j : Fin 3, Jinv j 2 * gradF j = A3 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have : e3 j = Jinv j 2 := by
              simp [e3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            rw [this, mul_comm]
          rw [this, hA3]
      have hgrad0 : gradF = 0 := by
        calc gradF = (1 : Matrix (Fin 3) (Fin 3) PS1).mulVec gradF := (Matrix.one_mulVec _).symm
          _ = (Jinv * J).transpose.mulVec gradF := by rw [hJinv_L, Matrix.transpose_one]
          _ = (J.transpose * Jinv.transpose).mulVec gradF := by rw [Matrix.transpose_mul]
          _ = J.transpose.mulVec (Jinv.transpose.mulVec gradF) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = J.transpose.mulVec 0 := by rw [hJt]
          _ = 0 := Matrix.mulVec_zero _
      have hc0 := no_smooth_curve_in_cusp α h0 (fun j => congr_fun hgrad0 j) k0
      rw [hk0_1] at hc0
      exact one_ne_zero hc0
    let bad : Set ℂ := {lam : ℂ | PowerSeries.C lam * A1 + A2 = 0}
    have hbad : bad.Subsingleton := by
      intro x hx y hy
      have hx' : PowerSeries.C x * A1 + A2 = 0 := hx
      have hy' : PowerSeries.C y * A1 + A2 = 0 := hy
      have hsub : PowerSeries.C (x - y) * A1 = 0 := by
        rw [map_sub]
        linear_combination hx' - hy'
      rcases hA12 with hA1 | hA2
      · have hC0 : PowerSeries.C (x - y) = (0 : PS1) :=
          (mul_eq_zero.mp hsub).resolve_right hA1
        have hxy : x - y = 0 := by simpa using congr_arg PowerSeries.constantCoeff hC0
        exact sub_eq_zero.mp hxy
      · by_cases hA1 : A1 = 0
        · rw [hA1, mul_zero, zero_add] at hx'
          exact absurd hx' hA2
        · have hC0 : PowerSeries.C (x - y) = (0 : PS1) :=
            (mul_eq_zero.mp hsub).resolve_right hA1
          have hxy : x - y = 0 := by simpa using congr_arg PowerSeries.constantCoeff hC0
          exact sub_eq_zero.mp hxy
    refine ⟨bad, hbad, fun lam hlam n N u_unit g_val r_val hn hu_unit heq => ?_⟩
    have hsolve := solve_formal_system G α Jinv (target lam) hJinv_R (by
      intro i; fin_cases i
      · exact hu0
      · exact hv0
      · simp [G, target])
    let F := MvPolynomial.aeval (Γ lam) fPoly
    have hFconst : PowerSeries.constantCoeff F = 0 := by
      rw [constantCoeff_aeval_PS2]
      have hαeq : (fun j => PowerSeries.constantCoeff (Γ lam j)) = α := funext hsolve.1
      rw [hαeq, hF0]
    have hFcoeff1 : PowerSeries.coeff 1 F = PowerSeries.C lam * A1 + A2 := by
      let A0 : Fin 3 → PS2 := fun j => PowerSeries.C (α j)
      let b1 : Fin 3 → PS1 := Jinv.mulVec ![PowerSeries.C lam, 1, 0]
      let A1vec : Fin 3 → PS2 := fun j => A0 j + PowerSeries.C (b1 j) * PowerSeries.X ^ 1
      have hagree : ∀ j k, k ≤ 1 → PowerSeries.coeff k (Γ lam j) =
          PowerSeries.coeff k (A1vec j) := by
        intro j k hk
        match k with
        | 0 =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hsolve.1 j]
          simp [A1vec, A0]
        | 1 =>
          rw [hsolve.2.2 j]
          simp [A1vec, A0, b1, target]
      rw [coeff_aeval_eq_of_coeff_eq hagree fPoly 1 le_rfl]
      have htaylor := (coeff_aeval_add_X_pow_mul (A := A0) (b := b1) Nat.one_pos fPoly).2
      rw [htaylor]
      have hA0_eval : MvPolynomial.aeval A0 fPoly = PowerSeries.C (MvPolynomial.aeval α fPoly) :=
        aeval_C_PS2 α fPoly
      have hA0_c1 : PowerSeries.coeff 1 (MvPolynomial.aeval A0 fPoly) = 0 := by
        rw [hA0_eval, PowerSeries.coeff_C, if_neg (by norm_num)]
      have hA0_const : (fun i => PowerSeries.constantCoeff (A0 i)) = α := by
        funext i; exact PowerSeries.constantCoeff_C (α i)
      rw [hA0_c1, zero_add, hA0_const]
      have hb1_eq : ∀ j, b1 j = PowerSeries.C lam * e1 j + e2 j := by
        intro j
        simp [b1, e1, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      simp_rw [hb1_eq]
      simp only [mul_add, Finset.sum_add_distrib, A1, A2, gradF]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨Ftilde, hFtilde⟩ := PowerSeries.X_dvd_iff.mpr hFconst
    have hFtilde_const : PowerSeries.constantCoeff Ftilde = PowerSeries.C lam * A1 + A2 := by
      have hc1 := congr_arg (PowerSeries.coeff 1) hFtilde
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc1
      rw [← hc1, hFcoeff1]
    have hFtilde_ne : PowerSeries.constantCoeff Ftilde ≠ 0 := by
      rw [hFtilde_const]
      exact hlam
    have hFtilde_ct0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff Ftilde) = 0 := by
      rw [hFtilde_const, map_add, map_mul, PowerSeries.constantCoeff_C]
      have hgrad0_c : ∀ j, PowerSeries.constantCoeff (gradF j) = 0 := by
        intro j
        dsimp only [gradF]
        rw [constantCoeff_aeval_PS1]
        have h0eq : (fun i => PowerSeries.constantCoeff (α i)) = fun _ => 0 := funext h0
        rw [h0eq]
        fin_cases j <;> simp [fPoly, MvPolynomial.pderiv_X]
      have hA1_c : PowerSeries.constantCoeff A1 = 0 := by
        simp [A1, map_sum, hgrad0_c]
      have hA2_c : PowerSeries.constantCoeff A2 = 0 := by
        simp [A2, map_sum, hgrad0_c]
      rw [hA1_c, hA2_c, mul_zero, add_zero]
    let ct : PS2 →+* ℂ := PowerSeries.constantCoeff.comp PowerSeries.constantCoeff
    cases N with
    | zero =>
      simp only [pow_zero, mul_one] at heq
      have hct := congr_arg ct heq
      simp only [map_mul, map_pow] at hct
      have hctf0 : ct F = 0 := hct_f lam
      change ct u_unit * ct g_val ^ n = ct F * ct r_val at hct
      rw [hctf0, zero_mul] at hct
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hct).resolve_left (hu_unit.map ct).ne_zero)
    | succ N' =>
      have hcancel : PowerSeries.X * (PowerSeries.X ^ N' * (u_unit * g_val ^ n)) =
          PowerSeries.X * (Ftilde * r_val) := by
        calc PowerSeries.X * (PowerSeries.X ^ N' * (u_unit * g_val ^ n))
            = u_unit * PowerSeries.X ^ (N' + 1) * g_val ^ n := by rw [pow_succ']; ring
          _ = F * r_val := heq
          _ = (PowerSeries.X * Ftilde) * r_val := by rw [hFtilde]
          _ = PowerSeries.X * (Ftilde * r_val) := by ring
      have heq' : PowerSeries.X ^ N' * (u_unit * g_val ^ n) = Ftilde * r_val :=
        mul_left_cancel₀ PowerSeries.X_ne_zero hcancel
      obtain ⟨r', _, hr'⟩ := X_pow_dvd_of_mul_dvd hFtilde_ne N' heq'
      have hct := congr_arg ct hr'
      simp only [map_mul, map_pow] at hct
      have hctFt0 : ct Ftilde = 0 := hFtilde_ct0
      rw [hctFt0, zero_mul] at hct
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hct).resolve_left (hu_unit.map ct).ne_zero)

/-! ### Module 4C: Formal Curve Parametrization from `IsStandardSmoothOfRelativeDimension 1` -/

private abbrev TruncPoly (n : ℕ) : Type :=
  Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}

private noncomputable def truncProj (n : ℕ) : TruncPoly (n + 1) →ₐ[ℂ] TruncPoly n :=
  Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ ℂ _) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton]
    exact ⟨Polynomial.X * q, by rw [pow_succ]; ring⟩

private lemma truncProj_surjective (n : ℕ) : Function.Surjective (truncProj n) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ p, rfl⟩

private lemma isNilpotent_ker_truncProj (n : ℕ) :
    IsNilpotent (RingHom.ker (truncProj n).toRingHom) := by
  refine ⟨2, ?_⟩
  change RingHom.ker (truncProj n).toRingHom ^ 2 = ⊥
  have hsq : RingHom.ker (truncProj n).toRingHom ^ 2 =
      RingHom.ker (truncProj n).toRingHom * RingHom.ker (truncProj n).toRingHom := sq _
  rw [eq_bot_iff, hsq, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx' : (Polynomial.X : Polynomial ℂ) ^ (n + 1) ∣ px := by
    have h0 : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}) px = 0 := hx
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hy' : (Polynomial.X : Polynomial ℂ) ^ (n + 1) ∣ py := by
    have h0 : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}) py = 0 := hy
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  rcases hx' with ⟨qx, rfl⟩
  rcases hy' with ⟨qy, rfl⟩
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨Polynomial.X ^ n * qx * qy, ?_⟩
  have hexp : (n + 2) + n = (n + 1) + (n + 1) := by omega
  calc Polynomial.X ^ (n + 1) * qx * (Polynomial.X ^ (n + 1) * qy)
      = Polynomial.X ^ ((n + 1) + (n + 1)) * (qx * qy) := by rw [pow_add]; ring
    _ = Polynomial.X ^ ((n + 2) + n) * (qx * qy) := by rw [hexp]
    _ = Polynomial.X ^ (n + 2) * (Polynomial.X ^ n * qx * qy) := by rw [pow_add]; ring

private noncomputable def truncCoeff (n k : ℕ) (_hk : k ≤ n) (z : TruncPoly n) : ℂ :=
  Polynomial.coeff (Quotient.out z) k

private lemma truncCoeff_mk (n k : ℕ) (hk : k ≤ n) (p : Polynomial ℂ) :
    truncCoeff n k hk (Ideal.Quotient.mk _ p) = Polynomial.coeff p k := by
  unfold truncCoeff
  have heq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)})
      (Quotient.out (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}) p)) =
      Ideal.Quotient.mk _ p := Quotient.out_eq _
  have hsub :
      Quotient.out (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}) p) -
        p ∈
      Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)} :=
    Ideal.Quotient.eq.mp heq
  rw [Ideal.mem_span_singleton] at hsub
  rcases hsub with ⟨q, hq⟩
  have hc := congr_arg (fun r => Polynomial.coeff r k) hq
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc
  rw [if_neg (by omega)] at hc
  exact sub_eq_zero.mp hc

private lemma truncCoeff_proj (n k : ℕ) (hk : k ≤ n) (z : TruncPoly (n + 1)) :
    truncCoeff n k hk (truncProj n z) = truncCoeff (n + 1) k (le_trans hk (Nat.le_succ n)) z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change truncCoeff n k hk (Ideal.Quotient.mk _ p) = _
  rw [truncCoeff_mk, truncCoeff_mk]

private lemma formallySmooth_lift_to_PS1 {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FormallySmooth ℂ A] (ψ1 : A →ₐ[ℂ] TruncPoly 1) :
    ∃ ψ : A →ₐ[ℂ] PS1,
      (∀ a, PowerSeries.constantCoeff (ψ a) = truncCoeff 1 0 (by omega) (ψ1 a)) ∧
      (∀ a, PowerSeries.coeff 1 (ψ a) = truncCoeff 1 1 le_rfl (ψ1 a)) := by
  have hstep : ∀ n (φ : A →ₐ[ℂ] TruncPoly (n + 1)),
      ∃ φ' : A →ₐ[ℂ] TruncPoly (n + 2), (truncProj (n + 1)).comp φ' = φ := by
    intro n φ
    let K := RingHom.ker (truncProj (n + 1)).toRingHom
    let eK : (TruncPoly (n + 2) ⧸ K) ≃ₐ[ℂ] TruncPoly (n + 1) :=
      AlgEquiv.ofRingEquiv
        (f := RingHom.quotientKerEquivOfSurjective (truncProj_surjective (n + 1)))
        (fun c => by
          change truncProj (n + 1) (algebraMap ℂ _ c) = algebraMap ℂ _ c
          exact AlgHom.commutes _ c)
    obtain ⟨φ', hφ'⟩ := Algebra.FormallySmooth.exists_lift K (isNilpotent_ker_truncProj (n + 1))
      (eK.symm.toAlgHom.comp φ)
    refine ⟨φ', ?_⟩
    ext a
    have h1 := AlgHom.congr_fun hφ' a
    have h2 := congr_arg eK h1
    have h3 : eK (Ideal.Quotient.mk K (φ' a)) = φ a := by simpa [eK] using h2
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk (truncProj_surjective (n + 1))
      (φ' a)).symm.trans h3
  let tower : (n : ℕ) → A →ₐ[ℂ] TruncPoly (n + 1) :=
    Nat.rec ψ1 (fun n φ => Classical.choose (hstep n φ))
  have htower : ∀ n, (truncProj (n + 1)).comp (tower (n + 1)) = tower n := fun n =>
    Classical.choose_spec (hstep n (tower n))
  have hcompat : ∀ {n m : ℕ} (hnm : n ≤ m) (a : A) (k : ℕ) (hk : k ≤ n + 1),
      truncCoeff (m + 1) k (by omega) (tower m a) = truncCoeff (n + 1) k hk (tower n a) := by
    intro n m hnm
    induction hnm with
    | refl => intro _ _ _; rfl
    | @step m' hnm ih =>
      intro a k hk
      have h1 : truncProj (m' + 1) (tower (m' + 1) a) = tower m' a :=
        AlgHom.congr_fun (htower m') a
      rw [← ih a k hk, ← h1, truncCoeff_proj]
  let ψFun : A → PS1 := fun a =>
    PowerSeries.mk fun k => truncCoeff (k + 1) k (Nat.le_succ k) (tower k a)
  have hcoeff_le : ∀ (a : A) (k m : ℕ) (hkm : k ≤ m),
      PowerSeries.coeff k (ψFun a) = truncCoeff (m + 1) k (by omega) (tower m a) := by
    intro a k m hkm
    rw [PowerSeries.coeff_mk, hcompat hkm a k (Nat.le_succ k)]
  have hmap_one : ψFun 1 = 1 := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, map_one]
    change truncCoeff (k + 1) k (Nat.le_succ k) (Ideal.Quotient.mk _ (1 : Polynomial ℂ)) = _
    rw [truncCoeff_mk, Polynomial.coeff_one, PowerSeries.coeff_one]
  have hmap_add : ∀ a b, ψFun (a + b) = ψFun a + ψFun b := by
    intro a b
    apply PowerSeries.ext
    intro k
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add]
    obtain ⟨pa, hpa⟩ := Ideal.Quotient.mk_surjective (tower k a)
    obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective (tower k b)
    rw [← hpa, ← hpb, ← map_add, truncCoeff_mk, truncCoeff_mk, truncCoeff_mk, Polynomial.coeff_add]
  have hmap_mul : ∀ a b, ψFun (a * b) = ψFun a * ψFun b := by
    intro a b
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_mul]
    obtain ⟨pa, hpa⟩ := Ideal.Quotient.mk_surjective (tower k a)
    obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective (tower k b)
    rw [← hpa, ← hpb, ← map_mul, truncCoeff_mk, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : x.1 ≤ k := by have := Finset.mem_antidiagonal.mp hx; omega
    have hx2 : x.2 ≤ k := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [hcoeff_le a x.1 k hx1, hcoeff_le b x.2 k hx2, ← hpa, ← hpb, truncCoeff_mk, truncCoeff_mk]
  have hcomm : ∀ c : ℂ, ψFun (algebraMap ℂ A c) = algebraMap ℂ PS1 c := by
    intro c
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, AlgHom.commutes]
    change truncCoeff (k + 1) k (Nat.le_succ k) (Ideal.Quotient.mk _ (Polynomial.C c)) =
      PowerSeries.coeff k (PowerSeries.C c)
    rw [truncCoeff_mk, Polynomial.coeff_C, PowerSeries.coeff_C]
  let ψ : A →ₐ[ℂ] PS1 :=
    { toFun := ψFun
      map_one' := hmap_one
      map_mul' := hmap_mul
      map_zero' := by
        apply PowerSeries.ext; intro k
        rw [PowerSeries.coeff_mk, map_zero, map_zero]
        change truncCoeff (k + 1) k (Nat.le_succ k) (Ideal.Quotient.mk _ (0 : Polynomial ℂ)) = 0
        rw [truncCoeff_mk, Polynomial.coeff_zero]
      map_add' := hmap_add
      commutes' := hcomm }
  refine ⟨ψ, ?_, ?_⟩
  · intro a
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hcoeff_le a 0 0 le_rfl
  · intro a
    exact (hcoeff_le a 1 1 le_rfl).trans (hcompat (Nat.zero_le 1) a 1 le_rfl)

private lemma dualMap_eval (w : Fin 3 → ℂ) (p : Poly3) :
    MvPolynomial.aeval (fun j => Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) (Polynomial.C (w j) * Polynomial.X)) p =
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2})
      (Polynomial.C (ev0Poly p) +
        Polynomial.C (∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * w j) * Polynomial.X) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : ev0Poly (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
    rw [MvPolynomial.aeval_C, hc]
    simp only [MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, map_add, ← map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p m ihp =>
    rw [map_mul, MvPolynomial.aeval_X, ihp]
    have hm0 : ev0Poly (MvPolynomial.X m) = 0 := by fin_cases m <;> simp [ev0Poly]
    have hmul0 : ev0Poly (p * MvPolynomial.X m) = 0 := by rw [map_mul, hm0, mul_zero]
    rw [hmul0, map_zero, zero_add]
    have hsum : ∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j (p * MvPolynomial.X m)) * w j =
        ev0Poly p * w m := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        hm0, zero_mul, add_zero]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hsum, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.C ((∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * w j) * w m), ?_⟩
    simp only [map_mul]
    ring

private lemma isUnit_trunc1_of_const_ne_zero {a b : ℂ} (ha : a ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2})
      (Polynomial.C a + Polynomial.C b * Polynomial.X)) := by
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2})
      (Polynomial.C a⁻¹ - Polynomial.C (b * a⁻¹ * a⁻¹) * Polynomial.X)) ?_
  rw [← map_mul]
  have h1 : (1 : TruncPoly 1) = Ideal.Quotient.mk _ 1 := rfl
  rw [h1]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨-(Polynomial.C (b * (b * a⁻¹ * a⁻¹))), ?_⟩
  have hmul : (Polynomial.C a + Polynomial.C b * Polynomial.X) *
      (Polynomial.C a⁻¹ - Polynomial.C (b * a⁻¹ * a⁻¹) * Polynomial.X) - 1 =
      Polynomial.C (a * a⁻¹ - 1) + Polynomial.C (b * a⁻¹ - a * (b * a⁻¹ * a⁻¹)) * Polynomial.X -
      Polynomial.C (b * (b * a⁻¹ * a⁻¹)) * Polynomial.X ^ 2 := by
    simp only [map_sub, map_mul, map_one]
    ring
  rw [hmul, mul_inv_cancel₀ ha, sub_self, map_zero, zero_add]
  have hlin : b * a⁻¹ - a * (b * a⁻¹ * a⁻¹) = 0 := by field_simp [ha]; ring
  rw [hlin, map_zero, zero_mul, zero_sub]
  ring

private lemma extract_formal_curve_from_smooth1 (h : Poly3) (hh0 : ev0Poly h ≠ 0)
    (I : Ideal (Localization.Away h))
    (hI0 : ∀ q ∈ I,
      (IsLocalization.liftAlgHom (S := Localization.Away h) (M := Submonoid.powers h)
        (f := ev0Poly)
        (fun y => by rcases y with ⟨_, m, rfl⟩; rw [map_pow]; exact (Ne.isUnit hh0).pow m)) q = 0)
    [hsm : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Localization.Away h ⧸ I)] :
    ∃ (u v : Poly3) (k0 : Fin 3) (α : Fin 3 → PS1) (Jinv : Matrix (Fin 3) (Fin 3) PS1),
      algebraMap Poly3 (Localization.Away h) u ∈ I ∧
      algebraMap Poly3 (Localization.Away h) v ∈ I ∧
      (∀ j, PowerSeries.constantCoeff (α j) = 0) ∧
      PowerSeries.coeff 1 (α k0) = 1 ∧
      (∀ p : Poly3, algebraMap Poly3 (Localization.Away h) p ∈ I → MvPolynomial.aeval α p = 0) ∧
      Matrix.of (fun i j => MvPolynomial.aeval α
        (MvPolynomial.pderiv j (![u, v, MvPolynomial.X k0] i))) * Jinv = 1 ∧
      Jinv * Matrix.of (fun i j => MvPolynomial.aeval α
        (MvPolynomial.pderiv j (![u, v, MvPolynomial.X k0] i))) = 1 := by
  let B := Localization.Away h
  let SD := B ⧸ I
  let ev0B : B →ₐ[ℂ] ℂ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := ev0Poly)
      (fun y => by rcases y with ⟨_, m, rfl⟩; rw [map_pow]; exact (Ne.isUnit hh0).pow m)
  let ev0D : SD →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I ev0B hI0
  have hNT : Nontrivial SD := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have := congr_arg ev0D h01
    simp at this
  have hSS : Algebra.IsStandardSmooth ℂ SD := hsm.isStandardSmooth
  have hFree : Module.Free SD Ω[SD⁄ℂ] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hRank : Module.rank SD Ω[SD⁄ℂ] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  let _algSD_C : Algebra SD ℂ := ev0D.toRingHom.toAlgebra
  have _tower_C : IsScalarTower ℂ SD ℂ :=
    IsScalarTower.of_algebraMap_eq fun c => (ev0D.commutes c).symm
  -- Basis of Ω[SD/ℂ] has cardinality 1
  let bΩ := Module.Free.chooseBasis SD Ω[SD⁄ℂ]
  have hcard1 : Cardinal.mk (Module.Free.ChooseBasisIndex SD Ω[SD⁄ℂ]) = 1 := by
    rw [bΩ.mk_eq_rank'', hRank]
  obtain ⟨e1⟩ := Cardinal.eq.mp (hcard1.trans Cardinal.mk_punit.symm)
  let ι0 := e1.symm PUnit.unit
  have hι0 : ∀ ι, ι = ι0 := fun ι => e1.injective (Subsingleton.elim _ _)
  let ω0 : Ω[SD⁄ℂ] := bΩ ι0
  -- ℂ-linear isomorphism Derivation ℂ SD ℂ ≃ₗ[ℂ] ℂ
  let derToC : Derivation ℂ SD ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun d => d.liftKaehlerDifferential ω0
      map_add' := fun d1 d2 => by
        change (KaehlerDifferential.linearMapEquivDerivation ℂ SD).symm (d1 + d2) ω0 = _
        rw [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun c d => by
        have hsmul : c • d = (algebraMap ℂ SD c) • d := by
          ext s; exact (algebraMap_smul SD c (d s)).symm
        change (KaehlerDifferential.linearMapEquivDerivation ℂ SD).symm (c • d) ω0 = _
        rw [hsmul, map_smul, LinearMap.smul_apply]
        change (ev0D (algebraMap ℂ SD c)) * d.liftKaehlerDifferential ω0 = _
        rw [ev0D.commutes]; rfl }
  have hderToC_bij : Function.Bijective derToC := by
    constructor
    · intro d1 d2 h12
      apply (KaehlerDifferential.linearMapEquivDerivation ℂ SD).symm.injective
      apply bΩ.ext
      intro ι
      rw [hι0 ι]
      exact h12
    · intro c
      let L : Ω[SD⁄ℂ] →ₗ[SD] ℂ := bΩ.constr SD (fun _ => c)
      refine ⟨KaehlerDifferential.linearMapEquivDerivation ℂ SD L, ?_⟩
      change (KaehlerDifferential.linearMapEquivDerivation ℂ SD).symm
        (KaehlerDifferential.linearMapEquivDerivation ℂ SD L) ω0 = c
      rw [LinearEquiv.symm_apply_apply]
      exact bΩ.constr_basis SD _ ι0
  let eDer : Derivation ℂ SD ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.ofBijective derToC hderToC_bij
  -- Map Φ : Derivation ℂ SD ℂ →ₗ[ℂ] (Fin 3 → ℂ)
  let mkSD : Poly3 →ₐ[ℂ] SD := (Ideal.Quotient.mkₐ ℂ I).comp (IsScalarTower.toAlgHom ℂ Poly3 B)
  let Φ : Derivation ℂ SD ℂ →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun d j => d (mkSD (MvPolynomial.X j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_poly : ∀ (d : Derivation ℂ SD ℂ) (p : Poly3),
      d (mkSD p) = ∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * Φ d j := by
    intro d p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : mkSD (MvPolynomial.C c) = algebraMap ℂ SD c := rfl
      rw [this, Derivation.map_algebraMap]
      simp
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, add_mul, Finset.sum_add_distrib]
    | mul_X p m ihp =>
      have hev_mk : ∀ r : Poly3, ev0D (mkSD r) = ev0Poly r := fun r => by
        change ev0B (algebraMap Poly3 B r) = ev0Poly r
        exact IsLocalization.lift_eq _ r
      have hm0 : ev0Poly (MvPolynomial.X m) = 0 := by fin_cases m <;> simp [ev0Poly]
      rw [map_mul, Derivation.leibniz, ihp]
      change ev0D (mkSD p) * d (mkSD (MvPolynomial.X m)) +
        ev0D (mkSD (MvPolynomial.X m)) * _ = _
      rw [hev_mk, hev_mk, hm0, zero_mul, add_zero]
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        hm0, zero_mul, add_zero]
      rw [Finset.sum_eq_single m]
      · simp [Φ]
      · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
  have hev0B_eq : ∀ p : Poly3, ev0B (algebraMap Poly3 B p) = ev0Poly p :=
    fun p => IsLocalization.lift_eq _ p
  have hΦ_inj : Function.Injective Φ := by
    intro d1 d2 h12
    ext s
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) q
    have hmul : Ideal.Quotient.mk I q * mkSD (h ^ m) = mkSD p := by
      have := congr_arg (Ideal.Quotient.mk I) hqp
      simpa [mkSD, map_mul] using this
    have hd_mul : ∀ d : Derivation ℂ SD ℂ,
        d (Ideal.Quotient.mk I q) * (ev0Poly h) ^ m +
          ev0B q * (d (mkSD (h ^ m))) = d (mkSD p) := by
      intro d
      have := congr_arg d hmul
      rw [Derivation.leibniz] at this
      change ev0D (Ideal.Quotient.mk I q) * d (mkSD (h ^ m)) +
        ev0D (mkSD (h ^ m)) * d (Ideal.Quotient.mk I q) = d (mkSD p) at this
      have hev_hm : ev0D (mkSD (h ^ m)) = ev0Poly h ^ m := by
        change ev0B (algebraMap Poly3 B (h ^ m)) = _
        rw [hev0B_eq, map_pow]
      rw [hev_hm] at this
      change ev0B q * d (mkSD (h ^ m)) + ev0Poly h ^ m * d (Ideal.Quotient.mk I q) = _ at this
      linear_combination this
    have h1 := hd_mul d1
    have h2 := hd_mul d2
    rw [hΦ_poly d1 p, hΦ_poly d1 (h ^ m), h12] at h1
    rw [hΦ_poly d2 p, hΦ_poly d2 (h ^ m)] at h2
    have hdiff : (d1 (Ideal.Quotient.mk I q) - d2 (Ideal.Quotient.mk I q)) * ev0Poly h ^ m = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero m hh0))
  -- Define K = {w | ∀ p ∈ I_poly, ∑ j, ev0Poly (pderiv j p) * w j = 0}
  let I_poly : Ideal Poly3 := Ideal.comap (algebraMap Poly3 B) I
  let K : Submodule ℂ (Fin 3 → ℂ) :=
    { carrier := {w | ∀ p ∈ I_poly, ∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * w j = 0}
      add_mem' := fun {w1 w2} h1 h2 p hp => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1 p hp, h2 p hp, add_zero]
      zero_mem' := fun p _ => by simp
      smul_mem' := fun c {w} hw p hp => by
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * (c * w j) =
            c * ∑ j : Fin 3, ev0Poly (MvPolynomial.pderiv j p) * w j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hw p hp, mul_zero] }
  -- Construct dualMapD for any w ∈ K
  have hdualD : ∀ w ∈ K, ∃ ψ1 : SD →ₐ[ℂ] TruncPoly 1,
      (∀ s, truncCoeff 1 0 (by omega) (ψ1 s) = ev0D s) ∧
      (∀ j, ψ1 (mkSD (MvPolynomial.X j)) =
        Ideal.Quotient.mk _ (Polynomial.C (w j) * Polynomial.X)) := by
    intro w hw
    let ψPoly : Poly3 →ₐ[ℂ] TruncPoly 1 :=
      MvPolynomial.aeval fun j => Ideal.Quotient.mk _ (Polynomial.C (w j) * Polynomial.X)
    have hh_unit : IsUnit (ψPoly h) := by
      rw [dualMap_eval]
      exact isUnit_trunc1_of_const_ne_zero hh0
    let ψB : B →ₐ[ℂ] TruncPoly 1 :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := ψPoly) fun y => by
        rcases y with ⟨_, m, rfl⟩; rw [map_pow]; exact hh_unit.pow m
    have hψB_eq : ∀ p : Poly3, ψB (algebraMap Poly3 B p) = ψPoly p :=
      fun p => IsLocalization.lift_eq _ p
    have hψB_I : ∀ q ∈ I, ψB q = 0 := by
      intro q hq
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) q
      have hqp' : q * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
      have hpI : p ∈ I_poly := by
        change algebraMap Poly3 B p ∈ I
        rw [← hqp']
        exact I.mul_mem_right _ hq
      have hmul := congr_arg ψB hqp'
      rw [map_mul, hψB_eq, hψB_eq, map_pow] at hmul
      have hψp : ψPoly p = 0 := by
        rw [dualMap_eval]
        have hp0 : ev0Poly p = 0 := by
          have := hI0 (algebraMap Poly3 B p) hpI
          rwa [hev0B_eq] at this
        rw [hp0, hw p hpI, map_zero, zero_mul, add_zero, map_zero]
      rw [hψp] at hmul
      exact (hh_unit.pow m).mul_left_eq_zero.mp hmul
    let ψ1 : SD →ₐ[ℂ] TruncPoly 1 := Ideal.Quotient.liftₐ I ψB hψB_I
    refine ⟨ψ1, ?_, ?_⟩
    · intro s
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) q
      have hqp' : q * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
      have hc0_mul : ∀ x y : TruncPoly 1,
          truncCoeff 1 0 (by omega) (x * y) =
            truncCoeff 1 0 (by omega) x * truncCoeff 1 0 (by omega) y := by
        intro x y
        obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_mul, truncCoeff_mk, truncCoeff_mk, truncCoeff_mk, Polynomial.mul_coeff_zero]
      have h1 := congr_arg (fun z => truncCoeff 1 0 (by omega) (ψB z)) hqp'
      rw [map_mul, hc0_mul, hψB_eq, hψB_eq] at h1
      have hψ_c0 : ∀ r : Poly3, truncCoeff 1 0 (by omega) (ψPoly r) = ev0Poly r := fun r => by
        rw [dualMap_eval, truncCoeff_mk]
        simp
      rw [hψ_c0 p, hψ_c0 (h ^ m), map_pow] at h1
      have h2 := congr_arg ev0B hqp'
      rw [map_mul, hev0B_eq, hev0B_eq, map_pow] at h2
      have hdiff : (truncCoeff 1 0 (by omega) (ψB q) - ev0B q) * ev0Poly h ^ m = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero m hh0))
    · intro j
      change ψB (algebraMap Poly3 B (MvPolynomial.X j)) = _
      rw [hψB_eq]
      simp [ψPoly]
  have hrange : LinearMap.range Φ = K := by
    ext w
    constructor
    · rintro ⟨d, rfl⟩ p hp
      have h0 : mkSD p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
      have := hΦ_poly d p
      rw [h0, map_zero] at this
      exact this.symm
    · intro hw
      obtain ⟨ψ1, hψ0, hψX⟩ := hdualD w hw
      have hleib : ∀ s1 s2 : SD,
          truncCoeff 1 1 le_rfl (ψ1 (s1 * s2)) =
            ev0D s1 * truncCoeff 1 1 le_rfl (ψ1 s2) +
              ev0D s2 * truncCoeff 1 1 le_rfl (ψ1 s1) := by
        intro s1 s2
        rw [map_mul]
        obtain ⟨p1, hp1⟩ := Ideal.Quotient.mk_surjective (ψ1 s1)
        obtain ⟨p2, hp2⟩ := Ideal.Quotient.mk_surjective (ψ1 s2)
        have hc01 : p1.coeff 0 = ev0D s1 := by
          rw [← truncCoeff_mk 1 0 (by omega) p1, hp1, hψ0]
        have hc02 : p2.coeff 0 = ev0D s2 := by
          rw [← truncCoeff_mk 1 0 (by omega) p2, hp2, hψ0]
        rw [← hp1, ← hp2, ← map_mul, truncCoeff_mk, truncCoeff_mk, truncCoeff_mk,
          Polynomial.coeff_mul]
        have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
        rw [hanti, Finset.sum_pair (by decide)]
        rw [hc01, hc02]
        ring
      let d : Derivation ℂ SD ℂ :=
        { toFun := fun s => truncCoeff 1 1 le_rfl (ψ1 s)
          map_add' := fun s1 s2 => by
            rw [map_add]
            obtain ⟨p1, hp1⟩ := Ideal.Quotient.mk_surjective (ψ1 s1)
            obtain ⟨p2, hp2⟩ := Ideal.Quotient.mk_surjective (ψ1 s2)
            rw [← hp1, ← hp2, ← map_add, truncCoeff_mk, truncCoeff_mk, truncCoeff_mk,
              Polynomial.coeff_add]
          map_smul' := fun c s => by
            rw [map_smul]
            obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ1 s)
            rw [← hp]
            have hsm : c • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) p =
                Ideal.Quotient.mk _ (c • p) := rfl
            rw [hsm, truncCoeff_mk, truncCoeff_mk, Polynomial.coeff_smul]
            rfl
          map_one_eq_zero' := by
            change truncCoeff 1 1 le_rfl (ψ1 1) = 0
            rw [map_one]
            change truncCoeff 1 1 le_rfl (Ideal.Quotient.mk _ (1 : Polynomial ℂ)) = 0
            rw [truncCoeff_mk, Polynomial.coeff_one, if_neg (by norm_num)]
          leibniz' := fun s1 s2 => hleib s1 s2 }
      refine ⟨d, ?_⟩
      funext j
      change truncCoeff 1 1 le_rfl (ψ1 (mkSD (MvPolynomial.X j))) = w j
      rw [hψX, truncCoeff_mk]
      simp
  have hfinK : Module.finrank ℂ K = 1 := by
    have h1 : Module.finrank ℂ (Derivation ℂ SD ℂ) = 1 := by
      rw [eDer.finrank_eq, Module.finrank_self]
    have h2 : Module.finrank ℂ (LinearMap.range Φ) = Module.finrank ℂ (Derivation ℂ SD ℂ) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ hΦ_inj).symm
    rw [← hrange, h2, h1]
  -- Pick a ∈ K with a k0 = 1
  have hK_nontriv : ∃ a0 : Fin 3 → ℂ, a0 ∈ K ∧ a0 ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : K = ⊥ := by
      rw [eq_bot_iff]; intro x hx; exact h x hx
    rw [hbot, finrank_bot] at hfinK
    norm_num at hfinK
  obtain ⟨a0, ha0K, ha0_ne⟩ := hK_nontriv
  have hk0_ex : ∃ k0 : Fin 3, a0 k0 ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0_ne (funext h)
  obtain ⟨k0, hk0_ne⟩ := hk0_ex
  let a : Fin 3 → ℂ := (a0 k0)⁻¹ • a0
  have haK : a ∈ K := K.smul_mem _ ha0K
  have hak0 : a k0 = 1 := by simp [a, inv_mul_cancel₀ hk0_ne]
  -- W = span of gradients of I_poly has finrank ≥ 2
  let grad0 : Poly3 → (Fin 3 → ℂ) := fun p j => ev0Poly (MvPolynomial.pderiv j p)
  let W : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ (grad0 '' (I_poly : Set Poly3))
  have hfinW : 2 ≤ Module.finrank ℂ W := by
    by_contra hlt
    have hle1 : Module.finrank ℂ W ≤ 1 := by omega
    have hspan1 : ∃ w1 : Fin 3 → ℂ, W ≤ Submodule.span ℂ {w1} := by
      by_cases hW0 : W = ⊥
      · exact ⟨0, by rw [hW0]; exact bot_le⟩
      · obtain ⟨w1, hw1W, hw1ne⟩ : ∃ x ∈ W, x ≠ 0 := by
          by_contra h; push Not at h; exact hW0 (eq_bot_iff.mpr h)
        refine ⟨w1, ?_⟩
        have hle_sub : Submodule.span ℂ {w1} ≤ W :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw1W)
        have hfin_sp : Module.finrank ℂ (Submodule.span ℂ {w1}) = 1 :=
          finrank_span_singleton hw1ne
        have heq_sub := Submodule.eq_of_le_of_finrank_le hle_sub (by omega)
        exact heq_sub.symm.le
    obtain ⟨w1, hw1⟩ := hspan1
    let evW1 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x => ∑ j : Fin 3, w1 j * x j
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_le_K : LinearMap.ker evW1 ≤ K := by
      intro x hx p hp
      have hgp : grad0 p ∈ Submodule.span ℂ {w1} := hw1 (Submodule.subset_span ⟨p, hp, rfl⟩)
      rw [Submodule.mem_span_singleton] at hgp
      rcases hgp with ⟨c, hc⟩
      have hdot : ∑ j : Fin 3, grad0 p j * x j = c * evW1 x := by
        rw [← hc]
        simp only [evW1, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      change ∑ j : Fin 3, grad0 p j * x j = 0
      rw [hdot, LinearMap.mem_ker.mp hx, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker evW1
    have hfin3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := Module.finrank_fin_fun ℂ
    have hrng : Module.finrank ℂ (LinearMap.range evW1) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range evW1)
      simpa [Module.finrank_self] using this
    have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker evW1) := by omega
    have hker_le1 : Module.finrank ℂ (LinearMap.ker evW1) ≤ 1 :=
      le_trans (Submodule.finrank_mono hker_le_K) hfinK.le
    omega
  -- Pick u, v ∈ I_poly with grad0 u ≠ 0 and grad0 v ∉ span {grad0 u}
  have hu_ex : ∃ u ∈ I_poly, grad0 u ≠ 0 := by
    by_contra h
    push Not at h
    have hWbot : W = ⊥ := by
      rw [eq_bot_iff]
      apply Submodule.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      exact h p hp
    rw [hWbot, finrank_bot] at hfinW
    omega
  obtain ⟨u, huI, hgu_ne⟩ := hu_ex
  have hv_ex : ∃ v ∈ I_poly, grad0 v ∉ Submodule.span ℂ {grad0 u} := by
    by_contra h
    push Not at h
    have hWle : W ≤ Submodule.span ℂ {grad0 u} :=
      Submodule.span_le.mpr fun _ ⟨p, hp, hp_eq⟩ => hp_eq ▸ h p hp
    have hle1 : Module.finrank ℂ W ≤ 1 :=
      le_trans (Submodule.finrank_mono hWle) (finrank_span_singleton hgu_ne).le
    omega
  obtain ⟨v, hvI, hgv_not⟩ := hv_ex
  -- J0 = Matrix.of ![grad0 u, grad0 v, Pi.single k0 1] has nonzero det
  let G : Fin 3 → Poly3 := ![u, v, MvPolynomial.X k0]
  let J0 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => ev0Poly (MvPolynomial.pderiv j (G i))
  have hJ0_det : J0.det ≠ 0 := by
    intro hdet0
    have hdetT : J0.transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hlin : ∀ j : Fin 3,
        c 0 * grad0 u j + c 1 * grad0 v j + c 2 * (Pi.single k0 (1 : ℂ) : Fin 3 → ℂ) j = 0 := by
      intro j
      have hj := congr_fun hc_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply] at hj
      have h0 : J0 0 j = grad0 u j := rfl
      have h1 : J0 1 j = grad0 v j := rfl
      have h2 : J0 2 j = (Pi.single k0 (1 : ℂ) : Fin 3 → ℂ) j := by
        change ev0Poly (MvPolynomial.pderiv j (MvPolynomial.X k0)) = _
        rw [MvPolynomial.pderiv_X]
        by_cases hjk : j = k0
        · subst hjk; simp
        · simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne (Ne.symm hjk)]
      rw [h0, h1, h2] at hj
      linear_combination hj
    have hc2 : c 2 = 0 := by
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
        congr_arg (· * a j) (hlin j)
      simp only [zero_mul, Finset.sum_const_zero, add_mul, Finset.sum_add_distrib] at hsum
      have hsu : ∑ j : Fin 3, c 0 * grad0 u j * a j = 0 := by
        have : ∑ j : Fin 3, c 0 * grad0 u j * a j = c 0 * ∑ j : Fin 3, grad0 u j * a j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, haK u huI, mul_zero]
      have hsv : ∑ j : Fin 3, c 1 * grad0 v j * a j = 0 := by
        have : ∑ j : Fin 3, c 1 * grad0 v j * a j = c 1 * ∑ j : Fin 3, grad0 v j * a j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, haK v hvI, mul_zero]
      have hsk : ∑ j : Fin 3, c 2 * (Pi.single k0 (1 : ℂ) : Fin 3 → ℂ) j * a j = c 2 := by
        rw [Finset.sum_eq_single k0]
        · simp [hak0]
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro hk; exact absurd (Finset.mem_univ k0) hk
      rw [hsu, hsv, hsk, zero_add, zero_add] at hsum
      exact hsum
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      apply hgv_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c 0 * (c 1)⁻¹), ?_⟩
      funext j
      have hj := hlin j
      rw [hc2, zero_mul, add_zero] at hj
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [h1ne]
      linear_combination -hj
    have hc0 : c 0 = 0 := by
      by_contra h0ne
      apply hgu_ne
      funext j
      have hj := hlin j
      rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left h0ne
    apply hc_ne
    funext i
    fin_cases i <;> assumption
  -- Lift dualMapD a to ψ : SD →ₐ[ℂ] PS1 via FormallySmooth ℂ SD
  obtain ⟨ψ1, hψ0, hψX⟩ := hdualD a haK
  have hFS : Algebra.FormallySmooth ℂ SD :=
    (inferInstance : Algebra.Smooth ℂ SD).formallySmooth
  obtain ⟨ψ, hψ_c0, hψ_c1⟩ := formallySmooth_lift_to_PS1 ψ1
  let α : Fin 3 → PS1 := fun j => ψ (mkSD (MvPolynomial.X j))
  have hα_aeval : ∀ p : Poly3, MvPolynomial.aeval α p = ψ (mkSD p) := by
    intro p
    have hcomp : ψ.comp mkSD = MvPolynomial.aeval α := by
      apply MvPolynomial.algHom_ext
      intro j; simp [α]
    exact (AlgHom.congr_fun hcomp p).symm
  have hα0 : ∀ j, PowerSeries.constantCoeff (α j) = 0 := by
    intro j
    rw [hψ_c0, hψ0]
    change ev0B (algebraMap Poly3 B (MvPolynomial.X j)) = 0
    rw [hev0B_eq]
    fin_cases j <;> simp [ev0Poly]
  have hαk0 : PowerSeries.coeff 1 (α k0) = 1 := by
    rw [hψ_c1, hψX, truncCoeff_mk]
    simp [hak0]
  have hαI : ∀ p : Poly3, algebraMap Poly3 B p ∈ I → MvPolynomial.aeval α p = 0 := by
    intro p hp
    rw [hα_aeval]
    have h0 : mkSD p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [h0, map_zero]
  -- Invert J over PS1 using Matrix.adjugate
  let J : Matrix (Fin 3) (Fin 3) PS1 :=
    Matrix.of fun i j => MvPolynomial.aeval α (MvPolynomial.pderiv j (G i))
  have hJdet_const : PowerSeries.constantCoeff J.det = J0.det := by
    have hmap : J.map PowerSeries.constantCoeff = J0 := by
      ext i j
      simp only [Matrix.map_apply, J, J0, Matrix.of_apply, constantCoeff_aeval_PS1]
      have h0eq : (fun l => PowerSeries.constantCoeff (α l)) = ![0, 0, 0] := by
        funext l; rw [hα0 l]; fin_cases l <;> rfl
      rw [h0eq]; rfl
    have hdet := RingHom.map_det PowerSeries.constantCoeff J
    rw [RingHom.mapMatrix_apply, hmap] at hdet
    exact hdet
  have hJdet_unit : IsUnit J.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hJdet_const]
    exact Ne.isUnit hJ0_det
  let Jinv : Matrix (Fin 3) (Fin 3) PS1 := ((hJdet_unit.unit⁻¹ : PS1ˣ) : PS1) • J.adjugate
  have hinv_mul : ((hJdet_unit.unit⁻¹ : PS1ˣ) : PS1) * J.det = 1 := by
    change (hJdet_unit.unit⁻¹ : PS1ˣ).val * hJdet_unit.unit.val = 1
    exact Units.inv_mul hJdet_unit.unit
  have hJinv_R : J * Jinv = 1 := by
    dsimp only [Jinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hinv_mul, one_smul]
  have hJinv_L : Jinv * J = 1 := by
    dsimp only [Jinv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hinv_mul, one_smul]
  exact ⟨u, v, k0, α, Jinv, huI, hvI, hα0, hαk0, hαI, hJinv_R, hJinv_L⟩

/-! ### Module 6: Surjectivity of Strict Transforms and Properness along a Blow-up Chain -/

abbrev K0 : Type := FractionRing SurfRing

private noncomputable def polyToK0 : Poly3 →ₐ[ℂ] K0 :=
  (IsScalarTower.toAlgHom ℂ SurfRing K0).comp (Ideal.Quotient.mkₐ ℂ fIdeal)

private noncomputable def liftDerivToK0Fun (d : Derivation ℂ SurfRing K0) (z : K0) : K0 :=
  Localization.liftOn z
    (fun a b => (d a * algebraMap SurfRing K0 b.1 -
      algebraMap SurfRing K0 a * d b.1) / (algebraMap SurfRing K0 b.1) ^ 2)
    (fun {a1 a2 b1 b2} h => by
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨c, hc⟩
      have hb1 : algebraMap SurfRing K0 b1.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b1.2
      have hb2 : algebraMap SurfRing K0 b2.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b2.2
      have hrel : a1 * b2.1 = a2 * b1.1 := by
        have hc' : c.1 * (a1 * b2.1) = c.1 * (a2 * b1.1) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hc
        exact mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) hc'
      have hsmK : ∀ (r : SurfRing) (w : K0), r • w = algebraMap SurfRing K0 r * w :=
        fun r w => Algebra.smul_def r w
      have hd := congr_arg d hrel
      simp only [Derivation.leibniz, hsmK] at hd
      have hrelK : algebraMap SurfRing K0 a1 * algebraMap SurfRing K0 b2.1 =
          algebraMap SurfRing K0 a2 * algebraMap SurfRing K0 b1.1 := by
        simpa [map_mul] using congr_arg (algebraMap SurfRing K0) hrel
      field_simp [hb1, hb2]
      linear_combination
        algebraMap SurfRing K0 b1.1 * algebraMap SurfRing K0 b2.1 * hd -
        (d b2.1 * algebraMap SurfRing K0 b1.1 + d b1.1 * algebraMap SurfRing K0 b2.1) * hrelK)

private lemma liftDerivToK0Fun_mk (d : Derivation ℂ SurfRing K0) (a : SurfRing)
    (b : nonZeroDivisors SurfRing) :
    liftDerivToK0Fun d (Localization.mk a b) =
      (d a * algebraMap SurfRing K0 b.1 - algebraMap SurfRing K0 a * d b.1) /
        (algebraMap SurfRing K0 b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b

private noncomputable def liftDerivToK0 (d : Derivation ℂ SurfRing K0) : Derivation ℂ K0 K0 := by
  have hsmK : ∀ (r : SurfRing) (w : K0), r • w = algebraMap SurfRing K0 r * w :=
    fun r w => Algebra.smul_def r w
  have hfn_add : ∀ x y : K0, liftDerivToK0Fun d (x + y) =
      liftDerivToK0Fun d x + liftDerivToK0Fun d y := by
    intro x y
    refine Localization.induction_on₂ x y ?_
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [Localization.add_mk, liftDerivToK0Fun_mk, liftDerivToK0Fun_mk, liftDerivToK0Fun_mk]
    have hb1 : algebraMap SurfRing K0 b1.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b1.2
    have hb2 : algebraMap SurfRing K0 b2.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b2.2
    simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, hsmK]
    field_simp [hb1, hb2]
    ring
  have hfn_smul : ∀ (c : ℂ) (x : K0),
      liftDerivToK0Fun d (c • x) = c • liftDerivToK0Fun d x := by
    intro c x
    refine Localization.induction_on x ?_
    rintro ⟨a, b⟩
    have hsm : c • Localization.mk a b = Localization.mk (c • a) b := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ SurfRing K0]
      change Localization.mk (algebraMap ℂ SurfRing c) 1 * Localization.mk a b = _
      rw [Localization.mk_mul, one_mul, ← Algebra.smul_def]
    rw [hsm, liftDerivToK0Fun_mk, liftDerivToK0Fun_mk]
    have hb : algebraMap SurfRing K0 b.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hca : algebraMap SurfRing K0 (c • a) = algebraMap ℂ K0 c * algebraMap SurfRing K0 a := by
      rw [Algebra.smul_def c a, map_mul, ← IsScalarTower.algebraMap_apply ℂ SurfRing K0]
    rw [d.map_smul, hca]
    simp only [Algebra.smul_def]
    field_simp [hb]
  have hfn_leib : ∀ x y : K0,
      liftDerivToK0Fun d (x * y) = x * liftDerivToK0Fun d y + y * liftDerivToK0Fun d x := by
    intro x y
    refine Localization.induction_on₂ x y ?_
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [Localization.mk_mul, liftDerivToK0Fun_mk, liftDerivToK0Fun_mk, liftDerivToK0Fun_mk]
    have hb1 : algebraMap SurfRing K0 b1.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b1.2
    have hb2 : algebraMap SurfRing K0 b2.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b2.2
    have hmk_div : ∀ (a : SurfRing) (b : nonZeroDivisors SurfRing),
        algebraMap SurfRing K0 b.1 ≠ 0 →
        Localization.mk a b = algebraMap SurfRing K0 a / algebraMap SurfRing K0 b.1 := by
      intro a b hbn
      rw [eq_div_iff hbn]
      change Localization.mk a b * Localization.mk b.1 1 = Localization.mk a 1
      rw [Localization.mk_mul, mul_one]
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
    rw [hmk_div a1 b1 hb1, hmk_div a2 b2 hb2]
    simp only [Submonoid.coe_mul, map_mul, Derivation.leibniz, hsmK]
    field_simp [hb1, hb2]
    ring
  exact
    { toFun := liftDerivToK0Fun d
      map_add' := hfn_add
      map_smul' := hfn_smul
      map_one_eq_zero' := by
        change liftDerivToK0Fun d (1 : K0) = 0
        have h1 : (1 : K0) = Localization.mk 1 1 :=
          (map_one (algebraMap SurfRing K0)).symm.trans
            (Localization.mk_one_eq_algebraMap (1 : SurfRing)).symm
        rw [h1, liftDerivToK0Fun_mk, Derivation.map_one_eq_zero]
        simp
      leibniz' := fun x y => by
        change liftDerivToK0Fun d (x * y) =
          x • liftDerivToK0Fun d y + y • liftDerivToK0Fun d x
        rw [hfn_leib]
        simp [smul_eq_mul] }

private lemma liftDerivToK0_apply_algebraMap (d : Derivation ℂ SurfRing K0) (a : SurfRing) :
    liftDerivToK0 d (algebraMap SurfRing K0 a) = d a := by
  change liftDerivToK0Fun d (Localization.mk a 1) = d a
  rw [liftDerivToK0Fun_mk, Submonoid.coe_one, map_one, Derivation.map_one_eq_zero]
  simp

private lemma exists_two_linIndep_derivations_K0 :
    ∃ (δ1 δ2 : Derivation ℂ K0 K0),
      ∀ c1 c2 : K0, c1 • δ1 + c2 • δ2 = 0 → c1 = 0 ∧ c2 = 0 := by
  let xK : K0 := polyToK0 (MvPolynomial.X 0)
  let yK : K0 := polyToK0 (MvPolynomial.X 1)
  let zK : K0 := polyToK0 (MvPolynomial.X 2)
  let wK : K0 := yK ^ 2 - zK ^ 3
  have hxK : xK ≠ 0 := by
    change algebraMap SurfRing K0 xSurf ≠ 0
    intro h0
    exact xSurf_ne_zero (IsFractionRing.injective SurfRing K0 (by simpa using h0))
  -- Helper building a derivation on SurfRing from a vector v : Fin 3 → K0 annihilating ∇fPoly
  have buildDeriv : ∀ (v : Fin 3 → K0),
      ∑ j : Fin 3, polyToK0 (MvPolynomial.pderiv j fPoly) * v j = 0 →
      ∃ δ : Derivation ℂ K0 K0, ∀ j : Fin 3, δ (polyToK0 (MvPolynomial.X j)) = v j := by
    intro v hv
    let dPoly : Poly3 → K0 := fun p => ∑ j : Fin 3, polyToK0 (MvPolynomial.pderiv j p) * v j
    have hdPoly_leib : ∀ p q : Poly3,
        dPoly (p * q) = polyToK0 p * dPoly q + polyToK0 q * dPoly p := by
      intro p q
      dsimp only [dPoly]
      have hterm : ∀ j : Fin 3,
          polyToK0 (MvPolynomial.pderiv j (p * q)) * v j =
            polyToK0 p * (polyToK0 (MvPolynomial.pderiv j q) * v j) +
            polyToK0 q * (polyToK0 (MvPolynomial.pderiv j p) * v j) := fun j => by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdPoly_I : ∀ p ∈ fIdeal, dPoly p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [hdPoly_leib]
      have hfK : polyToK0 fPoly = 0 := by
        change algebraMap SurfRing K0 (Ideal.Quotient.mk fIdeal fPoly) = 0
        rw [show Ideal.Quotient.mk fIdeal fPoly = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      rw [hfK, zero_mul, zero_add]
      have : dPoly fPoly = 0 := hv
      rw [this, mul_zero]
    let dSurfFun : SurfRing → K0 := Quotient.lift dPoly fun a b hab => by
      have hsub : a - b ∈ fIdeal := Ideal.Quotient.eq.mp (Quotient.sound hab)
      have h0 : dPoly (a - b) = 0 := hdPoly_I (a - b) hsub
      have hlin : dPoly (a - b) = dPoly a - dPoly b := by
        dsimp only [dPoly]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_sub, map_sub, sub_mul]
      exact sub_eq_zero.mp (hlin ▸ h0)
    have hdSurf_mk : ∀ p : Poly3, dSurfFun (Ideal.Quotient.mk fIdeal p) = dPoly p := fun _ => rfl
    let dSurf : Derivation ℂ SurfRing K0 :=
      { toFun := dSurfFun
        map_add' := fun x y => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← map_add, hdSurf_mk, hdSurf_mk, hdSurf_mk]
          dsimp only [dPoly]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_add, map_add, add_mul]
        map_smul' := fun c x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          have hsm : c • Ideal.Quotient.mk fIdeal p = Ideal.Quotient.mk fIdeal (c • p) := rfl
          rw [hsm, hdSurf_mk, hdSurf_mk]
          dsimp only [dPoly, RingHom.id_apply]
          rw [Algebra.smul_def c (∑ j : Fin 3, polyToK0 (MvPolynomial.pderiv j p) * v j),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [(MvPolynomial.pderiv j).map_smul, map_smul, Algebra.smul_def]; ring
        map_one_eq_zero' := by
          change dSurfFun (Ideal.Quotient.mk fIdeal 1) = 0
          rw [hdSurf_mk]
          dsimp only [dPoly]
          refine Finset.sum_eq_zero fun j _ => by
            rw [Derivation.map_one_eq_zero, map_zero, zero_mul]
        leibniz' := fun x y => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
          change dSurfFun (Ideal.Quotient.mk fIdeal p * Ideal.Quotient.mk fIdeal q) =
            Ideal.Quotient.mk fIdeal p • dSurfFun (Ideal.Quotient.mk fIdeal q) +
            Ideal.Quotient.mk fIdeal q • dSurfFun (Ideal.Quotient.mk fIdeal p)
          rw [← map_mul, hdSurf_mk, hdSurf_mk, hdSurf_mk, hdPoly_leib]
          dsimp only [polyToK0, AlgHom.coe_comp, Function.comp_apply,
            IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
          exact congr_arg₂ (· + ·)
            (Algebra.smul_def (Ideal.Quotient.mk fIdeal p) (dPoly q)).symm
            (Algebra.smul_def (Ideal.Quotient.mk fIdeal q) (dPoly p)).symm }
    refine ⟨liftDerivToK0 dSurf, fun j => ?_⟩
    change liftDerivToK0 dSurf
        (algebraMap SurfRing K0 (Ideal.Quotient.mk fIdeal (MvPolynomial.X j))) =
      v j
    rw [liftDerivToK0_apply_algebraMap]
    change dSurfFun (Ideal.Quotient.mk fIdeal (MvPolynomial.X j)) = v j
    rw [hdSurf_mk]
    dsimp only [dPoly]
    rw [Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_X_self, map_one, one_mul]
    · intro i _ hij; rw [MvPolynomial.pderiv_X_of_ne hij.symm, map_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hp0 : polyToK0 (MvPolynomial.pderiv (0 : Fin 3) fPoly) = 2 * xK := by
    have : MvPolynomial.pderiv (0 : Fin 3) fPoly = 2 * MvPolynomial.X 0 := by
      simp [fPoly, MvPolynomial.pderiv_X]
    rw [this, map_mul, map_ofNat]
  have hp1 : polyToK0 (MvPolynomial.pderiv (1 : Fin 3) fPoly) = -(6 * yK * wK ^ 2) := by
    have : MvPolynomial.pderiv (1 : Fin 3) fPoly =
        -(6 * MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ^ 2) := by
      simp [fPoly, MvPolynomial.pderiv_X]; ring
    rw [this]
    simp only [map_neg, map_mul, map_pow, map_sub, map_ofNat, yK, zK, wK]
  have hp2 : polyToK0 (MvPolynomial.pderiv (2 : Fin 3) fPoly) = 9 * zK ^ 2 * wK ^ 2 := by
    have : MvPolynomial.pderiv (2 : Fin 3) fPoly =
        9 * MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 3) ^ 2 := by
      simp [fPoly, MvPolynomial.pderiv_X]; ring
    rw [this]
    simp only [map_mul, map_pow, map_sub, map_ofNat, yK, zK, wK]
  obtain ⟨δ1, hδ1⟩ := buildDeriv ![3 * yK * wK ^ 2 / xK, 1, 0] (by
    rw [Fin.sum_univ_three, hp0, hp1, hp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hxK]
    ring)
  obtain ⟨δ2, hδ2⟩ := buildDeriv ![-(9 * zK ^ 2 * wK ^ 2 / (2 * xK)), 0, 1] (by
    rw [Fin.sum_univ_three, hp0, hp1, hp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h2K : (2 : K0) ≠ 0 := by
      rw [show (2 : K0) = algebraMap ℂ K0 2 from (map_ofNat _ 2).symm,
        show (0 : K0) = algebraMap ℂ K0 0 from (map_zero _).symm]
      exact (algebraMap ℂ K0).injective.ne (by norm_num : (2 : ℂ) ≠ 0)
    field_simp [hxK, h2K]
    ring)
  refine ⟨δ1, δ2, fun c1 c2 h0 => ?_⟩
  have hy := congr_arg (fun δ : Derivation ℂ K0 K0 => δ yK) h0
  have hz := congr_arg (fun δ : Derivation ℂ K0 K0 => δ zK) h0
  simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.zero_apply, smul_eq_mul,
    yK, zK, hδ1 1, hδ2 1, hδ1 2, hδ2 2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy hz
  exact ⟨by linear_combination hy, by linear_combination hz⟩

private lemma scheme_appLE_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (h1 : V ≤ g ⁻¹ᵁ U) (h2 : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V h1 ≫ f.appLE V W h2 = (f ≫ g).appLE U W (fun _ hx => h1 (h2 hx)) := by
  dsimp only [Scheme.Hom.appLE]
  have hnat := f.naturality (homOfLE h1).op
  have hcomp : ∀ y : Γ(Z, U), (((f ≫ g).app U).hom y) = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom y) :=
    fun _ => rfl
  apply CommRingCat.hom_ext
  ext x
  change (X.presheaf.map (homOfLE h2).op).hom
      ((f.app V).hom ((Y.presheaf.map (homOfLE h1).op).hom ((g.app U).hom x))) =
    (X.presheaf.map (homOfLE (fun _ hy => h1 (h2 hy))).op).hom (((f ≫ g).app U).hom x)
  have h1x := congr_arg (fun m : Γ(Y, g ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ V) => m.hom ((g.app U).hom x)) hnat
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1x
  rw [h1x, hcomp]
  have hmap : X.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE h1)).op ≫
      X.presheaf.map (homOfLE h2).op =
      X.presheaf.map (homOfLE (fun _ hy => h1 (h2 hy)) : W ⟶ f ⁻¹ᵁ (g ⁻¹ᵁ U)).op :=
    (CategoryTheory.Functor.map_comp X.presheaf _ _).symm
  exact congr_arg
    (fun m : Γ(X, f ⁻¹ᵁ (g ⁻¹ᵁ U)) ⟶ Γ(X, W) => m.hom ((f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x)))
    hmap

private lemma appLE_top_eq_app {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.app ⊤ := by
  change f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl = f.app ⊤
  exact Scheme.Hom.appLE_eq_app f

private lemma not_subset_smooth_curve {X₁ S₁ D : Scheme.{0}}
    {π_prev : X₁ ⟶ X0} {iS₁ : S₁ ⟶ X₁} {f_prev : S₁ ⟶ S0}
    [IsClosedImmersion iS₁] [IsReduced S₁] [IrreducibleSpace S₁]
    (hcomm : f_prev ≫ iS0 = iS₁ ≫ π_prev)
    {W₀ : S0.Opens} (hW₀ : Nonempty W₀) (hiso : IsIso (f_prev ∣_ W₀))
    (iD : D ⟶ X₁) [IsClosedImmersion iD] [SmoothOfRelativeDimension 1 (iD ≫ π_prev ≫ sX0)] :
    ¬ Set.range iS₁.base ⊆ Set.range iD.base := by
  intro hsub
  have : IsIntegral S₁ := isIntegral_of_irreducibleSpace_of_isReduced S₁
  -- Step 1: Show iD.ker ≤ iS₁.ker using IsReduced S₁, hence iS₁ factors through iD
  have hker_le : iD.ker ≤ iS₁.ker := by
    intro U
    have hzl : ∀ x ∈ U.1, x ∈ X₁.zeroLocus (U := U.1) (iS₁.ker.ideal U) →
        x ∈ X₁.zeroLocus (U := U.1) (iD.ker.ideal U) := by
      intro x hxU hx
      have hxS : x ∈ (iS₁.ker.support : Set X₁) :=
        (iS₁.ker.mem_support_iff_of_mem (U := U) hxU).mpr hx
      rw [Scheme.Hom.support_ker, iS₁.isClosedEmbedding.isClosed_range.closure_eq] at hxS
      have hxD : x ∈ (iD.ker.support : Set X₁) := by
        rw [Scheme.Hom.support_ker, iD.isClosedEmbedding.isClosed_range.closure_eq]
        exact hsub hxS
      exact (iD.ker.mem_support_iff_of_mem (U := U) hxU).mp hxD
    have hprime_zl : PrimeSpectrum.zeroLocus (iS₁.ker.ideal U : Set Γ(X₁, U.1)) ⊆
        PrimeSpectrum.zeroLocus (iD.ker.ideal U : Set Γ(X₁, U.1)) := by
      intro q hq
      let x : X₁ := U.2.fromSpec.base q
      have hxU : x ∈ U.1 := by
        show x ∈ (U.1 : Set X₁)
        rw [← U.2.range_fromSpec]
        exact ⟨q, rfl⟩
      have hmem_iff : ∀ r : Γ(X₁, U.1), x ∈ X₁.basicOpen r ↔ r ∉ q.asIdeal := fun r => by
        change q ∈ U.2.fromSpec ⁻¹ᵁ X₁.basicOpen r ↔ _
        rw [U.2.fromSpec_preimage_basicOpen r]
        rfl
      have hxS : x ∈ X₁.zeroLocus (U := U.1) (iS₁.ker.ideal U) := by
        rw [Scheme.mem_zeroLocus_iff]
        intro r hr
        rw [hmem_iff r]
        exact fun hnot => hnot (hq hr)
      have hxD := hzl x hxU hxS
      rw [Scheme.mem_zeroLocus_iff] at hxD
      intro r hr
      by_contra hnot
      exact hxD r hr ((hmem_iff r).mpr hnot)
    rw [PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hprime_zl
    have hrad : (iS₁.ker.ideal U).radical = iS₁.ker.ideal U := by
      apply le_antisymm _ Ideal.le_radical
      intro r ⟨m, hm⟩
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hm ⊢
      rw [map_pow] at hm
      exact IsReduced.eq_zero _ ⟨m, hm⟩
    rwa [hrad] at hprime_zl
  let jSD : S₁ ⟶ D := IsClosedImmersion.lift iD iS₁ hker_le
  have hjSD_fac : jSD ≫ iD = iS₁ := IsClosedImmersion.lift_fac iD iS₁ hker_le
  have : IsClosedImmersion jSD := by
    have : IsClosedImmersion (jSD ≫ iD) := by rw [hjSD_fac]; infer_instance
    exact IsClosedImmersion.of_comp jSD iD
  -- Step 2: Map genericPoint S₁ to d1 : D and pick standard smooth affine open V_D ∋ d1
  have hη0_mem : genericPoint S0 ∈ W₀ :=
    ((genericPoint_spec S0).mem_open_set_iff W₀.isOpen).mpr (by simpa using hW₀)
  let η1_sub : (f_prev ⁻¹ᵁ W₀).toScheme :=
    (asIso (f_prev ∣_ W₀)).inv.base ⟨genericPoint S0, hη0_mem⟩
  let η1 : S₁ := η1_sub.1
  have hf_η1_sub : (f_prev ∣_ W₀).base η1_sub = ⟨genericPoint S0, hη0_mem⟩ := by
    dsimp only [η1_sub]
    have hcomp := congr_arg (fun g : W₀.toScheme ⟶ W₀.toScheme => g.base ⟨genericPoint S0, hη0_mem⟩)
      (asIso (f_prev ∣_ W₀)).inv_hom_id
    exact hcomp
  have hIrr_W1 : IrreducibleSpace (f_prev ⁻¹ᵁ W₀).toScheme := by
    have hne : (f_prev ⁻¹ᵁ W₀ : Set S₁).Nonempty := ⟨η1, η1_sub.2⟩
    have hpre : IsPreirreducible (f_prev ⁻¹ᵁ W₀ : Set S₁) :=
      (IrreducibleSpace.isIrreducible_univ S₁).isPreirreducible.open_subset
        (f_prev ⁻¹ᵁ W₀).isOpen (Set.subset_univ _)
    exact isIrreducible_iff_irreducibleSpace.mp ⟨hne, hpre⟩
  have hη1_eq : η1 = genericPoint S₁ := by
    have hgen_W0 : genericPoint W₀.toScheme = ⟨genericPoint S0, hη0_mem⟩ :=
      Subtype.ext (genericPoint_eq_of_isOpenImmersion W₀.ι)
    have hgen_W1 : genericPoint (f_prev ⁻¹ᵁ W₀).toScheme = η1_sub := by
      exact (genericPoint_eq_of_isOpenImmersion (asIso (f_prev ∣_ W₀)).inv).symm.trans
        (congr_arg (asIso (f_prev ∣_ W₀)).inv.base hgen_W0)
    have hgen_S1 : (f_prev ⁻¹ᵁ W₀).ι.base (genericPoint (f_prev ⁻¹ᵁ W₀).toScheme) =
        genericPoint S₁ :=
      genericPoint_eq_of_isOpenImmersion (f_prev ⁻¹ᵁ W₀).ι
    rw [← hgen_S1, hgen_W1]
    rfl
  have hfη_gen : f_prev.base (genericPoint S₁) = genericPoint S0 := by
    rw [← hη1_eq]
    have h1 := morphismRestrict_base_coe f_prev W₀ η1_sub
    rw [hf_η1_sub] at h1
    exact h1.symm
  let d1 : D := jSD.base η1
  obtain ⟨U_C, hUC_aff, V_D, hVD_aff, hd1_VD, e_VD, hsm_VD⟩ :=
    (inferInstance : SmoothOfRelativeDimension 1
      (iD ≫ π_prev ≫ sX0)).exists_isStandardSmoothOfRelativeDimension d1
  -- U_C = ⊤ because SpecC = Spec ℂ is a singleton
  have hUC_top : U_C = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hbotC : ∀ y : PrimeSpectrum ℂ, y.asIdeal = ⊥ := fun y =>
      eq_bot_iff.mpr fun a ha => by
        by_contra ha0
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (Ne.isUnit ha0))
    have hx_eq : x = (iD ≫ π_prev ≫ sX0).base d1 := by
      apply PrimeSpectrum.ext
      exact (hbotC x).trans (hbotC ((iD ≫ π_prev ≫ sX0).base d1)).symm
    rw [hx_eq]
    exact e_VD hd1_VD
  subst hUC_top
  -- Step 3: Build ℂ-algebra isomorphism S₁.functionField ≃+* K0 and ρ : Γ(D, V_D) →+* K0
  have hS1_aff : IsAffineOpen (jSD ⁻¹ᵁ V_D) := hVD_aff.preimage jSD
  have hη1_mem : η1 ∈ jSD ⁻¹ᵁ V_D := hd1_VD
  have : Nonempty (jSD ⁻¹ᵁ V_D) := ⟨⟨η1, hη1_mem⟩⟩
  have : Nonempty (⊤ : S0.Opens) := ⟨⟨p0S, trivial⟩⟩
  have hfrac_S1 : IsFractionRing Γ(S₁, jSD ⁻¹ᵁ V_D) S₁.functionField :=
    functionField_isFractionRing_of_isAffineOpen S₁ (jSD ⁻¹ᵁ V_D) hS1_aff
  -- Show f_prev.stalkMap (genericPoint S₁) is an isomorphism using morphismRestrict_ι
  have hiso_stalk_f : IsIso (f_prev.stalkMap (genericPoint S₁)) := by
    have h1 : IsIso (f_prev.stalkMap η1) := by
      have hcomp_stalk :
          f_prev.stalkMap ((f_prev ⁻¹ᵁ W₀).ι.base η1_sub) ≫ (f_prev ⁻¹ᵁ W₀).ι.stalkMap η1_sub =
          ((f_prev ⁻¹ᵁ W₀).ι ≫ f_prev).stalkMap η1_sub :=
        (Scheme.Hom.stalkMap_comp (f_prev ⁻¹ᵁ W₀).ι f_prev η1_sub).symm
      have hiso_W0_stalk : IsIso (W₀.ι.stalkMap ((f_prev ∣_ W₀).base η1_sub)) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      have hiso_res_stalk : IsIso ((f_prev ∣_ W₀).stalkMap η1_sub) :=
        ((isIso_iff_isIso_stalkMap (f_prev ∣_ W₀)).mp hiso).2 _
      have hiso_W1_stalk : IsIso ((f_prev ⁻¹ᵁ W₀).ι.stalkMap η1_sub) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      have hrhs_iso : IsIso (((f_prev ⁻¹ᵁ W₀).ι ≫ f_prev).stalkMap η1_sub) := by
        rw [← morphismRestrict_ι f_prev W₀, Scheme.Hom.stalkMap_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_W0_stalk hiso_res_stalk
      have hlhs_iso : IsIso (f_prev.stalkMap η1 ≫ (f_prev ⁻¹ᵁ W₀).ι.stalkMap η1_sub) := by
        change IsIso (f_prev.stalkMap ((f_prev ⁻¹ᵁ W₀).ι.base η1_sub) ≫
          (f_prev ⁻¹ᵁ W₀).ι.stalkMap η1_sub)
        rw [hcomp_stalk]
        exact hrhs_iso
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f_prev.stalkMap η1)
        ((f_prev ⁻¹ᵁ W₀).ι.stalkMap η1_sub) hiso_W1_stalk hlhs_iso
    rwa [← hη1_eq]
  let iso_S0_S1 : S0.functionField ≅ S₁.functionField :=
    eqToIso (congr_arg S0.presheaf.stalk hfη_gen.symm) ≪≫ asIso (f_prev.stalkMap (genericPoint S₁))
  -- Ring isomorphism S0.functionField ≃+* K0 (both are fraction rings of SurfRing)
  let _alg_Surf_S0 : Algebra SurfRing S0.functionField :=
    ((S0.germToFunctionField ⊤).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of SurfRing)).inv.hom).toAlgebra
  have hfrac_S0 : IsFractionRing SurfRing S0.functionField := by
    have htop := functionField_isFractionRing_of_isAffineOpen S0 ⊤ (isAffineOpen_top S0)
    let eΓ : SurfRing ≃+* Γ(S0, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of SurfRing)).symm.commRingCatIsoToRingEquiv
    have hcomp_alg : ∀ r : SurfRing,
        algebraMap SurfRing S0.functionField r =
          algebraMap Γ(S0, ⊤) S0.functionField (eΓ r) := fun _ => rfl
    exact
      { map_units := fun y => by
          have hy : eΓ y.1 ∈ nonZeroDivisors Γ(S0, ⊤) := by
            rw [mem_nonZeroDivisors_iff]
            have h0 := nonZeroDivisors.ne_zero y.2
            have hright : ∀ b : Γ(S0, ⊤), b * eΓ y.1 = 0 → b = 0 := fun b hb => by
              apply eΓ.symm.injective
              rw [map_zero]
              have h1 : y.1 * eΓ.symm b = 0 := by
                apply eΓ.injective
                rw [map_mul, eΓ.apply_symm_apply, map_zero, mul_comm]
                exact hb
              exact (mul_eq_zero.mp h1).resolve_left h0
            exact ⟨fun b hb => hright b (mul_comm (eΓ y.1) b ▸ hb), hright⟩
          rw [hcomp_alg]
          exact IsLocalization.map_units S0.functionField ⟨eΓ y.1, hy⟩
        surj := fun z => by
          obtain ⟨⟨a, b, hb⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Γ(S0, ⊤)) z
          have hb' : eΓ.symm b ∈ nonZeroDivisors SurfRing := by
            rw [mem_nonZeroDivisors_iff]
            have hright : ∀ r : SurfRing, r * eΓ.symm b = 0 → r = 0 := fun r hr => by
              apply eΓ.injective
              rw [map_zero]
              have h1 : eΓ r * b = 0 := by
                rw [← eΓ.apply_symm_apply b, ← map_mul, hr, map_zero]
              exact (mem_nonZeroDivisors_iff.mp hb).2 (eΓ r) h1
            exact ⟨fun r hr => hright r (mul_comm (eΓ.symm b) r ▸ hr), hright⟩
          refine ⟨⟨eΓ.symm a, ⟨eΓ.symm b, hb'⟩⟩, ?_⟩
          dsimp only
          rw [hcomp_alg, hcomp_alg, eΓ.apply_symm_apply, eΓ.apply_symm_apply]
          exact hz
        exists_of_eq := fun {x y} hxy => by
          rw [hcomp_alg, hcomp_alg] at hxy
          obtain ⟨⟨c, hc⟩, hce⟩ := IsLocalization.exists_of_eq (M := nonZeroDivisors Γ(S0, ⊤)) hxy
          have hc' : eΓ.symm c ∈ nonZeroDivisors SurfRing := by
            rw [mem_nonZeroDivisors_iff]
            have hright : ∀ r : SurfRing, r * eΓ.symm c = 0 → r = 0 := fun r hr => by
              apply eΓ.injective
              rw [map_zero]
              exact (mem_nonZeroDivisors_iff.mp hc).2 (eΓ r)
                (by rw [← eΓ.apply_symm_apply c, ← map_mul, hr, map_zero])
            exact ⟨fun r hr => hright r (mul_comm (eΓ.symm c) r ▸ hr), hright⟩
          refine ⟨⟨eΓ.symm c, hc'⟩, ?_⟩
          apply eΓ.injective
          simpa [map_mul] using hce }
  let eK0 : S₁.functionField ≃+* K0 :=
    iso_S0_S1.symm.commRingCatIsoToRingEquiv.trans
      (IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors SurfRing)
        (T := nonZeroDivisors SurfRing) S0.functionField K0
        (RingEquiv.refl SurfRing) (by ext x; simp))
  -- Build ρ : Γ(D, V_D) →+* K0
  let ρ_hom : Γ(D, V_D) →+* K0 :=
    eK0.toRingHom.comp
      ((S₁.germToFunctionField (jSD ⁻¹ᵁ V_D)).hom.comp (jSD.app V_D).hom)
  -- Check ρ_hom agrees with the ℂ-algebra structure from (iD ≫ π_prev ≫ sX0).appLE ⊤ V_D e_VD
  let φC : ℂ →+* Γ(D, V_D) :=
    ((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D e_VD).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let _algVD : Algebra ℂ Γ(D, V_D) := φC.toAlgebra
  have hsm_alg : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Γ(D, V_D) := by
    have h1 : RingHom.IsStandardSmoothOfRelativeDimension 1 φC := by
      have hres := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)
      exact hres.2 _ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv hsm_VD
    exact h1
  have hρ_comm : ∀ c : ℂ, ρ_hom (algebraMap ℂ Γ(D, V_D) c) = algebraMap ℂ K0 c := by
    intro c
    let gD : D ⟶ SpecC := iD ≫ π_prev ≫ sX0
    have hcomp_eq : jSD ≫ gD = f_prev ≫ iS0 ≫ sX0 := by
      dsimp only [gD]
      rw [← Category.assoc jSD iD, hjSD_fac, ← Category.assoc iS₁, ← hcomm, Category.assoc]
    have hfac_C : gD.appLE ⊤ V_D e_VD ≫ jSD.app V_D =
        (f_prev ≫ iS0 ≫ sX0).appLE ⊤ (jSD ⁻¹ᵁ V_D) (le_top) := by
      rw [← hcomp_eq, Scheme.Hom.app_eq_appLE jSD]
      exact scheme_appLE_comp jSD gD e_VD le_rfl
    have h1 : (jSD.app V_D).hom (φC c) =
        ((f_prev ≫ iS0 ≫ sX0).appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
      have := congr_arg (fun g : Γ(SpecC, ⊤) ⟶ Γ(S₁, jSD ⁻¹ᵁ V_D) =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) hfac_C
      simpa [φC, gD] using this
    dsimp only [ρ_hom, RingHom.comp_apply, Algebra.algebraMap_self]
    change eK0 ((S₁.germToFunctionField (jSD ⁻¹ᵁ V_D)).hom ((jSD.app V_D).hom (φC c))) = _
    rw [h1]
    have hst_c : (S₁.germToFunctionField (jSD ⁻¹ᵁ V_D)).hom
        (((f_prev ≫ iS0 ≫ sX0).appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) =
        iso_S0_S1.hom.hom
          ((S0.germToFunctionField ⊤).hom
            (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) := by
      have hgerm : (f_prev ≫ iS0 ≫ sX0).appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top ≫
          S₁.germToFunctionField (jSD ⁻¹ᵁ V_D) =
          (iS0 ≫ sX0).app ⊤ ≫ f_prev.app ⊤ ≫
            S₁.presheaf.germ ⊤ (genericPoint S₁) trivial := by
        let gS : S0 ⟶ SpecC := iS0 ≫ sX0
        have hcomp_S : (f_prev ≫ gS).appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top =
            gS.appLE ⊤ ⊤ le_top ≫ f_prev.appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top :=
          (scheme_appLE_comp f_prev gS le_top le_top).symm
        change (f_prev ≫ gS).appLE ⊤ (jSD ⁻¹ᵁ V_D) le_top ≫ S₁.germToFunctionField (jSD ⁻¹ᵁ V_D) =
          gS.app ⊤ ≫ f_prev.app ⊤ ≫ S₁.presheaf.germ ⊤ (genericPoint S₁) trivial
        rw [hcomp_S]
        have hgS_top : gS.appLE ⊤ ⊤ le_top = gS.app ⊤ := Scheme.Hom.appLE_eq_app gS
        rw [hgS_top]
        apply CommRingCat.hom_ext
        ext x
        dsimp only [Scheme.Hom.appLE, Scheme.germToFunctionField, CommRingCat.hom_comp,
          RingHom.comp_apply]
        exact congr_arg
          (fun m : Γ(S₁, f_prev ⁻¹ᵁ ⊤) ⟶ S₁.functionField =>
            m.hom ((f_prev.app ⊤).hom ((gS.app ⊤).hom x)))
          (TopCat.Presheaf.germ_res S₁.presheaf
            (homOfLE le_top : jSD ⁻¹ᵁ V_D ⟶ f_prev ⁻¹ᵁ ⊤) (genericPoint S₁) _)
      have hgerms := congr_arg (fun g : Γ(SpecC, ⊤) ⟶ S₁.functionField =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) hgerm
      dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgerms
      rw [hgerms]
      have hstalk_f : f_prev.app ⊤ ≫ S₁.presheaf.germ ⊤ (genericPoint S₁) trivial =
          S0.presheaf.germ ⊤ (genericPoint S0) trivial ≫ iso_S0_S1.hom := by
        dsimp only [iso_S0_S1, Iso.trans_hom, asIso_hom]
        have hg := Scheme.Hom.germ_stalkMap f_prev ⊤ (genericPoint S₁) trivial
        have h1 : S0.presheaf.germ ⊤ (genericPoint S0) trivial ≫
            (eqToIso (congr_arg S0.presheaf.stalk hfη_gen.symm)).hom =
            S0.presheaf.germ ⊤ (f_prev.base (genericPoint S₁)) trivial := by
          generalize hfη_gen = heq
          revert heq
          generalize genericPoint S0 = y0
          rintro rfl
          simp
        rw [← Category.assoc, h1, hg]
        rfl
      have hsf := congr_arg (fun g : Γ(S0, ⊤) ⟶ S₁.functionField =>
        g.hom (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) hstalk_f
      exact hsf
    rw [hst_c]
    change (IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors SurfRing)
        (T := nonZeroDivisors SurfRing) S0.functionField K0
        (RingEquiv.refl SurfRing) (by ext x; simp))
      (iso_S0_S1.symm.hom.hom (iso_S0_S1.hom.hom
        ((S0.germToFunctionField ⊤).hom
          (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))))) = _
    have hcancel : iso_S0_S1.symm.hom.hom (iso_S0_S1.hom.hom
        ((S0.germToFunctionField ⊤).hom
          (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)))) =
        (S0.germToFunctionField ⊤).hom
          (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
      have := congr_arg (fun g : S0.functionField ⟶ S0.functionField =>
        g.hom ((S0.germToFunctionField ⊤).hom
          (((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))))
        iso_S0_S1.hom_inv_id
      exact this
    rw [hcancel]
    have hspec_c : ((iS0 ≫ sX0).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) =
        (Scheme.ΓSpecIso (CommRingCat.of SurfRing)).inv.hom (algebraMap ℂ SurfRing c) := by
      have hcomp_s : iS0 ≫ sX0 = Spec.map (CommRingCat.ofHom (algebraMap ℂ SurfRing)) := by
        dsimp only [iS0, sX0]; rw [← Spec.map_comp]; rfl
      rw [hcomp_s]
      have := congr_arg (fun g : CommRingCat.of ℂ ⟶ Γ(S0, ⊤) => g.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ SurfRing)))
      exact this.symm
    rw [hspec_c]
    have hgerm_toStalk : (S0.germToFunctionField ⊤).hom
        ((Scheme.ΓSpecIso (CommRingCat.of SurfRing)).inv.hom (algebraMap ℂ SurfRing c)) =
        algebraMap SurfRing S0.functionField (algebraMap ℂ SurfRing c) := rfl
    rw [hgerm_toStalk]
    exact IsLocalization.ringEquivOfRingEquiv_eq _ (algebraMap ℂ SurfRing c)
  -- Step 4: Every element of K0 is a quotient ρ(a) / ρ(b)
  have hρ_frac : ∀ z : K0, ∃ a b : Γ(D, V_D), ρ_hom b ≠ 0 ∧ z * ρ_hom b = ρ_hom a := by
    intro z
    obtain ⟨⟨sa, sb, hsb⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Γ(S₁, jSD ⁻¹ᵁ V_D))
      (eK0.symm z)
    obtain ⟨a, ha⟩ := jSD.app_surjective V_D hVD_aff sa
    obtain ⟨b, hb⟩ := jSD.app_surjective V_D hVD_aff sb
    have hsb_ne : (S₁.germToFunctionField (jSD ⁻¹ᵁ V_D)).hom sb ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hsb
    refine ⟨a, b, ?_, ?_⟩
    · intro hb0
      apply hsb_ne
      apply eK0.injective
      rw [map_zero, ← hb0]
      dsimp only [ρ_hom, RingHom.comp_apply]
      rw [hb]
      rfl
    · have hz' := congr_arg eK0 hz
      rw [map_mul, eK0.apply_symm_apply] at hz'
      dsimp only [ρ_hom, RingHom.comp_apply]
      rw [ha, hb]
      exact hz'
  -- Step 5: Derivation ℂ K0 K0 embeds K0-linearly into Derivation ℂ Γ(D, V_D) K0 ≃ K0
  have hNT_VD : Nontrivial Γ(D, V_D) := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have := congr_arg ρ_hom h01
    simp at this
  have hSS_VD : Algebra.IsStandardSmooth ℂ Γ(D, V_D) := hsm_alg.isStandardSmooth
  have hFree_VD : Module.Free Γ(D, V_D) Ω[Γ(D, V_D)⁄ℂ] :=
    Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hRank_VD : Module.rank Γ(D, V_D) Ω[Γ(D, V_D)⁄ℂ] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  let bΩ := Module.Free.chooseBasis Γ(D, V_D) Ω[Γ(D, V_D)⁄ℂ]
  have hcard1 : Cardinal.mk (Module.Free.ChooseBasisIndex Γ(D, V_D) Ω[Γ(D, V_D)⁄ℂ]) = 1 := by
    rw [bΩ.mk_eq_rank'', hRank_VD]
  obtain ⟨e1⟩ := Cardinal.eq.mp (hcard1.trans Cardinal.mk_punit.symm)
  let ι0 := e1.symm PUnit.unit
  have hι0 : ∀ ι, ι = ι0 := fun ι => e1.injective (Subsingleton.elim _ _)
  let _algVD_K0 : Algebra Γ(D, V_D) K0 := ρ_hom.toAlgebra
  have _tower_K0 : IsScalarTower ℂ Γ(D, V_D) K0 :=
    IsScalarTower.of_algebraMap_eq fun c => (hρ_comm c).symm
  -- Any two derivations δ1, δ2 : Derivation ℂ K0 K0 are K0-linearly dependent
  obtain ⟨δ1, δ2, hlin⟩ := exists_two_linIndep_derivations_K0
  let restrictD : Derivation ℂ K0 K0 → Derivation ℂ Γ(D, V_D) K0 := fun δ =>
    { toFun := fun a => δ (ρ_hom a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        rw [Algebra.smul_def, map_mul, hρ_comm, ← Algebra.smul_def, δ.map_smul]; rfl
      map_one_eq_zero' := by
        change δ (ρ_hom 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun a b => by
        change δ (ρ_hom (a * b)) = a • δ (ρ_hom b) + b • δ (ρ_hom a)
        rw [map_mul, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
        rfl }
  let val1 : K0 := (restrictD δ1).liftKaehlerDifferential (bΩ ι0)
  let val2 : K0 := (restrictD δ2).liftKaehlerDifferential (bΩ ι0)
  have hdep : ∀ δ : Derivation ℂ K0 K0,
      (restrictD δ).liftKaehlerDifferential (bΩ ι0) = 0 → δ = 0 := by
    intro δ h0
    have hr0 : restrictD δ = 0 := by
      apply (KaehlerDifferential.linearMapEquivDerivation ℂ Γ(D, V_D)).symm.injective
      apply bΩ.ext
      intro ι
      rw [hι0 ι, map_zero, LinearMap.zero_apply]
      exact h0
    ext z
    obtain ⟨a, b, hbne, hz⟩ := hρ_frac z
    have hd := congr_arg δ hz
    rw [Derivation.leibniz] at hd
    have hda : δ (ρ_hom a) = 0 := congr_arg (fun d : Derivation ℂ Γ(D, V_D) K0 => d a) hr0
    have hdb : δ (ρ_hom b) = 0 := congr_arg (fun d : Derivation ℂ Γ(D, V_D) K0 => d b) hr0
    simp only [smul_eq_mul, hda, hdb, mul_zero, zero_add] at hd
    exact (mul_eq_zero.mp hd).resolve_left hbne
  by_cases hv1 : val1 = 0
  · exact one_ne_zero (hlin 1 0 (by rw [one_smul, zero_smul, add_zero, hdep δ1 hv1])).1
  · have hcomb0 : val2 • δ1 + (-val1) • δ2 = 0 := by
      apply hdep
      have hres_lin : restrictD (val2 • δ1 + (-val1) • δ2) =
          val2 • restrictD δ1 + (-val1) • restrictD δ2 := by
        ext a; simp [restrictD, smul_eq_mul]
      rw [hres_lin]
      have hlift_add : ∀ d1 d2 : Derivation ℂ Γ(D, V_D) K0,
          (d1 + d2).liftKaehlerDifferential (bΩ ι0) =
            d1.liftKaehlerDifferential (bΩ ι0) + d2.liftKaehlerDifferential (bΩ ι0) := by
        intro d1 d2
        change (KaehlerDifferential.linearMapEquivDerivation ℂ Γ(D, V_D)).symm (d1 + d2) (bΩ ι0) = _
        rw [map_add, LinearMap.add_apply]; rfl
      have hlift_smul : ∀ (c : K0) (d : Derivation ℂ Γ(D, V_D) K0),
          (c • d).liftKaehlerDifferential (bΩ ι0) = c * d.liftKaehlerDifferential (bΩ ι0) := by
        intro c d
        have huniq : (c • d).liftKaehlerDifferential = c • d.liftKaehlerDifferential :=
          Derivation.liftKaehlerDifferential_unique _ _ (by
            ext a
            simp [Derivation.liftKaehlerDifferential_comp_D])
        rw [huniq]
        rfl
      rw [hlift_add, hlift_smul, hlift_smul]
      change val2 * val1 + -val1 * val2 = 0
      ring
    exact hv1 (neg_eq_zero.mp (hlin val2 (-val1) hcomb0).2)

private lemma isIso_morphismRestrict_of_le {X Y : Scheme.{0}} {f : X ⟶ Y}
    {U V : Y.Opens} (hVU : V ≤ U) [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have hpre : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun x hx => hVU hx
  let h_map : V.toScheme ⟶ X := Y.homOfLE hVU ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have hh_f : h_map ≫ f = V.ι := by
    dsimp only [h_map]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.homOfLE_ι]
  have hrange : Set.range h_map.base ⊆ Set.range (f ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    change f.base (h_map.base v) ∈ V
    have hpt := congr_fun (congr_arg (fun g : V.toScheme ⟶ Y => (g.base : V.toScheme → Y)) hh_f) v
    change f.base (h_map.base v) = V.ι.base v at hpt
    rw [hpt]
    exact v.2
  let g_inv : V.toScheme ⟶ (f ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι h_map hrange
  have hg_fac : g_inv ≫ (f ⁻¹ᵁ V).ι = h_map := IsOpenImmersion.lift_fac (f ⁻¹ᵁ V).ι h_map hrange
  have hcomm_res : (f ∣_ V) ≫ Y.homOfLE hVU = X.homOfLE hpre ≫ (f ∣_ U) := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  refine ⟨⟨g_inv, ?_, ?_⟩⟩
  · rw [← cancel_mono (f ⁻¹ᵁ V).ι]
    rw [Category.assoc, hg_fac, Category.id_comp]
    dsimp only [h_map]
    rw [← Category.assoc (f ∣_ V), hcomm_res, Category.assoc, IsIso.hom_inv_id_assoc,
      Scheme.homOfLE_ι]
  · rw [← cancel_mono V.ι]
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc g_inv, hg_fac, hh_f, Category.id_comp]

private lemma chain_properties {X' S' : Scheme.{0}} {π : X' ⟶ X0} {iS' : S' ⟶ X'} {f : S' ⟶ S0}
    (hchain : SmoothCurveBlowupChain sX0 iS0 π iS' f) :
    IsClosedImmersion iS' ∧ IsReduced S' ∧ IrreducibleSpace S' ∧ IsProper f ∧
      (f ≫ iS0 = iS' ≫ π) ∧
      ∃ (W₀ : S0.Opens), Nonempty W₀ ∧ IsIso (f ∣_ W₀) := by
  induction hchain with
  | refl =>
    refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, by simp, ⊤, ?_, ?_⟩
    · exact ⟨⟨p0S, trivial⟩⟩
    · rw [morphismRestrict_id]; exact CategoryTheory.IsIso.id _
  | @step X₁ X₂ S₁ S₂ D π_prev iS₁ f_prev hprev iD _ _ π_step hbl iS₂ f_step hst ih =>
    rcases ih with ⟨hCI₁, hRed₁, hIrr₁, hProp₁, hcomm₁, W₀, hW₀_ne, hiso₁⟩
    have : IsClosedImmersion iS₁ := hCI₁
    have : IsReduced S₁ := hRed₁
    have : IrreducibleSpace S₁ := hIrr₁
    have : IsProper f_prev := hProp₁
    have : IsClosedImmersion iS₂ := hst.closedImmersion
    have : IsReduced S₂ := hst.reduced
    have : IsProper π_step := hbl.proper
    have hProp_step : IsProper f_step := by
      have : IsProper (f_step ≫ iS₁) := by rw [hst.comm]; infer_instance
      exact IsProper.of_comp f_step iS₁
    have : IsProper f_step := hProp_step
    have hcomm₂ : (f_step ≫ f_prev) ≫ iS0 = iS₂ ≫ π_step ≫ π_prev := by
      rw [Category.assoc, hcomm₁, ← Category.assoc f_step, hst.comm, Category.assoc]
    -- Show S₁ ⊈ D
    have hnot_sub : ¬ Set.range iS₁.base ⊆ Set.range iD.base :=
      not_subset_smooth_curve hcomm₁ hW₀_ne hiso₁ iD
    have hD_supp : (iD.ker.support : Set X₁) = Set.range iD.base := by
      rw [Scheme.Hom.support_ker, iD.isClosedEmbedding.isClosed_range.closure_eq]
    -- Open complement U_D = X₁ \ D
    let U_D : X₁.Opens := ⟨(iD.ker.support : Set X₁)ᶜ, iD.ker.support.isClosed.isOpen_compl⟩
    have hdisj : Disjoint (U_D : Set X₁) (iD.ker.support : Set X₁) :=
      disjoint_compl_left
    have hiso_step_U : IsIso (f_step ∣_ (iS₁ ⁻¹ᵁ U_D)) :=
      strictTransform_isIso_restrict hbl hst hdisj
    -- S₁ \ iS₁⁻¹(D) is nonempty open in irreducible S₁
    have hS1_open_ne : (iS₁ ⁻¹ᵁ U_D : Set S₁).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hnot_sub
      rintro _ ⟨s, rfl⟩
      rw [← hD_supp]
      by_contra hnot
      have hs_in : s ∈ (iS₁ ⁻¹ᵁ U_D : Set S₁) := hnot
      rw [hempty] at hs_in
      exact hs_in
    -- S₂ is irreducible because π_step⁻¹(S₁ \ D) ≅ S₁ \ D is irreducible and dense in S₂
    have hIrr₂ : IrreducibleSpace S₂ := by
      have hopen_irr : IsIrreducible (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D) : Set S₂) := by
        have h1 : IsIrreducible (Set.univ : Set (iS₁ ⁻¹ᵁ U_D).toScheme) := by
          have : IrreducibleSpace (iS₁ ⁻¹ᵁ U_D).toScheme :=
            isIrreducible_iff_irreducibleSpace.mp
              ⟨hS1_open_ne,
                (IrreducibleSpace.isIrreducible_univ S₁).isPreirreducible.open_subset
                  (iS₁ ⁻¹ᵁ U_D).isOpen (Set.subset_univ _)⟩
          exact IrreducibleSpace.isIrreducible_univ (iS₁ ⁻¹ᵁ U_D).toScheme
        have hhomeo : (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D)).toScheme ≃ₜ (iS₁ ⁻¹ᵁ U_D).toScheme :=
          TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (f_step ∣_ (iS₁ ⁻¹ᵁ U_D))))
        have h2 : IsIrreducible (Set.univ : Set (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D)).toScheme) := by
          have := h1.image hhomeo.symm hhomeo.symm.continuous.continuousOn
          rwa [Set.image_univ, hhomeo.symm.surjective.range_eq] at this
        have h3 := h2.image (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D)).ι.base
          (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D)).ι.continuous.continuousOn
        simpa [Set.image_univ, Scheme.Opens.range_ι] using h3
      have hcl_eq : closure (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D) : Set S₂) = Set.univ := by
        have hrange_eq : iS₂.base '' (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D) : Set S₂) =
            π_step.base ⁻¹' (Set.range iS₁.base \ (iD.ker.support : Set X₁)) := by
          ext x2
          constructor
          · rintro ⟨s2, hs2, rfl⟩
            have hcomm_pt : iS₁.base (f_step.base s2) = π_step.base (iS₂.base s2) := by
              have := congr_fun (congr_arg (fun g : S₂ ⟶ X₁ => (g.base : S₂ → X₁)) hst.comm) s2
              simpa using this
            change π_step.base (iS₂.base s2) ∈ Set.range iS₁.base \ (iD.ker.support : Set X₁)
            rw [← hcomm_pt]
            exact ⟨⟨f_step.base s2, rfl⟩, hs2⟩
          · rintro ⟨⟨s1, hs1⟩, hnotD⟩
            have hs1U : s1 ∈ iS₁ ⁻¹ᵁ U_D := by
              change iS₁.base s1 ∉ (iD.ker.support : Set X₁)
              rwa [hs1]
            have hsurj_U : Function.Surjective (f_step ∣_ (iS₁ ⁻¹ᵁ U_D)).base :=
              (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
                (asIso (f_step ∣_ (iS₁ ⁻¹ᵁ U_D))))).surjective
            obtain ⟨⟨s2, hs2⟩, hs2_eq⟩ := hsurj_U ⟨s1, hs1U⟩
            have hfs2 : f_step.base s2 = s1 :=
              (morphismRestrict_base_coe f_step (iS₁ ⁻¹ᵁ U_D) ⟨s2, hs2⟩).symm.trans
                (congr_arg Subtype.val hs2_eq)
            refine ⟨s2, hs2, ?_⟩
            have hπ_inj : Function.Injective (π_step ∣_ U_D).base := by
              have : IsIso (π_step ∣_ U_D) := blowup_isIso_restrict hbl hdisj
              exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
                (asIso (π_step ∣_ U_D)))).injective
            have hcomm_pt : iS₁.base (f_step.base s2) = π_step.base (iS₂.base s2) := by
              have := congr_fun (congr_arg (fun g : S₂ ⟶ X₁ => (g.base : S₂ → X₁)) hst.comm) s2
              simpa using this
            have hx2_in : x2 ∈ π_step ⁻¹ᵁ U_D := hnotD
            have hiS2_in : iS₂.base s2 ∈ π_step ⁻¹ᵁ U_D := by
              change π_step.base (iS₂.base s2) ∉ (iD.ker.support : Set X₁)
              rw [← hcomm_pt, hfs2, hs1]
              exact hnotD
            let pt1 : (π_step ⁻¹ᵁ U_D).toScheme := ⟨iS₂.base s2, hiS2_in⟩
            let pt2 : (π_step ⁻¹ᵁ U_D).toScheme := ⟨x2, hx2_in⟩
            have heq_sub : (π_step ∣_ U_D).base pt1 = (π_step ∣_ U_D).base pt2 := by
              apply Subtype.ext
              have h1 := morphismRestrict_base_coe π_step U_D pt1
              have h2 := morphismRestrict_base_coe π_step U_D pt2
              rw [h1, h2]
              change π_step.base (iS₂.base s2) = π_step.base x2
              rw [← hcomm_pt, hfs2, hs1]
            exact congr_arg Subtype.val (hπ_inj heq_sub)
        have hcl_im : iS₂.base '' closure (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D) : Set S₂) =
            Set.range iS₂.base := by
          rw [← iS₂.isClosedEmbedding.closure_image_eq, hrange_eq, hst.range_eq]
        ext s2
        constructor
        · intro _; trivial
        · intro _
          have hmem : iS₂.base s2 ∈ iS₂.base '' closure (f_step ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D) : Set S₂) := by
            rw [hcl_im]; exact ⟨s2, rfl⟩
          rcases hmem with ⟨s2', hs2', heq⟩
          exact iS₂.isClosedEmbedding.injective heq ▸ hs2'
      have huniv_irr : IsIrreducible (Set.univ : Set S₂) := by
        rw [← hcl_eq]
        exact hopen_irr.closure
      exact { isPreirreducible_univ := huniv_irr.isPreirreducible
              toNonempty := ⟨huniv_irr.nonempty.some⟩ }
    -- Shrink W₀ to W₀' = W₀ ∩ (f_prev ∣_ W₀)''(f_prev⁻¹(W₀) ∩ iS₁⁻¹(U_D))
    let W₁_int : (f_prev ⁻¹ᵁ W₀).toScheme.Opens :=
      (f_prev ⁻¹ᵁ W₀).ι ⁻¹ᵁ (iS₁ ⁻¹ᵁ U_D)
    have hW₁_int_ne : (W₁_int : Set (f_prev ⁻¹ᵁ W₀).toScheme).Nonempty := by
      have hW1_ne : (f_prev ⁻¹ᵁ W₀ : Set S₁).Nonempty := by
        obtain ⟨x0, hx0⟩ := hW₀_ne
        have hsurj1 : Function.Surjective (f_prev ∣_ W₀).base :=
          (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (f_prev ∣_ W₀)))).surjective
        obtain ⟨⟨x1, hx1⟩, _⟩ := hsurj1 ⟨x0, hx0⟩
        exact ⟨x1, hx1⟩
      obtain ⟨x1, _, hx1_W, hx1_U⟩ :=
        (IrreducibleSpace.isIrreducible_univ S₁).isPreirreducible _ _
          (f_prev ⁻¹ᵁ W₀).isOpen (iS₁ ⁻¹ᵁ U_D).isOpen
          (by simpa using hW1_ne) (by simpa using hS1_open_ne)
      exact ⟨⟨x1, hx1_W⟩, hx1_U⟩
    let hW0_homeo : (f_prev ⁻¹ᵁ W₀).toScheme ≃ₜ W₀.toScheme :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (f_prev ∣_ W₀)))
    let W₀' : S0.Opens :=
      ⟨W₀.ι.base '' (hW0_homeo '' (W₁_int : Set (f_prev ⁻¹ᵁ W₀).toScheme)),
        W₀.ι.isOpenEmbedding.isOpenMap _ (hW0_homeo.isOpenMap _ W₁_int.isOpen)⟩
    have hW₀'_ne : Nonempty W₀' := by
      obtain ⟨x, hx⟩ := hW₁_int_ne
      exact ⟨⟨W₀.ι.base (hW0_homeo x), ⟨hW0_homeo x, ⟨x, hx, rfl⟩, rfl⟩⟩⟩
    have hW₀'_le : W₀' ≤ W₀ := by
      rintro _ ⟨y, _, rfl⟩; exact y.2
    have hpre_W₀'_le : f_prev ⁻¹ᵁ W₀' ≤ iS₁ ⁻¹ᵁ U_D := by
      rintro x1 ⟨w, ⟨z, hz, rfl⟩, hw⟩
      have hx1_W0 : x1 ∈ f_prev ⁻¹ᵁ W₀ := by
        change f_prev.base x1 ∈ W₀
        rw [← hw]; exact (hW0_homeo z).2
      let pt : (f_prev ⁻¹ᵁ W₀).toScheme := ⟨x1, hx1_W0⟩
      have hEq : (f_prev ∣_ W₀).base pt = hW0_homeo z := by
        apply Subtype.ext
        have hcoe := morphismRestrict_base_coe f_prev W₀ pt
        rw [hcoe]
        exact hw.symm
      have hxz : pt = z := hW0_homeo.injective hEq
      have hpt_in : pt ∈ W₁_int := hxz.symm ▸ hz
      exact hpt_in
    have hiso_prev' : IsIso (f_prev ∣_ W₀') :=
      @isIso_morphismRestrict_of_le _ _ f_prev W₀ W₀' hW₀'_le hiso₁
    have hiso_step' : IsIso (f_step ∣_ (f_prev ⁻¹ᵁ W₀')) :=
      @isIso_morphismRestrict_of_le _ _ f_step (iS₁ ⁻¹ᵁ U_D) (f_prev ⁻¹ᵁ W₀')
        hpre_W₀'_le hiso_step_U
    have hiso_comp : IsIso ((f_step ≫ f_prev) ∣_ W₀') := by
      rw [morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_step' hiso_prev'
    exact ⟨inferInstance, inferInstance, hIrr₂, inferInstance, hcomm₂, W₀', hW₀'_ne, hiso_comp⟩

private lemma surjective_step_of_chain {X₁ X₂ S₁ S₂ D : Scheme.{0}}
    {π_prev : X₁ ⟶ X0} {iS₁ : S₁ ⟶ X₁} {f_prev : S₁ ⟶ S0}
    (hprev : SmoothCurveBlowupChain sX0 iS0 π_prev iS₁ f_prev)
    (iD : D ⟶ X₁) [IsClosedImmersion iD] [SmoothOfRelativeDimension 1 (iD ≫ π_prev ≫ sX0)]
    (π_step : X₂ ⟶ X₁) (hbl : IsBlowupAlong π_step iD.ker)
    (iS₂ : S₂ ⟶ X₂) (f_step : S₂ ⟶ S₁) (hst : IsStrictTransform π_step iD.ker iS₁ iS₂ f_step) :
    Function.Surjective f_step.base := by
  rcases chain_properties hprev with ⟨hCI₁, hRed₁, hIrr₁, _, hcomm₁, W₀, hW₀_ne, hiso₁⟩
  have : IsClosedImmersion iS₁ := hCI₁
  have : IsReduced S₁ := hRed₁
  have : IrreducibleSpace S₁ := hIrr₁
  have : IsProper π_step := hbl.proper
  have : IsClosedImmersion iS₂ := hst.closedImmersion
  have hProp : IsProper f_step := by
    have : IsProper (f_step ≫ iS₁) := by rw [hst.comm]; infer_instance
    exact IsProper.of_comp f_step iS₁
  have : IsProper f_step := hProp
  have hnot_sub : ¬ Set.range iS₁.base ⊆ Set.range iD.base :=
    not_subset_smooth_curve hcomm₁ hW₀_ne hiso₁ iD
  have hD_supp : (iD.ker.support : Set X₁) = Set.range iD.base := by
    rw [Scheme.Hom.support_ker, iD.isClosedEmbedding.isClosed_range.closure_eq]
  let U_D : X₁.Opens := ⟨(iD.ker.support : Set X₁)ᶜ, iD.ker.support.isClosed.isOpen_compl⟩
  have hiso_U : IsIso (f_step ∣_ (iS₁ ⁻¹ᵁ U_D)) :=
    strictTransform_isIso_restrict hbl hst disjoint_compl_left
  have hopen_ne : (iS₁ ⁻¹ᵁ U_D : Set S₁).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hnot_sub
    rintro _ ⟨s, rfl⟩
    rw [← hD_supp]
    by_contra hnot
    have hs_in : s ∈ (iS₁ ⁻¹ᵁ U_D : Set S₁) := hnot
    rw [hempty] at hs_in
    exact hs_in
  have hsub_range : (iS₁ ⁻¹ᵁ U_D : Set S₁) ⊆ Set.range f_step.base := by
    intro s hs
    have hsurj_U : Function.Surjective (f_step ∣_ (iS₁ ⁻¹ᵁ U_D)).base :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (f_step ∣_ (iS₁ ⁻¹ᵁ U_D))))).surjective
    obtain ⟨⟨s2, hs2⟩, hs2_eq⟩ := hsurj_U ⟨s, hs⟩
    refine ⟨s2, ?_⟩
    exact (morphismRestrict_base_coe f_step (iS₁ ⁻¹ᵁ U_D) ⟨s2, hs2⟩).symm.trans
      (congr_arg Subtype.val hs2_eq)
  have hclosed : IsClosed (Set.range f_step.base) := f_step.isClosedMap.isClosed_range
  have hdense : Dense (iS₁ ⁻¹ᵁ U_D : Set S₁) := (iS₁ ⁻¹ᵁ U_D).isOpen.dense hopen_ne
  intro s
  have hcl : closure (iS₁ ⁻¹ᵁ U_D : Set S₁) ⊆ Set.range f_step.base :=
    closure_minimal hsub_range hclosed
  exact hcl (hdense s)

/-! ### Module 5: Infinite Fiber at the First Blow-up Center Touching `p0` -/

private lemma infinite_fiber_of_first_touch
    {X₁ X₂ S₁ S₂ D : Scheme.{0}}
    {π_prev : X₁ ⟶ X0} {iS₁ : S₁ ⟶ X₁} {f_prev : S₁ ⟶ S0}
    (hcomm₁ : f_prev ≫ iS0 = iS₁ ≫ π_prev)
    {U0 : X0.Opens} (hp0U : p0X ∈ U0) (hiso_π : IsIso (π_prev ∣_ U0))
    (hiso_f : IsIso (f_prev ∣_ (iS0 ⁻¹ᵁ U0)))
    (iD : D ⟶ X₁) [IsClosedImmersion iD] [SmoothOfRelativeDimension 1 (iD ≫ π_prev ≫ sX0)]
    (π_step : X₂ ⟶ X₁) (hbl : IsBlowupAlong π_step iD.ker)
    (iS₂ : S₂ ⟶ X₂) (f_step : S₂ ⟶ S₁)
    (hst : IsStrictTransform π_step iD.ker iS₁ iS₂ f_step)
    (hp1_in_D : ((asIso (π_prev ∣_ U0)).inv.base ⟨p0X, hp0U⟩).1 ∈ (iD.ker.support : Set X₁)) :
    ((f_step ≫ f_prev).base ⁻¹' {p0S}).Infinite := by
  have : IsClosedImmersion iS₂ := hst.closedImmersion
  -- Step 5.1: Shrink U0 to a basic open D(h) in X0 = Spec Poly3 where D is standard smooth
  let p1_sub : (π_prev ⁻¹ᵁ U0).toScheme := (asIso (π_prev ∣_ U0)).inv.base ⟨p0X, hp0U⟩
  let p1 : X₁ := p1_sub.1
  have hπ_p1_sub : (π_prev ∣_ U0).base p1_sub = ⟨p0X, hp0U⟩ :=
    congr_arg (fun g : U0.toScheme ⟶ U0.toScheme => g.base ⟨p0X, hp0U⟩)
      (asIso (π_prev ∣_ U0)).inv_hom_id
  have hπ_p1 : π_prev.base p1 = p0X := by
    have h1 := morphismRestrict_base_coe π_prev U0 p1_sub
    rw [hπ_p1_sub] at h1
    exact h1.symm
  have hp1_rangeD : p1 ∈ Set.range iD.base := by
    have hsupp := hp1_in_D
    rw [Scheme.Hom.support_ker, iD.isClosedEmbedding.isClosed_range.closure_eq] at hsupp
    exact hsupp
  obtain ⟨d0, hd0⟩ := hp1_rangeD
  obtain ⟨U_C, hUC_aff, V_D0, hVD0_aff, hd0_VD0, e_VD0, hsm_VD0⟩ :=
    (inferInstance : SmoothOfRelativeDimension 1
      (iD ≫ π_prev ≫ sX0)).exists_isStandardSmoothOfRelativeDimension d0
  have hUC_top : U_C = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hbotC : ∀ y : PrimeSpectrum ℂ, y.asIdeal = ⊥ := fun y =>
      eq_bot_iff.mpr fun a ha => by
        by_contra ha0
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (Ne.isUnit ha0))
    have hx_eq : x = (iD ≫ π_prev ≫ sX0).base d0 := by
      apply PrimeSpectrum.ext
      exact (hbotC x).trans (hbotC ((iD ≫ π_prev ≫ sX0).base d0)).symm
    rw [hx_eq]
    exact e_VD0 hd0_VD0
  subst hUC_top
  -- Open W_X1 in X₁ with iD⁻¹(W_X1) = V_D0
  let W_X1 : X₁.Opens :=
    ⟨(iD.base '' (V_D0 : Set D)ᶜ)ᶜ,
      (iD.isClosedEmbedding.isClosed_iff_image_isClosed.mp
        V_D0.isOpen.isClosed_compl).isOpen_compl⟩
  have hiD_WX1 : iD ⁻¹ᵁ W_X1 = V_D0 := by
    ext d
    change iD.base d ∉ iD.base '' (V_D0 : Set D)ᶜ ↔ d ∈ V_D0
    constructor
    · intro hnot
      by_contra hdnot
      exact hnot ⟨d, hdnot, rfl⟩
    · rintro hdV ⟨d', hd'not, heq⟩
      exact hd'not (iD.isClosedEmbedding.injective heq ▸ hdV)
  have hp1_WX1 : p1 ∈ W_X1 := by
    change p1 ∉ iD.base '' (V_D0 : Set D)ᶜ
    rintro ⟨d', hd'not, heq⟩
    have hd_eq : d' = d0 := iD.isClosedEmbedding.injective (heq.trans hd0.symm)
    exact hd'not (hd_eq ▸ hd0_VD0)
  -- Push W_X1 ∩ π_prev⁻¹(U0) forward to an open U1 ≤ U0 in X0 containing p0X
  let hU0_homeo : (π_prev ⁻¹ᵁ U0).toScheme ≃ₜ U0.toScheme :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π_prev ∣_ U0)))
  let W_sub : (π_prev ⁻¹ᵁ U0).toScheme.Opens := (π_prev ⁻¹ᵁ U0).ι ⁻¹ᵁ W_X1
  let U1 : X0.Opens :=
    ⟨U0.ι.base '' (hU0_homeo '' (W_sub : Set (π_prev ⁻¹ᵁ U0).toScheme)),
      U0.ι.isOpenEmbedding.isOpenMap _ (hU0_homeo.isOpenMap _ W_sub.isOpen)⟩
  have hp0_U1 : p0X ∈ U1 := by
    refine ⟨⟨p0X, hp0U⟩, ⟨p1_sub, hp1_WX1, ?_⟩, rfl⟩
    exact hπ_p1_sub
  have hU1_le_U0 : U1 ≤ U0 := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hpre_U1_le_WX1 : π_prev ⁻¹ᵁ U1 ≤ W_X1 := by
    rintro x1 ⟨w, ⟨z, hz, rfl⟩, hw⟩
    have hx1_U0 : x1 ∈ π_prev ⁻¹ᵁ U0 := by
      change π_prev.base x1 ∈ U0
      rw [← hw]; exact (hU0_homeo z).2
    let pt : (π_prev ⁻¹ᵁ U0).toScheme := ⟨x1, hx1_U0⟩
    have hEq : (π_prev ∣_ U0).base pt = hU0_homeo z := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe π_prev U0 pt]
      exact hw.symm
    have hxz : pt = z := hU0_homeo.injective hEq
    have hpt_in : pt ∈ W_sub := hxz.symm ▸ hz
    exact hpt_in
  -- Basic open D(h) ≤ U1 containing p0X
  obtain ⟨h_top, hDh_le_U1, hp0_Dh⟩ :=
    (isAffineOpen_top X0).exists_basicOpen_le (V := U1) ⟨p0X, hp0_U1⟩ trivial
  let h : Poly3 := (Scheme.ΓSpecIso (CommRingCat.of Poly3)).hom.hom h_top
  have hh_top_eq : (Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom h = h_top :=
    congr_arg (fun g : Γ(X0, ⊤) ⟶ Γ(X0, ⊤) => g.hom h_top)
      (Scheme.ΓSpecIso (CommRingCat.of Poly3)).hom_inv_id
  let U_h : X0.Opens := PrimeSpectrum.basicOpen h
  have hUh_eq : U_h = X0.basicOpen h_top := by
    rw [← hh_top_eq]
    exact (basicOpen_eq_of_affine (R := CommRingCat.of Poly3) h).symm
  have hUh_le_U0 : U_h ≤ U0 := (hUh_eq ▸ hDh_le_U1).trans hU1_le_U0
  have hp0_Uh : p0X ∈ U_h := hUh_eq ▸ hp0_Dh
  have hh0 : ev0Poly h ≠ 0 := hp0_Uh
  have hUh_aff : IsAffineOpen U_h := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of Poly3) h
  let V_X1 : X₁.Opens := π_prev ⁻¹ᵁ U_h
  have hiso_π_Uh : IsIso (π_prev ∣_ U_h) :=
    @isIso_morphismRestrict_of_le _ _ π_prev U0 U_h hUh_le_U0 hiso_π
  have hVX1_aff : IsAffineOpen V_X1 := by
    have : IsAffine U_h.toScheme := hUh_aff
    exact IsAffine.of_isIso (π_prev ∣_ U_h)
  have hp1_VX1 : p1 ∈ V_X1 := by change π_prev.base p1 ∈ U_h; rwa [hπ_p1]
  -- V_D = iD⁻¹(V_X1) is a basic open D.basicOpen s_D inside V_D0
  let V_D : D.Opens := iD ⁻¹ᵁ V_X1
  have hVD_le_VD0 : V_D ≤ V_D0 := by
    rw [← hiD_WX1]
    exact fun d hd => hpre_U1_le_WX1 ((hUh_eq ▸ hDh_le_U1) hd)
  let s_D : Γ(D, V_D0) :=
    D.presheaf.map (homOfLE le_top : V_D0 ⟶ ⊤).op ((iD ≫ π_prev).app ⊤ h_top)
  have hVD_eq_basic : V_D = D.basicOpen s_D := by
    have h1 : D.basicOpen s_D = V_D0 ⊓ D.basicOpen ((iD ≫ π_prev).app ⊤ h_top) :=
      Scheme.basicOpen_res D ((iD ≫ π_prev).app ⊤ h_top) (homOfLE le_top : V_D0 ⟶ ⊤).op
    have h2 : D.basicOpen ((iD ≫ π_prev).app ⊤ h_top) = (iD ≫ π_prev) ⁻¹ᵁ X0.basicOpen h_top :=
      (Scheme.preimage_basicOpen (iD ≫ π_prev) h_top).symm
    rw [h1, h2, ← hUh_eq]
    exact (inf_eq_right.mpr hVD_le_VD0).symm
  -- Standard smooth of relative dimension 1 for ℂ → Γ(D, V_D)
  have hsm_VD : RingHom.IsStandardSmoothOfRelativeDimension 1
      (((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D le_top).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) := by
    have hloc_sD : IsLocalization.Away s_D Γ(D, D.basicOpen s_D) :=
      hVD0_aff.isLocalization_basicOpen s_D
    have hsm_VD0_C : RingHom.IsStandardSmoothOfRelativeDimension 1
        (((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D0 e_VD0).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) :=
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).2 _
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv hsm_VD0
    have hsm_loc0 : RingHom.IsStandardSmoothOfRelativeDimension 0
        (D.presheaf.map (homOfLE (D.basicOpen_le s_D)).op).hom :=
      RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway s_D
    have hres_sm : RingHom.IsStandardSmoothOfRelativeDimension 1
        ((D.presheaf.map (homOfLE (D.basicOpen_le s_D)).op).hom.comp
          (((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D0 e_VD0).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)) :=
      zero_add 1 ▸ RingHom.IsStandardSmoothOfRelativeDimension.comp hsm_loc0 hsm_VD0_C
    have heq_hom : (D.presheaf.map (homOfLE (D.basicOpen_le s_D)).op).hom.comp
          (((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D0 e_VD0).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) =
        (((iD ≫ π_prev ≫ sX0).appLE ⊤ (D.basicOpen s_D) le_top).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) := by
      have hmap := Scheme.Hom.appLE_map (iD ≫ π_prev ≫ sX0) e_VD0
        (homOfLE (D.basicOpen_le s_D)).op
      ext c
      exact congr_arg (fun g : Γ(SpecC, ⊤) ⟶ Γ(D, D.basicOpen s_D) =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) hmap
    rw [heq_hom] at hres_sm
    exact hVD_eq_basic ▸ hres_sm
  -- Ring isomorphism eB : Localization.Away h ≃+* Γ(X₁, V_X1)
  let B := Localization.Away h
  have hiso_app_Uh : IsIso (π_prev.app U_h) := by
    have hiso_top : IsIso ((π_prev ∣_ U_h).app ⊤) := by
      let g_inv : U_h.toScheme ⟶ V_X1.toScheme := inv (π_prev ∣_ U_h)
      refine ⟨⟨g_inv.app ⊤, ?_, ?_⟩⟩
      · have h1 := congr_arg (fun m : U_h.toScheme ⟶ U_h.toScheme => m.appLE ⊤ ⊤ le_top)
          (IsIso.inv_hom_id (π_prev ∣_ U_h))
        rw [← scheme_appLE_comp g_inv (π_prev ∣_ U_h) (U := ⊤) (V := ⊤) (W := ⊤)
          le_top le_top, appLE_top_eq_app, appLE_top_eq_app, appLE_top_eq_app] at h1
        exact h1
      · have h2 := congr_arg (fun m : V_X1.toScheme ⟶ V_X1.toScheme => m.appLE ⊤ ⊤ le_top)
          (IsIso.hom_inv_id (π_prev ∣_ U_h))
        rw [← scheme_appLE_comp (π_prev ∣_ U_h) g_inv (U := ⊤) (V := ⊤) (W := ⊤)
          le_top le_top, appLE_top_eq_app, appLE_top_eq_app, appLE_top_eq_app] at h2
        exact h2
    have hres_app := morphismRestrict_app π_prev U_h ⊤
    have himg_top : U_h.ι ''ᵁ ⊤ = U_h := by
      ext x; simp
    have hcomp_iso : IsIso (π_prev.app (U_h.ι ''ᵁ ⊤) ≫
        X₁.presheaf.map (eqToHom (image_morphismRestrict_preimage π_prev U_h ⊤)).op) :=
      hres_app ▸ hiso_top
    have hiso_img : IsIso (π_prev.app (U_h.ι ''ᵁ ⊤)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ (π_prev.app (U_h.ι ''ᵁ ⊤))
        (X₁.presheaf.map (eqToHom (image_morphismRestrict_preimage π_prev U_h ⊤)).op)
        inferInstance hcomp_iso
    exact himg_top ▸ hiso_img
  have hloc_h_top : IsLocalization.Away h_top Γ(X0, X0.basicOpen h_top) :=
    (isAffineOpen_top X0).isLocalization_basicOpen h_top
  let eΓ0 : Poly3 ≃+* Γ(X0, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of Poly3)).symm.commRingCatIsoToRingEquiv
  have heΓ0_powers : Submonoid.map eΓ0.toMonoidHom (Submonoid.powers h) =
      Submonoid.powers h_top := by
    ext x
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [map_pow]; exact congr_arg (· ^ n) hh_top_eq.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨h ^ n, ⟨n, rfl⟩, by rw [map_pow]; exact congr_arg (· ^ n) hh_top_eq⟩
  let eB_Dh : B ≃+* Γ(X0, X0.basicOpen h_top) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers h) (T := Submonoid.powers h_top)
      B Γ(X0, X0.basicOpen h_top) eΓ0 heΓ0_powers
  let eB_Uh : B ≃+* Γ(X0, U_h) :=
    eB_Dh.trans (X0.presheaf.mapIso (eqToIso hUh_eq).op).commRingCatIsoToRingEquiv
  let eB : B ≃+* Γ(X₁, V_X1) :=
    eB_Uh.trans (asIso (π_prev.app U_h)).commRingCatIsoToRingEquiv
  have heB_poly : ∀ p : Poly3,
      eB (algebraMap Poly3 B p) =
        (π_prev.appLE ⊤ V_X1 le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p) := by
    intro p
    change (π_prev.app U_h).hom ((X0.presheaf.map (eqToHom hUh_eq).op).hom
      (eB_Dh (algebraMap Poly3 B p))) = _
    have h1 : eB_Dh (algebraMap Poly3 B p) =
        (X0.presheaf.map (homOfLE (X0.basicOpen_le h_top)).op).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p) :=
      IsLocalization.ringEquivOfRingEquiv_eq heΓ0_powers p
    rw [h1]
    have hmap_comp : X0.presheaf.map (homOfLE (X0.basicOpen_le h_top)).op ≫
        X0.presheaf.map (eqToHom hUh_eq).op = X0.presheaf.map (homOfLE le_top : U_h ⟶ ⊤).op :=
      (Functor.map_comp X0.presheaf _ _).symm
    have h2 : (X0.presheaf.map (eqToHom hUh_eq).op).hom
        ((X0.presheaf.map (homOfLE (X0.basicOpen_le h_top)).op).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p)) =
        (X0.presheaf.map (homOfLE le_top : U_h ⟶ ⊤).op).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p) :=
      congr_arg (fun m : Γ(X0, ⊤) ⟶ Γ(X0, U_h) =>
        m.hom ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p)) hmap_comp
    rw [h2]
    have hnat := π_prev.naturality (homOfLE le_top : U_h ⟶ ⊤).op
    have h3 := congr_arg (fun g : Γ(X0, ⊤) ⟶ Γ(X₁, V_X1) =>
      g.hom ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom p)) hnat
    exact h3
  have heB_C : ∀ c : ℂ,
      eB (algebraMap ℂ B c) =
        ((π_prev ≫ sX0).appLE ⊤ V_X1 le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ Poly3 B, heB_poly]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ Poly3))
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom (algebraMap ℂ Poly3 c) =
        (sX0.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
      have h := congr_arg (fun g : CommRingCat.of ℂ ⟶ Γ(X0, ⊤) => g.hom c) hnat
      dsimp only [sX0, CommRingCat.hom_comp, RingHom.comp_apply] at h ⊢
      exact h
    rw [h1]
    have hcomp := (scheme_appLE_comp π_prev sX0 (U := ⊤) (V := ⊤) (W := V_X1) le_top le_top).symm
    have h2 := congr_arg (fun g : Γ(SpecC, ⊤) ⟶ Γ(X₁, V_X1) =>
      g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) hcomp
    have hsX0_top : sX0.appLE ⊤ ⊤ le_top = sX0.app ⊤ := Scheme.Hom.appLE_eq_app sX0
    rw [hsX0_top] at h2
    exact h2.symm
  -- Ideal I in B corresponding to iD.ker on V_X1, and B ⧸ I ≃ₐ[ℂ] Γ(D, V_D)
  let I : Ideal B := Ideal.comap eB.toRingHom (iD.ker.ideal ⟨V_X1, hVX1_aff⟩)
  let φ_B_VD : B →+* Γ(D, V_D) := (iD.app V_X1).hom.comp eB.toRingHom
  have hφ_surj : Function.Surjective φ_B_VD :=
    (iD.app_surjective V_X1 hVX1_aff).comp eB.surjective
  have hφ_ker : RingHom.ker φ_B_VD = I := by
    ext q
    change (iD.app V_X1).hom (eB q) = 0 ↔ eB q ∈ iD.ker.ideal ⟨V_X1, hVX1_aff⟩
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  let eBI : (B ⧸ I) ≃+* Γ(D, V_D) :=
    (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have hBI_sm : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (B ⧸ I) := by
    have hcomp_C : eBI.toRingHom.comp (algebraMap ℂ (B ⧸ I)) =
        (((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D le_top).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) := by
      ext c
      change (iD.app V_X1).hom (eB (algebraMap ℂ B c)) = _
      rw [heB_C c]
      have hcomp : (π_prev ≫ sX0).appLE ⊤ V_X1 le_top ≫ iD.app V_X1 =
          (iD ≫ π_prev ≫ sX0).appLE ⊤ V_D le_top := by
        rw [Scheme.Hom.app_eq_appLE iD]
        exact scheme_appLE_comp iD (π_prev ≫ sX0) le_top le_rfl
      exact congr_arg (fun g : Γ(SpecC, ⊤) ⟶ Γ(D, V_D) =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) hcomp
    have hres := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)
    have hsm_BI : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ (B ⧸ I)) := by
      have hback := hres.1 _ eBI.symm hsm_VD
      have heq : eBI.symm.toRingHom.comp
          ((((iD ≫ π_prev ≫ sX0).appLE ⊤ V_D le_top).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)) = algebraMap ℂ (B ⧸ I) := by
        rw [← hcomp_C, ← RingHom.comp_assoc]
        ext c
        simp
      rwa [heq] at hback
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1) (R := ℂ)
      (S := B ⧸ I)).mp hsm_BI
  -- Show I vanishes under ev0B : B →ₐ[ℂ] ℂ
  let ev0B : B →ₐ[ℂ] ℂ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := ev0Poly) fun y => by
      rcases y with ⟨_, m, rfl⟩
      rw [map_pow]
      exact (Ne.isUnit hh0).pow m
  have hev0B_eq : ∀ p : Poly3, ev0B (algebraMap Poly3 B p) = ev0Poly p :=
    fun p => IsLocalization.lift_eq _ p
  have hI0 : ∀ q ∈ I, ev0B q = 0 := by
    intro q hq
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) q
    have hqp' : q * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
    have hpI : algebraMap Poly3 B p ∈ I := hqp' ▸ I.mul_mem_right _ hq
    have hp_ker : eB (algebraMap Poly3 B p) ∈ iD.ker.ideal ⟨V_X1, hVX1_aff⟩ := hpI
    have hp1_zl : p1 ∈ X₁.zeroLocus (U := V_X1) (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) :=
      (iD.ker.mem_support_iff_of_mem (U := ⟨V_X1, hVX1_aff⟩) hp1_VX1).mp hp1_in_D
    have hp1_not_basic : p1 ∉ X₁.basicOpen (eB (algebraMap Poly3 B p)) :=
      ((Scheme.mem_zeroLocus_iff X₁ (iD.ker.ideal ⟨V_X1, hVX1_aff⟩ : Set Γ(X₁, V_X1)) p1).mp hp1_zl)
        _ hp_ker
    have hbasic_eq : X₁.basicOpen (eB (algebraMap Poly3 B p)) =
        V_X1 ⊓ π_prev ⁻¹ᵁ PrimeSpectrum.basicOpen p := by
      rw [heB_poly p]
      dsimp only [Scheme.Hom.appLE]
      rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
        ← Scheme.preimage_basicOpen, ← basicOpen_eq_of_affine (R := CommRingCat.of Poly3) p]
    rw [hbasic_eq] at hp1_not_basic
    have hp0_not_p : p0X ∉ PrimeSpectrum.basicOpen p := fun hp0p =>
      hp1_not_basic ⟨hp1_VX1, by change π_prev.base p1 ∈ PrimeSpectrum.basicOpen p; rwa [hπ_p1]⟩
    have hev0p : ev0Poly p = 0 := by
      by_contra hne
      exact hp0_not_p hne
    have hmul := congr_arg ev0B hqp'
    rw [map_mul, hev0B_eq, hev0B_eq, map_pow, hev0p] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero m hh0)
  -- Step 5.2: Extract formal curve and build lifted morphisms g̃_lam : Spec PS2 ⟶ X₂
  obtain ⟨u, v, k0, α, Jinv, huI, hvI, hα0, hαk0, hαI, hJinv_R, hJinv_L⟩ :=
    extract_formal_curve_from_smooth1 h hh0 I hI0
  let G : Fin 3 → Poly3 := ![u, v, MvPolynomial.X k0]
  let target (lam : ℂ) : ℕ → Fin 3 → PS1 := fun n =>
    match n with
    | 0 => ![0, 0, α k0]
    | 1 => ![PowerSeries.C lam, 1, 0]
    | _ + 2 => 0
  let Γ (lam : ℂ) : Fin 3 → PS2 :=
    fun j => PowerSeries.mk (fun n => PowerSeries.coeff n (newtonTrunc G α Jinv (target lam) n j))
  have hsolve : ∀ lam : ℂ,
      (∀ j, PowerSeries.constantCoeff (Γ lam j) = α j) ∧
      (∀ i, MvPolynomial.aeval (Γ lam) (G i) =
        PowerSeries.mk (fun n => target lam n i)) := fun lam =>
    let hs := solve_formal_system G α Jinv (target lam) hJinv_R (by
      intro i; fin_cases i
      · exact hαI u huI
      · exact hαI v hvI
      · simp [G, target])
    ⟨hs.1, hs.2.1⟩
  have hΓ_u : ∀ lam : ℂ, MvPolynomial.aeval (Γ lam) u =
      PowerSeries.C (PowerSeries.C lam) * PowerSeries.X := fun lam => by
    have h0 := (hsolve lam).2 0
    change MvPolynomial.aeval (Γ lam) u = PowerSeries.mk (fun n => target lam n 0) at h0
    rw [h0]
    apply PowerSeries.ext
    intro n
    match n with
    | 0 => simp [target]
    | 1 => simp [target]
    | n + 2 => simp [target]
  have hΓ_v : ∀ lam : ℂ, MvPolynomial.aeval (Γ lam) v = PowerSeries.X := fun lam => by
    have h1 := (hsolve lam).2 1
    change MvPolynomial.aeval (Γ lam) v = PowerSeries.mk (fun n => target lam n 1) at h1
    rw [h1]
    apply PowerSeries.ext
    intro n
    match n with
    | 0 => simp [target]
    | 1 => simp [target]
    | n + 2 => simp [target, PowerSeries.coeff_X]
  let ct : PS2 →+* ℂ := PowerSeries.constantCoeff.comp PowerSeries.constantCoeff
  have hct_unit : ∀ z : PS2, IsUnit z ↔ ct z ≠ 0 := fun z => by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero]
    rfl
  have hct_aeval : ∀ (lam : ℂ) (p : Poly3), ct (MvPolynomial.aeval (Γ lam) p) = ev0Poly p := by
    intro lam p
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff (MvPolynomial.aeval (Γ lam) p)) = _
    rw [constantCoeff_aeval_PS2]
    have hαeq : (fun j => PowerSeries.constantCoeff (Γ lam j)) = α := funext (hsolve lam).1
    rw [hαeq, constantCoeff_aeval_PS1]
    have h0eq : (fun j => PowerSeries.constantCoeff (α j)) = ![0, 0, 0] := by
      funext j; rw [hα0 j]; fin_cases j <;> rfl
    rw [h0eq]; rfl
  let Φ_B (lam : ℂ) : B →ₐ[ℂ] PS2 :=
    IsLocalization.liftAlgHom (M := Submonoid.powers h)
      (f := MvPolynomial.aeval (Γ lam)) fun y => by
      rcases y with ⟨_, m, rfl⟩
      rw [map_pow]
      exact ((hct_unit _).mpr (by rw [hct_aeval lam h]; exact hh0)).pow m
  have hΦB_eq : ∀ (lam : ℂ) (p : Poly3),
      Φ_B lam (algebraMap Poly3 B p) = MvPolynomial.aeval (Γ lam) p :=
    fun lam p => IsLocalization.lift_eq _ p
  let φ (lam : ℂ) : Γ(X₁, V_X1) →+* PS2 := (Φ_B lam).toRingHom.comp eB.symm.toRingHom
  have hφ_poly : ∀ (lam : ℂ) (p : Poly3),
      φ lam (eB (algebraMap Poly3 B p)) = MvPolynomial.aeval (Γ lam) p := fun lam p => by
    dsimp only [φ, RingHom.comp_apply]
    exact (congr_arg (Φ_B lam) (eB.symm_apply_apply _)).trans (hΦB_eq lam p)
  have hct_φ : ∀ (lam : ℂ) (r : Γ(X₁, V_X1)), ct (φ lam r) = ev0B (eB.symm r) := by
    intro lam r
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) (eB.symm r)
    have hqp' : eB.symm r * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
    have h1 := congr_arg (fun z => ct (Φ_B lam z)) hqp'
    rw [map_mul, map_mul, hΦB_eq, hΦB_eq, map_pow, map_pow, hct_aeval lam p, hct_aeval lam h] at h1
    have h2 := congr_arg ev0B hqp'
    rw [map_mul, hev0B_eq, hev0B_eq, map_pow] at h2
    have hdiff : (ct (φ lam r) - ev0B (eB.symm r)) * ev0Poly h ^ m = 0 := by
      change (ct (Φ_B lam (eB.symm r)) - ev0B (eB.symm r)) * ev0Poly h ^ m = 0
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero m hh0))
  let SpecPS2 : Scheme.{0} := Spec (CommRingCat.of PS2)
  let g_lam (lam : ℂ) : SpecPS2 ⟶ X₁ :=
    Spec.map (CommRingCat.ofHom (φ lam)) ≫ hVX1_aff.fromSpec
  -- Pullback of iD.ker along g_lam is Cartier, generated by PowerSeries.X
  have hmap_φ : ∀ lam : ℂ,
      Ideal.map (φ lam) (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) = Ideal.span {(PowerSeries.X : PS2)} := by
    intro lam
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hqI : eB.symm r ∈ I := by
        change eB (eB.symm r) ∈ iD.ker.ideal ⟨V_X1, hVX1_aff⟩
        rwa [eB.apply_symm_apply]
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) (eB.symm r)
      have hqp' : eB.symm r * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
      have hpI : algebraMap Poly3 B p ∈ I := hqp' ▸ I.mul_mem_right _ hqI
      have hmul := congr_arg (Φ_B lam) hqp'
      rw [map_mul, hΦB_eq, hΦB_eq, map_pow] at hmul
      have hconst0 : PowerSeries.constantCoeff (MvPolynomial.aeval (Γ lam) p) = 0 := by
        rw [constantCoeff_aeval_PS2]
        have hαeq : (fun j => PowerSeries.constantCoeff (Γ lam j)) = α := funext (hsolve lam).1
        rw [hαeq]
        exact hαI p hpI
      have hdvd_p : (PowerSeries.X : PS2) ∣ MvPolynomial.aeval (Γ lam) p :=
        PowerSeries.X_dvd_iff.mpr hconst0
      have hh_u : IsUnit (MvPolynomial.aeval (Γ lam) h ^ m) :=
        ((hct_unit _).mpr (by rw [hct_aeval lam h]; exact hh0)).pow m
      rcases hdvd_p with ⟨w, hw⟩
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨w * ((hh_u.unit⁻¹ : PS2ˣ) : PS2), ?_⟩
      have hinv : MvPolynomial.aeval (Γ lam) h ^ m * ((hh_u.unit⁻¹ : PS2ˣ) : PS2) = 1 :=
        hh_u.unit.mul_inv
      have hmul' : φ lam r * MvPolynomial.aeval (Γ lam) h ^ m = PowerSeries.X * w :=
        hmul.trans hw
      calc φ lam r = φ lam r *
            (MvPolynomial.aeval (Γ lam) h ^ m * ((hh_u.unit⁻¹ : PS2ˣ) : PS2)) := by
            rw [hinv, mul_one]
        _ = (φ lam r * MvPolynomial.aeval (Γ lam) h ^ m) * ((hh_u.unit⁻¹ : PS2ˣ) : PS2) := by ring
        _ = PowerSeries.X * (w * ((hh_u.unit⁻¹ : PS2ˣ) : PS2)) := by rw [hmul']; ring
    · rw [Ideal.span_singleton_le_iff_mem]
      have hv_ker : eB (algebraMap Poly3 B v) ∈ iD.ker.ideal ⟨V_X1, hVX1_aff⟩ := hvI
      have hv_eq : φ lam (eB (algebraMap Poly3 B v)) = PowerSeries.X := by
        rw [hφ_poly, hΓ_v]
      rw [← hv_eq]
      exact Ideal.mem_map_of_mem _ hv_ker
  have hg_le : ∀ lam : ℂ, (⊤ : SpecPS2.Opens) ≤ (g_lam lam) ⁻¹ᵁ V_X1 := fun lam s _ => by
    show hVX1_aff.fromSpec.base (Spec.map (CommRingCat.ofHom (φ lam)) s) ∈ (V_X1 : Set X₁)
    rw [← hVX1_aff.range_fromSpec]
    exact ⟨_, rfl⟩
  have hg_app : ∀ lam : ℂ,
      (g_lam lam).appLE V_X1 ⊤ (hg_le lam) =
      CommRingCat.ofHom (φ lam) ≫ (Scheme.ΓSpecIso (CommRingCat.of PS2)).inv := by
    intro lam
    have hstep : hVX1_aff.fromSpec.appLE V_X1 ⊤ (hVX1_aff.fromSpec_preimage_self.symm.le) ≫
        (Spec.map (CommRingCat.ofHom (φ lam))).appLE ⊤ ⊤ le_top =
        (g_lam lam).appLE V_X1 ⊤ (hg_le lam) :=
      scheme_appLE_comp (Spec.map (CommRingCat.ofHom (φ lam))) hVX1_aff.fromSpec
        hVX1_aff.fromSpec_preimage_self.symm.le le_top
    rw [← hstep]
    have hfrom_le : hVX1_aff.fromSpec.appLE V_X1 ⊤ (hVX1_aff.fromSpec_preimage_self.symm.le) =
        (Scheme.ΓSpecIso Γ(X₁, V_X1)).inv := by
      dsimp only [Scheme.Hom.appLE]
      rw [hVX1_aff.fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp]
      have hid : (Spec Γ(X₁, V_X1)).presheaf.map
          ((eqToHom hVX1_aff.fromSpec_preimage_self).op ≫
            (homOfLE hVX1_aff.fromSpec_preimage_self.symm.le).op) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [hid, Category.comp_id]
    rw [hfrom_le, appLE_top_eq_app]
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (φ lam))).symm
  have hcart_g : ∀ lam : ℂ, PullbackIsCartier (g_lam lam) iD.ker := by
    intro lam t
    let eΓ : PS2 ≃+* Γ(SpecPS2, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of PS2)).symm.commRingCatIsoToRingEquiv
    refine ⟨⟨V_X1, hVX1_aff⟩, ⟨⊤, isAffineOpen_top SpecPS2⟩, trivial, hg_le lam,
      eΓ PowerSeries.X, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff]
      have hXne : (PowerSeries.X : PS2) ≠ 0 := PowerSeries.X_ne_zero
      have hright : ∀ z : Γ(SpecPS2, ⊤), z * eΓ PowerSeries.X = 0 → z = 0 := fun z hz => by
        apply eΓ.symm.injective
        rw [map_zero]
        have h1 : eΓ.symm z * PowerSeries.X = 0 := by
          apply eΓ.injective
          rw [map_mul, eΓ.apply_symm_apply, map_zero]
          exact hz
        exact (mul_eq_zero.mp h1).resolve_right hXne
      exact ⟨fun z hz => hright z (mul_comm _ z ▸ hz), hright⟩
    · rw [hg_app lam]
      change Ideal.map (eΓ.toRingHom.comp (φ lam)) (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) =
        Ideal.span {eΓ PowerSeries.X}
      rw [← Ideal.map_map, hmap_φ lam, Ideal.map_span, Set.image_singleton]
      rfl
  -- Unique lifts g̃_lam : SpecPS2 ⟶ X₂
  have hlift_ex : ∀ lam : ℂ, ∃ g_tilde : SpecPS2 ⟶ X₂, g_tilde ≫ π_step = g_lam lam :=
    fun lam => (hbl.universal (g_lam lam) (hcart_g lam)).exists
  choose g_tilde hg_tilde using hlift_ex
  -- Step 5.3: Local-ring property of PS2 and fiber membership π_step(q_lam) = p1
  let m_max : SpecPS2 := ⟨RingHom.ker ct, RingHom.ker_isPrime ct⟩
  let q_lam (lam : ℂ) : X₂ := (g_tilde lam).base m_max
  have hlocal_PS2 : ∀ (W : SpecPS2.Opens), m_max ∈ W → W = ⊤ := by
    intro W hmW
    obtain ⟨z_top, hz_le, hm_z⟩ :=
      (isAffineOpen_top SpecPS2).exists_basicOpen_le ⟨m_max, hmW⟩ trivial
    let z : PS2 := (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom.hom z_top
    have hz_eq : SpecPS2.basicOpen z_top = PrimeSpectrum.basicOpen z := by
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of PS2)).inv.hom z = z_top :=
        congr_arg (fun g : Γ(SpecPS2, ⊤) ⟶ Γ(SpecPS2, ⊤) => g.hom z_top)
          (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom_inv_id
      rw [← hinv]
      exact basicOpen_eq_of_affine (R := CommRingCat.of PS2) z
    rw [hz_eq] at hz_le hm_z
    have hz_unit : IsUnit z := (hct_unit z).mpr hm_z
    apply le_antisymm le_top
    refine le_trans ?_ hz_le
    intro P _
    change z ∉ P.asIdeal
    intro hmem
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hz_unit)
  have hπ_q : ∀ lam : ℂ, π_step.base (q_lam lam) = p1 := by
    intro lam
    have hcomp_pt : π_step.base (q_lam lam) = (g_lam lam).base m_max := by
      have := congr_arg (fun g : SpecPS2 ⟶ X₁ => g.base m_max) (hg_tilde lam)
      exact this
    rw [hcomp_pt]
    change hVX1_aff.fromSpec.base (PrimeSpectrum.comap (φ lam) m_max) = p1
    have hprime_eq : PrimeSpectrum.comap (φ lam) m_max = hVX1_aff.primeIdealOf ⟨p1, hp1_VX1⟩ := by
      apply PrimeSpectrum.ext
      ext r
      change ct (φ lam r) = 0 ↔ r ∈ (hVX1_aff.primeIdealOf ⟨p1, hp1_VX1⟩).asIdeal
      rw [hct_φ lam r]
      have hmem_basic : r ∉ (hVX1_aff.primeIdealOf ⟨p1, hp1_VX1⟩).asIdeal ↔
          p1 ∈ X₁.basicOpen r := by
        have h1 := hVX1_aff.fromSpec_preimage_basicOpen r
        have h2 : hVX1_aff.primeIdealOf ⟨p1, hp1_VX1⟩ ∈
            hVX1_aff.fromSpec ⁻¹ᵁ X₁.basicOpen r ↔
            p1 ∈ X₁.basicOpen r := by
          change hVX1_aff.fromSpec.base (hVX1_aff.primeIdealOf ⟨p1, hp1_VX1⟩) ∈ X₁.basicOpen r ↔ _
          rw [hVX1_aff.fromSpec_primeIdealOf]
        rw [h1] at h2
        exact h2
      rw [← not_iff_not, hmem_basic]
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hqp⟩ := IsLocalization.surj (Submonoid.powers h) (eB.symm r)
      have hqp' : eB.symm r * algebraMap Poly3 B (h ^ m) = algebraMap Poly3 B p := hqp
      have hr_mul : r * eB (algebraMap Poly3 B (h ^ m)) = eB (algebraMap Poly3 B p) := by
        have := congr_arg eB hqp'
        simpa [map_mul] using this
      have hbasic_p : X₁.basicOpen (eB (algebraMap Poly3 B p)) =
          V_X1 ⊓ π_prev ⁻¹ᵁ PrimeSpectrum.basicOpen p := by
        rw [heB_poly p]
        dsimp only [Scheme.Hom.appLE]
        rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
          ← Scheme.preimage_basicOpen, ← basicOpen_eq_of_affine (R := CommRingCat.of Poly3) p]
      have hbasic_hm : X₁.basicOpen (eB (algebraMap Poly3 B (h ^ m))) =
          V_X1 ⊓ π_prev ⁻¹ᵁ PrimeSpectrum.basicOpen (h ^ m) := by
        rw [heB_poly (h ^ m)]
        dsimp only [Scheme.Hom.appLE]
        rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
          ← Scheme.preimage_basicOpen,
          ← basicOpen_eq_of_affine (R := CommRingCat.of Poly3) (h ^ m)]
      have hp1_hm : p1 ∈ X₁.basicOpen (eB (algebraMap Poly3 B (h ^ m))) := by
        rw [hbasic_hm]
        refine ⟨hp1_VX1, ?_⟩
        change π_prev.base p1 ∈ PrimeSpectrum.basicOpen (h ^ m)
        rw [hπ_p1]
        change ev0Poly (h ^ m) ≠ 0
        rw [map_pow]
        exact pow_ne_zero m hh0
      have hmul_ev : ev0B (eB.symm r) * ev0Poly h ^ m = ev0Poly p := by
        have := congr_arg ev0B hqp'
        rw [map_mul, hev0B_eq, hev0B_eq, map_pow] at this
        exact this
      constructor
      · intro hne
        have hpne : ev0Poly p ≠ 0 := by
          rw [← hmul_ev]
          exact mul_ne_zero hne (pow_ne_zero m hh0)
        have hp1_p : p1 ∈ X₁.basicOpen (eB (algebraMap Poly3 B p)) := by
          rw [hbasic_p]
          exact ⟨hp1_VX1, by change π_prev.base p1 ∈ PrimeSpectrum.basicOpen p; rwa [hπ_p1]⟩
        rw [← hr_mul, Scheme.basicOpen_mul] at hp1_p
        exact hp1_p.1
      · intro hp1_r
        have hp1_p : p1 ∈ X₁.basicOpen (eB (algebraMap Poly3 B p)) := by
          rw [← hr_mul, Scheme.basicOpen_mul]
          exact ⟨hp1_r, hp1_hm⟩
        rw [hbasic_p] at hp1_p
        have hpne : ev0Poly p ≠ 0 := by
          have := hp1_p.2
          change π_prev.base p1 ∈ PrimeSpectrum.basicOpen p at this
          rwa [hπ_p1] at this
        intro h0
        rw [h0, zero_mul] at hmul_ev
        exact hpne hmul_ev.symm
    rw [hprime_eq]
    exact hVX1_aff.fromSpec_primeIdealOf ⟨p1, hp1_VX1⟩
  -- Helper: given q = q_lam, extract an affine open W_0 ≤ π_step⁻¹(V_X1) around q where
  -- π_step*(iD.ker) = (e_0) and ρ_lam(e_0) = d_lam * X with IsUnit d_lam
  have hcartier_at_q : ∀ (q : X₂), π_step.base q = p1 →
      ∃ (W_0 : X₂.Opens) (hW0_aff : IsAffineOpen W_0) (_hq : q ∈ W_0)
        (hW0_le : W_0 ≤ π_step ⁻¹ᵁ V_X1) (e_0 : Γ(X₂, W_0)),
        Ideal.map (π_step.appLE V_X1 W_0 hW0_le).hom (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) =
          Ideal.span {e_0} := by
    intro q hπq
    obtain ⟨U_q, W_q, hq_Wq, hWq_le, e_q, _, he_q⟩ := hbl.cartier q
    have hp1_Uq : p1 ∈ U_q.1 := hπq ▸ hWq_le hq_Wq
    obtain ⟨r_1, r_2, hU0_eq, hp1_U0⟩ :=
      exists_basicOpen_le_affine_inter U_q.2 hVX1_aff p1 ⟨hp1_Uq, hp1_VX1⟩
    let U_0 : X₁.Opens := X₁.basicOpen r_1
    have hU0_aff : IsAffineOpen U_0 := U_q.2.basicOpen r_1
    have hU0_le_Uq : U_0 ≤ U_q.1 := X₁.basicOpen_le r_1
    have hU0_le_VX1 : U_0 ≤ V_X1 := by
      change X₁.basicOpen r_1 ≤ V_X1
      rw [hU0_eq]
      exact X₁.basicOpen_le r_2
    have hq_inter : q ∈ W_q.1 ⊓ π_step ⁻¹ᵁ U_0 := ⟨hq_Wq, by change π_step.base q ∈ U_0; rwa [hπq]⟩
    obtain ⟨r_W, hW0_le_inter, hq_W0⟩ := W_q.2.exists_basicOpen_le ⟨q, hq_inter⟩ hq_Wq
    let W_0 : X₂.Opens := X₂.basicOpen r_W
    have hW0_aff : IsAffineOpen W_0 := W_q.2.basicOpen r_W
    have hW0_le_Wq : W_0 ≤ W_q.1 := X₂.basicOpen_le r_W
    have hW0_le_U0 : W_0 ≤ π_step ⁻¹ᵁ U_0 := hW0_le_inter.trans inf_le_right
    have hW0_le_VX1 : W_0 ≤ π_step ⁻¹ᵁ V_X1 := fun x hx => hU0_le_VX1 (hW0_le_U0 hx)
    let e_0 : Γ(X₂, W_0) := X₂.presheaf.map (homOfLE hW0_le_Wq).op e_q
    refine ⟨W_0, hW0_aff, hq_W0, hW0_le_VX1, e_0, ?_⟩
    have hmap_VX1 : Ideal.map (X₁.presheaf.map (homOfLE hU0_le_VX1).op).hom
        (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) = iD.ker.ideal ⟨U_0, hU0_aff⟩ :=
      iD.ker.map_ideal (U := ⟨U_0, hU0_aff⟩) (V := ⟨V_X1, hVX1_aff⟩) hU0_le_VX1
    have hmap_Uq : Ideal.map (X₁.presheaf.map (homOfLE hU0_le_Uq).op).hom
        (iD.ker.ideal U_q) = iD.ker.ideal ⟨U_0, hU0_aff⟩ :=
      iD.ker.map_ideal (U := ⟨U_0, hU0_aff⟩) (V := U_q) hU0_le_Uq
    have happ_VX1 : π_step.appLE V_X1 W_0 hW0_le_VX1 =
        X₁.presheaf.map (homOfLE hU0_le_VX1).op ≫ π_step.appLE U_0 W_0 hW0_le_U0 :=
      (Scheme.Hom.map_appLE π_step hW0_le_U0 (homOfLE hU0_le_VX1).op).symm
    have happ_Uq1 : π_step.appLE U_q.1 W_0 (fun x hx => hU0_le_Uq (hW0_le_U0 hx)) =
        X₁.presheaf.map (homOfLE hU0_le_Uq).op ≫ π_step.appLE U_0 W_0 hW0_le_U0 :=
      (Scheme.Hom.map_appLE π_step hW0_le_U0 (homOfLE hU0_le_Uq).op).symm
    have happ_Uq2 : π_step.appLE U_q.1 W_0 (fun x hx => hU0_le_Uq (hW0_le_U0 hx)) =
        π_step.appLE U_q.1 W_q.1 hWq_le ≫ X₂.presheaf.map (homOfLE hW0_le_Wq).op :=
      (Scheme.Hom.appLE_map π_step hWq_le (homOfLE hW0_le_Wq).op).symm
    rw [happ_VX1, CommRingCat.hom_comp, ← Ideal.map_map, hmap_VX1, ← hmap_Uq, Ideal.map_map,
      ← CommRingCat.hom_comp, ← happ_Uq1, happ_Uq2, CommRingCat.hom_comp, ← Ideal.map_map, he_q,
      Ideal.map_span, Set.image_singleton]
  -- Helper: global ring hom ρ_lam : Γ(X₂, W_0) →+* PS2 whenever q_lam ∈ W_0
  have hrho_prop : ∀ (lam : ℂ) (W_0 : X₂.Opens) (hW0_aff : IsAffineOpen W_0)
      (hqW : q_lam lam ∈ W_0) (hW0_le : W_0 ≤ π_step ⁻¹ᵁ V_X1) (e_0 : Γ(X₂, W_0)),
      Ideal.map (π_step.appLE V_X1 W_0 hW0_le).hom (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) =
        Ideal.span {e_0} →
      ∃ (ρ : Γ(X₂, W_0) →+* PS2) (d_u : PS2),
        IsUnit d_u ∧
        ρ e_0 = d_u * PowerSeries.X ∧
        (∀ r : Γ(X₁, V_X1), ρ ((π_step.appLE V_X1 W_0 hW0_le).hom r) = φ lam r) ∧
        (RingHom.ker (ct.comp ρ) = (hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩).asIdeal) := by
    intro lam W_0 hW0_aff hqW hW0_le e_0 he0
    have hpre_top : (g_tilde lam) ⁻¹ᵁ W_0 = ⊤ := hlocal_PS2 ((g_tilde lam) ⁻¹ᵁ W_0) hqW
    let ρ : Γ(X₂, W_0) →+* PS2 :=
      ((g_tilde lam).appLE W_0 ⊤ (hpre_top ▸ le_rfl) ≫
        (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom).hom
    have hρ_comp : ∀ r : Γ(X₁, V_X1), ρ ((π_step.appLE V_X1 W_0 hW0_le).hom r) = φ lam r := by
      intro r
      have hcomp_app :
          π_step.appLE V_X1 W_0 hW0_le ≫ (g_tilde lam).appLE W_0 ⊤ (hpre_top ▸ le_rfl) =
          (g_lam lam).appLE V_X1 ⊤ (hg_le lam) := by
        have hcongr : ∀ (m1 m2 : SpecPS2 ⟶ X₁) (_hm : m1 = m2) (h1 : ⊤ ≤ m1 ⁻¹ᵁ V_X1)
            (h2 : ⊤ ≤ m2 ⁻¹ᵁ V_X1), m1.appLE V_X1 ⊤ h1 = m2.appLE V_X1 ⊤ h2 := by
          rintro m _ rfl _ _; rfl
        exact (scheme_appLE_comp (g_tilde lam) π_step hW0_le (hpre_top ▸ le_rfl)).trans
          (hcongr _ _ (hg_tilde lam) _ (hg_le lam))
      have h1 := congr_arg (fun g : Γ(X₁, V_X1) ⟶ CommRingCat.of PS2 => g.hom r)
        (by
          show π_step.appLE V_X1 W_0 hW0_le ≫
            ((g_tilde lam).appLE W_0 ⊤ (hpre_top ▸ le_rfl) ≫
              (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom) = CommRingCat.ofHom (φ lam)
          rw [← Category.assoc, hcomp_app, hg_app lam, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
      exact h1
    have hρ_map : Ideal.map ρ (Ideal.span {e_0}) = Ideal.span {(PowerSeries.X : PS2)} := by
      rw [← he0, Ideal.map_map]
      have hcomp_rh : ρ.comp (π_step.appLE V_X1 W_0 hW0_le).hom = φ lam := RingHom.ext hρ_comp
      rw [hcomp_rh]
      exact hmap_φ lam
    have he0_mem : ρ e_0 ∈ Ideal.span {(PowerSeries.X : PS2)} := by
      rw [← hρ_map]
      exact Ideal.mem_map_of_mem ρ (Ideal.subset_span rfl)
    obtain ⟨d_u, hd_u⟩ := Ideal.mem_span_singleton.mp he0_mem
    have hv_mem : (π_step.appLE V_X1 W_0 hW0_le).hom (eB (algebraMap Poly3 B v)) ∈
        Ideal.span {e_0} := by
      rw [← he0]
      exact Ideal.mem_map_of_mem _ hvI
    obtain ⟨b_0, hb_0⟩ := Ideal.mem_span_singleton.mp hv_mem
    have hb_mul : ρ b_0 * (d_u * PowerSeries.X) = PowerSeries.X := by
      have h1 := congr_arg ρ hb_0
      rw [hρ_comp, hφ_poly, hΓ_v, map_mul, hd_u] at h1
      linear_combination -h1
    have hbd1 : ρ b_0 * d_u = 1 := by
      apply mul_right_cancel₀ (PowerSeries.X_ne_zero (R := PS1))
      rw [one_mul]
      linear_combination hb_mul
    have hdu_unit : IsUnit d_u := IsUnit.of_mul_eq_one (ρ b_0) (mul_comm d_u (ρ b_0) ▸ hbd1)
    have hker_eq : RingHom.ker (ct.comp ρ) = (hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩).asIdeal := by
      have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := g_tilde lam)
        W_0 hW0_aff ⊤ (isAffineOpen_top SpecPS2) (hpre_top ▸ le_rfl) (x := m_max) trivial
      have htop_prime : (isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩ =
          PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom.hom m_max := by
        apply PrimeSpectrum.ext
        ext r_top
        have h1 : (isAffineOpen_top SpecPS2).fromSpec.base
            ((isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩) = m_max :=
          (isAffineOpen_top SpecPS2).fromSpec_primeIdealOf ⟨m_max, trivial⟩
        have h2 : r_top ∉ ((isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩).asIdeal ↔
            m_max ∈ SpecPS2.basicOpen r_top := by
          have hpre := (isAffineOpen_top SpecPS2).fromSpec_preimage_basicOpen r_top
          have hmem : (isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩ ∈
              (isAffineOpen_top SpecPS2).fromSpec ⁻¹ᵁ SpecPS2.basicOpen r_top ↔
              m_max ∈ SpecPS2.basicOpen r_top := by
            have hdef : ((isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩ ∈
                (isAffineOpen_top SpecPS2).fromSpec ⁻¹ᵁ SpecPS2.basicOpen r_top) ↔
                (isAffineOpen_top SpecPS2).fromSpec.base
                  ((isAffineOpen_top SpecPS2).primeIdealOf ⟨m_max, trivial⟩) ∈
                  SpecPS2.basicOpen r_top := Iff.rfl
            rw [hdef, h1]
          rw [hpre] at hmem
          exact hmem
        have h3 : m_max ∈ SpecPS2.basicOpen r_top ↔
            (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom.hom r_top ∉ m_max.asIdeal := by
          let z := (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom.hom r_top
          have hz_inv : (Scheme.ΓSpecIso (CommRingCat.of PS2)).inv.hom z = r_top :=
            congr_arg (fun g : Γ(SpecPS2, ⊤) ⟶ Γ(SpecPS2, ⊤) => g.hom r_top)
              (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom_inv_id
          rw [← hz_inv, basicOpen_eq_of_affine (R := CommRingCat.of PS2) z]
          have hhom_inv : (Scheme.ΓSpecIso (CommRingCat.of PS2)).hom.hom
              ((Scheme.ΓSpecIso (CommRingCat.of PS2)).inv.hom z) = z :=
            congr_arg (fun g : CommRingCat.of PS2 ⟶ CommRingCat.of PS2 => g.hom z)
              (Scheme.ΓSpecIso (CommRingCat.of PS2)).inv_hom_id
          rw [hhom_inv]
          rfl
        rw [← not_iff_not, h2, h3]
        rfl
      rw [htop_prime] at hcomap
      have hcomap' : PrimeSpectrum.comap ρ m_max = hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩ := by
        rw [← hcomap]
        apply PrimeSpectrum.ext
        rfl
      have hEq_ideal := congr_arg PrimeSpectrum.asIdeal hcomap'
      exact hEq_ideal
    exact ⟨ρ, d_u, hdu_unit, hd_u.trans (mul_comm _ _), hρ_comp, hker_eq⟩
  -- Step 5.4: Injectivity of lam ↦ q_lam
  have hq_inj : Function.Injective q_lam := by
    intro lam1 lam2 hq_eq
    by_contra hne
    obtain ⟨W_0, hW0_aff, hqW, hW0_le, e_0, he0⟩ := hcartier_at_q (q_lam lam1) (hπ_q lam1)
    obtain ⟨ρ1, d1, hd1_u, hρ1_e0, hρ1_comp, hker1⟩ :=
      hrho_prop lam1 W_0 hW0_aff hqW hW0_le e_0 he0
    have hqW2 : q_lam lam2 ∈ W_0 := hq_eq ▸ hqW
    obtain ⟨ρ2, d2, hd2_u, hρ2_e0, hρ2_comp, hker2⟩ :=
      hrho_prop lam2 W_0 hW0_aff hqW2 hW0_le e_0 he0
    have hker12 : RingHom.ker (ct.comp ρ1) = RingHom.ker (ct.comp ρ2) := by
      rw [hker1, hker2]
      congr 1
      exact congr_arg (hW0_aff.primeIdealOf) (Subtype.ext hq_eq)
    have hu_mem : (π_step.appLE V_X1 W_0 hW0_le).hom (eB (algebraMap Poly3 B u)) ∈
        Ideal.span {e_0} := he0 ▸ Ideal.mem_map_of_mem _ huI
    have hv_mem : (π_step.appLE V_X1 W_0 hW0_le).hom (eB (algebraMap Poly3 B v)) ∈
        Ideal.span {e_0} := he0 ▸ Ideal.mem_map_of_mem _ hvI
    obtain ⟨a_0, ha_0⟩ := Ideal.mem_span_singleton.mp hu_mem
    obtain ⟨b_0, hb_0⟩ := Ideal.mem_span_singleton.mp hv_mem
    have hratio : ∀ (lam : ℂ) (ρ : Γ(X₂, W_0) →+* PS2) (d_u : PS2),
        IsUnit d_u → ρ e_0 = d_u * PowerSeries.X →
        (∀ r, ρ ((π_step.appLE V_X1 W_0 hW0_le).hom r) = φ lam r) →
        ct (ρ b_0) ≠ 0 ∧ ct (ρ a_0) = lam * ct (ρ b_0) := by
      intro lam ρ d_u hdu hre hrc
      have ha_eq : ρ a_0 * d_u * PowerSeries.X =
          PowerSeries.C (PowerSeries.C lam) * PowerSeries.X := by
        have h1 := congr_arg ρ ha_0
        rw [hrc, hφ_poly, hΓ_u, map_mul, hre] at h1
        linear_combination -h1
      have hb_eq : ρ b_0 * d_u * PowerSeries.X = PowerSeries.X := by
        have h1 := congr_arg ρ hb_0
        rw [hrc, hφ_poly, hΓ_v, map_mul, hre] at h1
        linear_combination -h1
      have ha_c : ρ a_0 * d_u = PowerSeries.C (PowerSeries.C lam) :=
        mul_right_cancel₀ PowerSeries.X_ne_zero ha_eq
      have hb_c : ρ b_0 * d_u = 1 :=
        mul_right_cancel₀ PowerSeries.X_ne_zero (by simpa using hb_eq)
      have hct_a := congr_arg ct ha_c
      have hct_b := congr_arg ct hb_c
      simp only [map_mul, map_one] at hct_a hct_b
      have hct_lam : ct (PowerSeries.C (PowerSeries.C lam)) = lam := by simp [ct]
      rw [hct_lam] at hct_a
      have hct_d_ne : ct d_u ≠ 0 := (hdu.map ct).ne_zero
      have hct_b_ne : ct (ρ b_0) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hct_b; exact zero_ne_one hct_b
      refine ⟨hct_b_ne, ?_⟩
      apply mul_right_cancel₀ hct_d_ne
      rw [hct_a, mul_assoc, hct_b, mul_one]
    obtain ⟨_, hrat1⟩ := hratio lam1 ρ1 d1 hd1_u hρ1_e0 hρ1_comp
    obtain ⟨hb2_ne, hrat2⟩ := hratio lam2 ρ2 d2 hd2_u hρ2_e0 hρ2_comp
    let lam1_W0 : Γ(X₂, W_0) :=
      (π_step.appLE V_X1 W_0 hW0_le).hom (eB (algebraMap ℂ B lam1))
    have hρ_lam1 : ∀ (lam : ℂ) (ρ : Γ(X₂, W_0) →+* PS2),
        (∀ r, ρ ((π_step.appLE V_X1 W_0 hW0_le).hom r) = φ lam r) →
        ct (ρ lam1_W0) = lam1 := fun lam ρ hrc => by
      dsimp only [lam1_W0]
      rw [hrc]
      have : φ lam (eB (algebraMap ℂ B lam1)) = algebraMap ℂ PS2 lam1 := by
        change Φ_B lam (eB.symm (eB (algebraMap ℂ B lam1))) = _
        rw [eB.symm_apply_apply, AlgHom.commutes]
      rw [this]
      simp [ct, PowerSeries.algebraMap_apply]
    have hmem1 : a_0 - lam1_W0 * b_0 ∈ RingHom.ker (ct.comp ρ1) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, map_sub, map_mul, map_sub, map_mul,
        hρ_lam1 lam1 ρ1 hρ1_comp, hrat1, sub_self]
    have hmem2 : a_0 - lam1_W0 * b_0 ∈ RingHom.ker (ct.comp ρ2) := hker12 ▸ hmem1
    rw [RingHom.mem_ker, RingHom.comp_apply, map_sub, map_mul, map_sub, map_mul,
      hρ_lam1 lam2 ρ2 hρ2_comp, hrat2] at hmem2
    have hsub : (lam2 - lam1) * ct (ρ2 b_0) = 0 := by linear_combination hmem2
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hb2_ne)).symm
  -- Step 5.5: Cofinite membership q_lam ∈ Set.range iS₂.base
  obtain ⟨bad, hbad, heval_zero⟩ :=
    eval_strict_zero_for_cofinite_lambda u v k0 α hα0 hαk0 (hαI u huI) (hαI v hvI)
      Jinv hJinv_R hJinv_L
  have hq_in_S2 : ∀ lam : ℂ, lam ∉ bad → q_lam lam ∈ Set.range iS₂.base := by
    intro lam hlam
    by_contra hq_not_S2
    obtain ⟨W_0, hW0_aff, hqW, hW0_le, e_0, he0⟩ := hcartier_at_q (q_lam lam) (hπ_q lam)
    obtain ⟨ρ, d_u, hdu_u, hρ_e0, hρ_comp, hker_ρ⟩ :=
      hrho_prop lam W_0 hW0_aff hqW hW0_le e_0 he0
    let compS2 : X₂.Opens :=
      ⟨(Set.range iS₂.base)ᶜ, iS₂.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨g_0, hg0_le, hq_g0⟩ :=
      hW0_aff.exists_basicOpen_le (V := compS2) ⟨q_lam lam, hq_not_S2⟩ hqW
    have hct_g0_ne : ct (ρ g_0) ≠ 0 := by
      intro h0
      have hg0_mem : g_0 ∈ (hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩).asIdeal := by
        rw [← hker_ρ, RingHom.mem_ker, RingHom.comp_apply]
        exact h0
      have hpre := hW0_aff.fromSpec_preimage_basicOpen g_0
      have hmem : hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩ ∈
          hW0_aff.fromSpec ⁻¹ᵁ X₂.basicOpen g_0 := by
        change hW0_aff.fromSpec.base (hW0_aff.primeIdealOf ⟨q_lam lam, hqW⟩) ∈ X₂.basicOpen g_0
        rw [hW0_aff.fromSpec_primeIdealOf]
        exact hq_g0
      rw [hpre] at hmem
      exact hmem hg0_mem
    let f_0 : Γ(X₂, W_0) :=
      (π_step.appLE V_X1 W_0 hW0_le).hom (eB (algebraMap Poly3 B fPoly))
    -- Show e_0 * g_0 ∈ (Ideal.span {f_0}).radical
    have hrad_mem : e_0 * g_0 ∈ (Ideal.span {f_0}).radical := by
      have hzl_sub : PrimeSpectrum.zeroLocus ({f_0} : Set Γ(X₂, W_0)) ⊆
          PrimeSpectrum.zeroLocus ({e_0 * g_0} : Set Γ(X₂, W_0)) := by
        intro P hP
        have hf0_P : f_0 ∈ P.asIdeal := hP rfl
        change ∀ r ∈ ({e_0 * g_0} : Set Γ(X₂, W_0)), r ∈ P.asIdeal
        rintro _ rfl
        by_cases he0_P : e_0 ∈ P.asIdeal
        · exact P.asIdeal.mul_mem_right g_0 he0_P
        · apply P.asIdeal.mul_mem_left e_0
          let x : X₂ := hW0_aff.fromSpec.base P
          have hx_W0 : x ∈ W_0 := by
            show x ∈ (W_0 : Set X₂)
            rw [← hW0_aff.range_fromSpec]
            exact ⟨P, rfl⟩
          have hx_basic : ∀ r : Γ(X₂, W_0), x ∈ X₂.basicOpen r ↔ r ∉ P.asIdeal := fun r => by
            change P ∈ hW0_aff.fromSpec ⁻¹ᵁ X₂.basicOpen r ↔ _
            rw [hW0_aff.fromSpec_preimage_basicOpen r]
            rfl
          -- 1. π_step x ∈ Set.range iS₁.base
          have hx_not_f0 : x ∉ X₂.basicOpen f_0 := fun hmem => ((hx_basic f_0).mp hmem) hf0_P
          have hbasic_f0 :
              X₂.basicOpen f_0 = W_0 ⊓ (π_step ≫ π_prev) ⁻¹ᵁ PrimeSpectrum.basicOpen fPoly := by
            dsimp only [f_0]
            rw [heB_poly fPoly]
            have hcomp_app : (π_step ≫ π_prev).appLE ⊤ W_0 le_top =
                π_prev.appLE ⊤ V_X1 le_top ≫ π_step.appLE V_X1 W_0 hW0_le :=
              (scheme_appLE_comp π_step π_prev le_top hW0_le).symm
            have hfeq : (π_step.appLE V_X1 W_0 hW0_le).hom
                ((π_prev.appLE ⊤ V_X1 le_top).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom fPoly)) =
                ((π_step ≫ π_prev).appLE ⊤ W_0 le_top).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom fPoly) := by
              have := congr_arg (fun g : Γ(X0, ⊤) ⟶ Γ(X₂, W_0) =>
                g.hom ((Scheme.ΓSpecIso (CommRingCat.of Poly3)).inv.hom fPoly)) hcomp_app
              simpa using this.symm
            rw [hfeq]
            dsimp only [Scheme.Hom.appLE]
            rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
              ← Scheme.preimage_basicOpen,
              ← basicOpen_eq_of_affine (R := CommRingCat.of Poly3) fPoly]
          rw [hbasic_f0] at hx_not_f0
          have hfPoly_in : fPoly ∈ ((π_step ≫ π_prev).base x).asIdeal := by
            by_contra hnot
            exact hx_not_f0 ⟨hx_W0, hnot⟩
          have hx0_in_S0 : (π_step ≫ π_prev).base x ∈ Set.range iS0.base := by
            have hle_f : fIdeal ≤ ((π_step ≫ π_prev).base x).asIdeal := by
              rw [fIdeal, Ideal.span_singleton_le_iff_mem]; exact hfPoly_in
            have : ((π_step ≫ π_prev).base x).asIdeal.IsPrime := ((π_step ≫ π_prev).base x).isPrime
            let qS : PrimeSpectrum SurfRing :=
              ⟨Ideal.map (Ideal.Quotient.mk fIdeal) ((π_step ≫ π_prev).base x).asIdeal,
                Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
                  rw [Ideal.mk_ker]; exact hle_f)⟩
            refine ⟨qS, ?_⟩
            apply PrimeSpectrum.ext
            change Ideal.comap (Ideal.Quotient.mk fIdeal)
              (Ideal.map (Ideal.Quotient.mk fIdeal) ((π_step ≫ π_prev).base x).asIdeal) = _
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle_f]
          obtain ⟨s0, hs0⟩ := hx0_in_S0
          have hs0_U0 : s0 ∈ iS0 ⁻¹ᵁ U0 := by
            change iS0.base s0 ∈ U0
            rw [hs0]
            exact hUh_le_U0 (hW0_le hx_W0)
          have hsurj_f : Function.Surjective (f_prev ∣_ (iS0 ⁻¹ᵁ U0)).base :=
            (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
              (asIso (f_prev ∣_ (iS0 ⁻¹ᵁ U0))))).surjective
          obtain ⟨⟨s1, hs1⟩, hs1_eq⟩ := hsurj_f ⟨s0, hs0_U0⟩
          have hfs1 : f_prev.base s1 = s0 :=
            (morphismRestrict_base_coe f_prev (iS0 ⁻¹ᵁ U0) ⟨s1, hs1⟩).symm.trans
              (congr_arg Subtype.val hs1_eq)
          have hπ_s1 : π_prev.base (iS₁.base s1) = π_prev.base (π_step.base x) := by
            have hpt := congr_arg (fun g : S₁ ⟶ X0 => g.base s1) hcomm₁
            change iS0.base (f_prev.base s1) = π_prev.base (iS₁.base s1) at hpt
            rw [← hpt, hfs1, hs0]
            rfl
          have hπ_inj : Function.Injective (π_prev ∣_ U0).base :=
            (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π_prev ∣_ U0)))).injective
          have hx1_U0 : π_step.base x ∈ π_prev ⁻¹ᵁ U0 := hUh_le_U0 (hW0_le hx_W0)
          have hiS1_U0 : iS₁.base s1 ∈ π_prev ⁻¹ᵁ U0 := by
            change π_prev.base (iS₁.base s1) ∈ U0
            rw [hπ_s1]
            exact hx1_U0
          let pt_s1 : (π_prev ⁻¹ᵁ U0).toScheme := ⟨iS₁.base s1, hiS1_U0⟩
          let pt_x : (π_prev ⁻¹ᵁ U0).toScheme := ⟨π_step.base x, hx1_U0⟩
          have hx1_eq : iS₁.base s1 = π_step.base x := by
            have heq_sub : (π_prev ∣_ U0).base pt_s1 = (π_prev ∣_ U0).base pt_x := by
              apply Subtype.ext
              rw [morphismRestrict_base_coe π_prev U0 pt_s1,
                morphismRestrict_base_coe π_prev U0 pt_x]
              exact hπ_s1
            exact congr_arg Subtype.val (hπ_inj heq_sub)
          have hx1_in_S1 : π_step.base x ∈ Set.range iS₁.base := ⟨s1, hx1_eq⟩
          -- 2. π_step x ∉ iD.ker.support (since e_0 ∉ P.asIdeal)
          have hx1_not_D : π_step.base x ∉ (iD.ker.support : Set X₁) := by
            intro hx1D
            have hx1_zl :=
              (iD.ker.mem_support_iff_of_mem (U := ⟨V_X1, hVX1_aff⟩) (hW0_le hx_W0)).mp hx1D
            have hmap_le_P : Ideal.map (π_step.appLE V_X1 W_0 hW0_le).hom
                (iD.ker.ideal ⟨V_X1, hVX1_aff⟩) ≤ P.asIdeal := by
              rw [Ideal.map_le_iff_le_comap]
              intro r hr
              have hnot_r : π_step.base x ∉ X₁.basicOpen r :=
                ((Scheme.mem_zeroLocus_iff X₁ (iD.ker.ideal ⟨V_X1, hVX1_aff⟩ : Set Γ(X₁, V_X1))
                  (π_step.base x)).mp hx1_zl) r hr
              by_contra hnotP
              have hx_r : x ∈ X₂.basicOpen ((π_step.appLE V_X1 W_0 hW0_le).hom r) :=
                (hx_basic _).mpr hnotP
              dsimp only [Scheme.Hom.appLE] at hx_r
              rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res,
                ← Scheme.preimage_basicOpen] at hx_r
              exact hnot_r hx_r.2
            rw [he0, Ideal.span_singleton_le_iff_mem] at hmap_le_P
            exact he0_P hmap_le_P
          -- 3. Hence x ∈ Set.range iS₂.base, so x ∉ X₂.basicOpen g_0, i.e., g_0 ∈ P.asIdeal
          have hx_in_S2 : x ∈ Set.range iS₂.base := by
            rw [hst.range_eq]
            exact subset_closure ⟨hx1_in_S1, hx1_not_D⟩
          by_contra hg0_notP
          have hx_g0 : x ∈ X₂.basicOpen g_0 := (hx_basic g_0).mpr hg0_notP
          exact hg0_le hx_g0 hx_in_S2
      rw [← Ideal.span_singleton_le_iff_mem, ← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff,
        PrimeSpectrum.zeroLocus_span, PrimeSpectrum.zeroLocus_span]
      exact hzl_sub
    rw [Ideal.mem_radical_iff] at hrad_mem
    rcases hrad_mem with ⟨n, hn⟩
    have hn_succ : (e_0 * g_0) ^ (n + 1) ∈ Ideal.span {f_0} := by
      rw [pow_succ]
      exact Ideal.mul_mem_right _ _ hn
    obtain ⟨r_0, hr_0⟩ := Ideal.mem_span_singleton.mp hn_succ
    have hρ_eq := congr_arg ρ hr_0
    rw [map_mul, map_pow, map_mul, hρ_e0] at hρ_eq
    have hρ_f0 : ρ f_0 = MvPolynomial.aeval (Γ lam) fPoly := by
      dsimp only [f_0]
      rw [hρ_comp, hφ_poly]
    rw [hρ_f0] at hρ_eq
    have heq_eval : d_u ^ (n + 1) * PowerSeries.X ^ (n + 1) * ρ g_0 ^ (n + 1) =
        MvPolynomial.aeval (Γ lam) fPoly * ρ r_0 := by
      linear_combination hρ_eq
    have hct_zero := heval_zero lam hlam (n + 1) (n + 1) (d_u ^ (n + 1)) (ρ g_0) (ρ r_0)
      (Nat.succ_pos n) (hdu_u.pow (n + 1)) heq_eval
    exact hct_g0_ne hct_zero
  -- Conclude ((f_step ≫ f_prev).base ⁻¹' {p0S}).Infinite from Set.univ \ bad
  have hinf_C : (Set.univ : Set ℂ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective fun _ =>
      trivial
  have hinf_dom : (Set.univ \ bad : Set ℂ).Infinite :=
    hinf_C.sdiff hbad.finite
  have hchoose_s2 : ∀ lam : ℂ, lam ∉ bad →
      ∃ s2 : S₂, iS₂.base s2 = q_lam lam ∧ (f_step ≫ f_prev).base s2 = p0S := by
    intro lam hlam
    obtain ⟨s2, hs2⟩ := hq_in_S2 lam hlam
    refine ⟨s2, hs2, ?_⟩
    apply iS0.isClosedEmbedding.injective
    have hcomm₂ : (f_step ≫ f_prev) ≫ iS0 = iS₂ ≫ π_step ≫ π_prev := by
      rw [Category.assoc, hcomm₁, ← Category.assoc f_step, hst.comm, Category.assoc]
    have hpt := congr_arg (fun g : S₂ ⟶ X0 => g.base s2) hcomm₂
    change iS0.base ((f_step ≫ f_prev).base s2) = π_prev.base (π_step.base (iS₂.base s2)) at hpt
    rw [hpt, hs2, hπ_q lam, hπ_p1, iS0_p0S]
  let pickS2 : ↥(Set.univ \ bad : Set ℂ) → S₂ :=
    fun x => Classical.choose (hchoose_s2 x.1 x.2.2)
  have hpick_inj : Function.Injective pickS2 := by
    intro x y hxy
    apply Subtype.ext
    apply hq_inj
    have hx : iS₂.base (pickS2 x) = q_lam x.1 := (Classical.choose_spec (hchoose_s2 x.1 x.2.2)).1
    have hy : iS₂.base (pickS2 y) = q_lam y.1 := (Classical.choose_spec (hchoose_s2 y.1 y.2.2)).1
    rw [← hx, ← hy, hxy]
  have hpick_mem : Set.range pickS2 ⊆ (f_step ≫ f_prev).base ⁻¹' {p0S} := by
    rintro _ ⟨x, rfl⟩
    exact (Classical.choose_spec (hchoose_s2 x.1 x.2.2)).2
  have : Infinite ↥(Set.univ \ bad : Set ℂ) := hinf_dom.to_subtype
  exact (Set.infinite_range_of_injective hpick_inj).mono hpick_mem

/-! ### Module 7: Chain Dichotomy and Final Disproof `OMA.disproof` -/

private lemma isIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (e : R ≃+* S) (hS : IsIntegrallyClosed S) :
    IsIntegrallyClosed R := by
  have hM : Submonoid.map e.toMonoidHom (nonZeroDivisors R) = nonZeroDivisors S := by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (map_ne_zero_iff e e.injective).mpr hy,
      fun hx => ⟨e.symm x, (map_ne_zero_iff e.symm e.symm.injective).mpr hx,
        e.apply_symm_apply x⟩⟩
  let eF : FractionRing R ≃+* FractionRing S :=
    IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors R) (T := nonZeroDivisors S)
      (FractionRing R) (FractionRing S) e hM
  have heF_eq : ∀ r : R, eF (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (e r) := fun r =>
    IsLocalization.ringEquivOfRingEquiv_eq hM r
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  have hxS : IsIntegral S (eF x) := by
    rcases hx with ⟨p, hpm, hp0⟩
    refine ⟨p.map e.toRingHom, hpm.map e.toRingHom, ?_⟩
    have hcomm : (algebraMap S (FractionRing S)).comp e.toRingHom =
        eF.toRingHom.comp (algebraMap R (FractionRing R)) :=
      RingHom.ext fun r => (heF_eq r).symm
    rw [Polynomial.eval₂_map, hcomm]
    change Polynomial.eval₂ (eF.toRingHom.comp (algebraMap R (FractionRing R)))
      (eF.toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂, hp0, map_zero]
  obtain ⟨s, hs⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp hS hxS
  refine ⟨e.symm s, eF.injective ?_⟩
  rw [heF_eq, e.apply_symm_apply, hs]

private lemma chain_dichotomy {X' S' : Scheme.{0}} {π : X' ⟶ X0} {iS' : S' ⟶ X'} {f : S' ⟶ S0}
    (hchain : SmoothCurveBlowupChain sX0 iS0 π iS' f) :
    (∃ U : X0.Opens, p0X ∈ U ∧ IsIso (π ∣_ U) ∧ IsIso (f ∣_ (iS0 ⁻¹ᵁ U))) ∨
      (f.base ⁻¹' {p0S}).Infinite := by
  induction hchain with
  | refl =>
    left
    refine ⟨⊤, trivial, ?_, ?_⟩
    · rw [morphismRestrict_id]; exact CategoryTheory.IsIso.id _
    · rw [morphismRestrict_id]; exact CategoryTheory.IsIso.id _
  | @step X₁ X₂ S₁ S₂ D π_prev iS₁ f_prev hprev iD _ _ π_step hbl iS₂ f_step hst ih =>
    rcases ih with ⟨U0, hp0U, hiso_π, hiso_f⟩ | hinf
    · have hprops := chain_properties hprev
      have hcomm₁ : f_prev ≫ iS0 = iS₁ ≫ π_prev := hprops.2.2.2.2.1
      have : IsClosedImmersion iS₁ := hprops.1
      have : IsReduced S₁ := hprops.2.1
      let p1_sub : (π_prev ⁻¹ᵁ U0).toScheme := (asIso (π_prev ∣_ U0)).inv.base ⟨p0X, hp0U⟩
      let p1 : X₁ := p1_sub.1
      by_cases hp1D : p1 ∈ (iD.ker.support : Set X₁)
      · right
        exact infinite_fiber_of_first_touch hcomm₁ hp0U hiso_π hiso_f iD π_step hbl iS₂ f_step hst
          hp1D
      · left
        let U_D : X₁.Opens :=
          ⟨(iD.ker.support : Set X₁)ᶜ, iD.ker.support.isClosed.isOpen_compl⟩
        let hU0_homeo : (π_prev ⁻¹ᵁ U0).toScheme ≃ₜ U0.toScheme :=
          TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π_prev ∣_ U0)))
        let W_sub : (π_prev ⁻¹ᵁ U0).toScheme.Opens := (π_prev ⁻¹ᵁ U0).ι ⁻¹ᵁ U_D
        let U1 : X0.Opens :=
          ⟨U0.ι.base '' (hU0_homeo '' (W_sub : Set (π_prev ⁻¹ᵁ U0).toScheme)),
            U0.ι.isOpenEmbedding.isOpenMap _ (hU0_homeo.isOpenMap _ W_sub.isOpen)⟩
        have hπ_p1_sub : (π_prev ∣_ U0).base p1_sub = ⟨p0X, hp0U⟩ :=
          congr_arg (fun g : U0.toScheme ⟶ U0.toScheme => g.base ⟨p0X, hp0U⟩)
            (asIso (π_prev ∣_ U0)).inv_hom_id
        have hp0_U1 : p0X ∈ U1 := ⟨⟨p0X, hp0U⟩, ⟨p1_sub, hp1D, hπ_p1_sub⟩, rfl⟩
        have hU1_le_U0 : U1 ≤ U0 := by rintro _ ⟨y, _, rfl⟩; exact y.2
        have hpre_U1_disj : Disjoint (π_prev ⁻¹ᵁ U1 : Set X₁) (iD.ker.support : Set X₁) := by
          rw [Set.disjoint_left]
          rintro x1 ⟨w, ⟨z, hz, rfl⟩, hw⟩
          have hx1_U0 : x1 ∈ π_prev ⁻¹ᵁ U0 := by
            change π_prev.base x1 ∈ U0
            rw [← hw]; exact (hU0_homeo z).2
          let pt : (π_prev ⁻¹ᵁ U0).toScheme := ⟨x1, hx1_U0⟩
          have hEq : (π_prev ∣_ U0).base pt = hU0_homeo z := by
            apply Subtype.ext
            rw [morphismRestrict_base_coe π_prev U0 pt]
            exact hw.symm
          have hpt_in : pt ∈ W_sub := (hU0_homeo.injective hEq).symm ▸ hz
          exact hpt_in
        have hiso_π_prev1 : IsIso (π_prev ∣_ U1) :=
          @isIso_morphismRestrict_of_le _ _ π_prev U0 U1 hU1_le_U0 hiso_π
        have hiso_π_step1 : IsIso (π_step ∣_ (π_prev ⁻¹ᵁ U1)) :=
          blowup_isIso_restrict hbl hpre_U1_disj
        have hiso_π_comp : IsIso ((π_step ≫ π_prev) ∣_ U1) := by
          rw [morphismRestrict_comp]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_π_step1 hiso_π_prev1
        have hiso_f_prev1 : IsIso (f_prev ∣_ (iS0 ⁻¹ᵁ U1)) :=
          @isIso_morphismRestrict_of_le _ _ f_prev (iS0 ⁻¹ᵁ U0) (iS0 ⁻¹ᵁ U1)
            (fun s hs => hU1_le_U0 hs) hiso_f
        have hpre_eq : f_prev ⁻¹ᵁ (iS0 ⁻¹ᵁ U1) = iS₁ ⁻¹ᵁ (π_prev ⁻¹ᵁ U1) := by
          ext s1
          change iS0.base (f_prev.base s1) ∈ U1 ↔ π_prev.base (iS₁.base s1) ∈ U1
          have hpt := congr_arg (fun g : S₁ ⟶ X0 => g.base s1) hcomm₁
          exact hpt ▸ Iff.rfl
        have hiso_f_step1 : IsIso (f_step ∣_ (f_prev ⁻¹ᵁ (iS0 ⁻¹ᵁ U1))) := by
          rw [hpre_eq]
          exact strictTransform_isIso_restrict hbl hst hpre_U1_disj
        have hiso_f_comp : IsIso ((f_step ≫ f_prev) ∣_ (iS0 ⁻¹ᵁ U1)) := by
          rw [morphismRestrict_comp]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_f_step1 hiso_f_prev1
        exact ⟨U1, hp0_U1, hiso_π_comp, hiso_f_comp⟩
    · right
      have hsurj : Function.Surjective f_step.base :=
        surjective_step_of_chain hprev iD π_step hbl iS₂ f_step hst
      change (f_step.base ⁻¹' (f_prev.base ⁻¹' {p0S})).Infinite
      exact hinf.preimage fun y _ => hsurj y

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_355037.main) := by
  intro hmain
  have : SmoothOfRelativeDimension 3 sX0 := smooth3_sX0
  obtain ⟨X', S', π, iS', f, hchain, hInt, hNorm⟩ :=
    hmain X0 sX0 S0 iS0 exists_smooth2_open_S0
  have hprops := chain_properties hchain
  have : IsProper f := hprops.2.2.2.1
  have : LocallyOfFiniteType f := inferInstance
  have : IsFinite f :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mpr ⟨hInt, inferInstance⟩
  have hfin : (f.base ⁻¹' {p0S}).Finite := f.finite_preimage_singleton p0S
  rcases chain_dichotomy hchain with ⟨U, hp0U, _, hiso_f⟩ | hinf
  · have hp0S_in : p0S ∈ iS0 ⁻¹ᵁ U := by
      change iS0.base p0S ∈ U
      rwa [iS0_p0S]
    let W := iS0 ⁻¹ᵁ U
    let p'_sub : (f ⁻¹ᵁ W).toScheme := (asIso (f ∣_ W)).inv.base ⟨p0S, hp0S_in⟩
    let p' : S' := p'_sub.1
    have hf_p'_sub : (f ∣_ W).base p'_sub = ⟨p0S, hp0S_in⟩ :=
      congr_arg (fun g : W.toScheme ⟶ W.toScheme => g.base ⟨p0S, hp0S_in⟩)
        (asIso (f ∣_ W)).inv_hom_id
    have hf_p' : f.base p' = p0S := by
      have h1 := morphismRestrict_base_coe f W p'_sub
      rw [hf_p'_sub] at h1
      exact h1.symm
    have hiso_stalk_f : IsIso (f.stalkMap p') := by
      have hcomp_stalk :
          f.stalkMap ((f ⁻¹ᵁ W).ι.base p'_sub) ≫ (f ⁻¹ᵁ W).ι.stalkMap p'_sub =
          ((f ⁻¹ᵁ W).ι ≫ f).stalkMap p'_sub :=
        (Scheme.Hom.stalkMap_comp (f ⁻¹ᵁ W).ι f p'_sub).symm
      have hiso_W_stalk : IsIso (W.ι.stalkMap ((f ∣_ W).base p'_sub)) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      have hiso_res_stalk : IsIso ((f ∣_ W).stalkMap p'_sub) :=
        ((isIso_iff_isIso_stalkMap (f ∣_ W)).mp hiso_f).2 _
      have hiso_fW_stalk : IsIso ((f ⁻¹ᵁ W).ι.stalkMap p'_sub) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      have hrhs_iso : IsIso (((f ⁻¹ᵁ W).ι ≫ f).stalkMap p'_sub) := by
        rw [← morphismRestrict_ι f W, Scheme.Hom.stalkMap_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_W_stalk hiso_res_stalk
      have hlhs_iso : IsIso (f.stalkMap p' ≫ (f ⁻¹ᵁ W).ι.stalkMap p'_sub) := by
        change IsIso (f.stalkMap ((f ⁻¹ᵁ W).ι.base p'_sub) ≫ (f ⁻¹ᵁ W).ι.stalkMap p'_sub)
        rw [hcomp_stalk]
        exact hrhs_iso
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap p')
        ((f ⁻¹ᵁ W).ι.stalkMap p'_sub) hiso_fW_stalk hlhs_iso
    let iso_stalk : S0.presheaf.stalk p0S ≅ S'.presheaf.stalk p' :=
      eqToIso (congr_arg S0.presheaf.stalk hf_p'.symm) ≪≫ asIso (f.stalkMap p')
    obtain ⟨hDom', hIC'⟩ := hNorm p'
    have hIC0 : IsIntegrallyClosed (S0.presheaf.stalk p0S) :=
      @isIntegrallyClosed_of_ringEquiv _ _ _ _ inferInstance hDom'
        iso_stalk.commRingCatIsoToRingEquiv hIC'
    exact not_isIntegrallyClosed_stalk_p0S hIC0
  · exact hinf hfin

end MO355037Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355037.main) :=
  MO355037Proof.disproof_main
