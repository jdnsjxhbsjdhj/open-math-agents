import OMAStatements.S_mo_362905
import Mathlib

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace MO362905Proof

open OMA.S_mo_362905

noncomputable section

lemma infinite_of_isSepClosed (K : Type u) [Field K] [IsSepClosed K] : Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : Fintype K := Fintype.ofFinite K
  let q : ℕ := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let p : Polynomial K := Polynomial.X ^ q - Polynomial.X + 1
  have hp_der : p.derivative = -1 := by
    simp only [p, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
    have hq0 : (q : K) = 0 := Nat.cast_card_eq_zero K
    simp [hq0]
  have hp_sep : p.Separable := ⟨0, -1, by simp [hp_der]⟩
  have h0q : 0 < q := lt_trans zero_lt_one hq
  have hp_deg : p.degree = (q : WithBot ℕ) := by
    have h1 : (Polynomial.X ^ q - Polynomial.X : Polynomial K).degree = (q : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow q
      · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hq
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact h1
    · rw [h1, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr h0q
  have hp_ne : p.degree ≠ 0 := by
    rw [hp_deg]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr h0q)
  obtain ⟨a, ha⟩ := IsSepClosed.exists_aeval_eq_zero K p hp_ne hp_sep
  have ha' : a ^ q - a + 1 = 0 := by simpa [p] using ha
  rw [FiniteField.pow_card, sub_self, zero_add] at ha'
  exact one_ne_zero ha'

lemma exists_eval_ne_zero_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    {ι : Type*} {H : MvPolynomial ι K} (hH : H ≠ 0) :
    ∃ c : ι → K, MvPolynomial.eval c H ≠ 0 := by
  have : Infinite K := infinite_of_isSepClosed K
  by_contra hall
  push Not at hall
  exact hH (MvPolynomial.funext (fun c => by rw [hall c, map_zero]))

lemma submersive_etale_over_mvPolynomial {R : Type u} {B : Type u}
    [CommRing R] [CommRing B] [Algebra R B] {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : Algebra.SubmersivePresentation R B ι σ) :
    ∃ (k : ℕ) (b : Fin k → B),
      let _ : Algebra (MvPolynomial (Fin k) R) B := (MvPolynomial.aeval b).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin k) R) B := by
  classical
  let complSet : Finset ι := Finset.univ.filter (fun i => i ∉ Set.range P.map)
  let k : ℕ := complSet.card
  let eCompl : Fin k ≃ { i : ι // i ∈ complSet } :=
    (Finset.equivFin complSet).symm
  let m : ℕ := Fintype.card σ
  let eRel : Fin m ≃ σ := (Fintype.equivFin σ).symm
  let sumToVar : Fin m ⊕ Fin k → ι :=
    Sum.elim (fun j => P.map (eRel j)) (fun r => (eCompl r).1)
  have hbij : Function.Bijective sumToVar := by
    refine ⟨?_, ?_⟩
    · rintro (j₁ | r₁) (j₂ | r₂) h
      · exact congr_arg Sum.inl (eRel.injective (P.map_inj h))
      · exfalso
        have hm : (eCompl r₂).1 ∈ complSet := (eCompl r₂).2
        simp only [complSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm ⟨eRel j₁, h⟩
      · exfalso
        have hm : (eCompl r₁).1 ∈ complSet := (eCompl r₁).2
        simp only [complSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm ⟨eRel j₂, h.symm⟩
      · exact congr_arg Sum.inr (eCompl.injective (Subtype.ext h))
    · intro i
      by_cases hi : i ∈ Set.range P.map
      · obtain ⟨s, rfl⟩ := hi
        exact ⟨Sum.inl (eRel.symm s), by simp [sumToVar]⟩
      · have hmem : i ∈ complSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact ⟨Sum.inr (eCompl.symm ⟨i, hmem⟩), by simp [sumToVar]⟩
  let eVar : ι ≃ Fin m ⊕ Fin k := (Equiv.ofBijective sumToVar hbij).symm
  have heVar_map : ∀ j : Fin m, eVar (P.map (eRel j)) = Sum.inl j := fun j =>
    (Equiv.ofBijective sumToVar hbij).injective (by simp [eVar, sumToVar])
  let b : Fin k → B := fun r => P.val (eCompl r).1
  refine ⟨k, b, ?_⟩
  let A : Type u := MvPolynomial (Fin k) R
  let toB : A →ₐ[R] B := MvPolynomial.aeval b
  let _ : Algebra A B := toB.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' toB.comp_algebraMap.symm
  let splitVar : ι → MvPolynomial (Fin m) A := fun i =>
    Sum.elim (fun j : Fin m => MvPolynomial.X j)
      (fun r : Fin k => MvPolynomial.C (MvPolynomial.X r)) (eVar i)
  let splitHom : MvPolynomial ι R →+* MvPolynomial (Fin m) A :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) splitVar
  let invA : A →+* MvPolynomial ι R :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun r => MvPolynomial.X (eVar.symm (Sum.inr r)))
  let splitInv : MvPolynomial (Fin m) A →+* MvPolynomial ι R :=
    MvPolynomial.eval₂Hom invA (fun j => MvPolynomial.X (eVar.symm (Sum.inl j)))
  have hsplit_right : splitHom.comp splitInv = RingHom.id _ := by
    have hinvA_C : ∀ r : R, invA (MvPolynomial.C r) = MvPolynomial.C r :=
      fun r => MvPolynomial.eval₂Hom_C MvPolynomial.C
        (fun r => MvPolynomial.X (eVar.symm (Sum.inr r))) r
    have hinvA_X : ∀ r : Fin k,
        invA (MvPolynomial.X r) = MvPolynomial.X (eVar.symm (Sum.inr r)) :=
      fun r => MvPolynomial.eval₂Hom_X' MvPolynomial.C
        (fun r => MvPolynomial.X (eVar.symm (Sum.inr r))) r
    have hsplit_C : ∀ r : R, splitHom (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) :=
      fun r => MvPolynomial.eval₂Hom_C (MvPolynomial.C.comp MvPolynomial.C) splitVar r
    have hsplit_X : ∀ i : ι, splitHom (MvPolynomial.X i) = splitVar i :=
      fun i => MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp MvPolynomial.C) splitVar i
    have hinv_C : ∀ a : A, splitInv (MvPolynomial.C a) = invA a :=
      fun a => MvPolynomial.eval₂Hom_C invA
        (fun j => MvPolynomial.X (eVar.symm (Sum.inl j))) a
    have hinv_X : ∀ j : Fin m,
        splitInv (MvPolynomial.X j) = MvPolynomial.X (eVar.symm (Sum.inl j)) :=
      fun j => MvPolynomial.eval₂Hom_X' invA
        (fun j => MvPolynomial.X (eVar.symm (Sum.inl j))) j
    have hcomp_invA : ∀ a : A, splitHom (invA a) = MvPolynomial.C a := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r => rw [hinvA_C, hsplit_C]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p r hp =>
        rw [map_mul, map_mul, map_mul, hp, hinvA_X, hsplit_X]
        congr 1
        dsimp only [splitVar]
        rw [Equiv.apply_symm_apply]; rfl
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.id_apply, hinv_C, hcomp_invA]
    · intro j
      rw [RingHom.comp_apply, RingHom.id_apply, hinv_X, hsplit_X]
      dsimp only [splitVar]
      rw [Equiv.apply_symm_apply]; rfl
  let evalQ : MvPolynomial (Fin m) A →ₐ[A] B :=
    MvPolynomial.aeval (fun j => P.val (P.map (eRel j)))
  have heval_comp : evalQ.toRingHom.comp splitHom = (MvPolynomial.aeval P.val).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact ((congr_arg evalQ (MvPolynomial.eval₂Hom_C _ _ r)).trans
        (MvPolynomial.aeval_C _ (MvPolynomial.C r))).trans
        ((toB.commutes r).trans (MvPolynomial.aeval_C P.val r).symm)
    · intro i
      simp only [RingHom.comp_apply, splitHom, splitVar, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      have hi : i = eVar.symm (eVar i) := (eVar.symm_apply_apply i).symm
      rcases he : eVar i with j | r
      · have hij : i = P.map (eRel j) := by rw [hi, he]; rfl
        simp only [Sum.elim_inl, evalQ, MvPolynomial.aeval_X, hij]
      · have hir : i = (eCompl r).1 := by rw [hi, he]; rfl
        change evalQ (MvPolynomial.C (MvPolynomial.X r)) = P.val i
        rw [MvPolynomial.aeval_C, hir]
        exact MvPolynomial.aeval_X b r
  have heval_inv : (MvPolynomial.aeval P.val).toRingHom.comp splitInv = evalQ.toRingHom := by
    rw [← heval_comp, RingHom.comp_assoc, hsplit_right, RingHom.comp_id]
  have hpderiv_compat : ∀ (f : MvPolynomial ι R) (j : Fin m),
      MvPolynomial.pderiv j (splitHom f) =
        splitHom (MvPolynomial.pderiv (P.map (eRel j)) f) := by
    intro f j
    induction f using MvPolynomial.induction_on with
    | C r =>
      simp only [splitHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        MvPolynomial.pderiv_C, map_zero]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p i ih =>
      have hX : splitHom (MvPolynomial.X i) = splitVar i :=
        MvPolynomial.eval₂Hom_X' _ _ i
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih,
        MvPolynomial.pderiv_X, hX]
      rcases he : eVar i with j' | r'
      · have hsv : splitVar i = MvPolynomial.X j' := by dsimp [splitVar]; rw [he]; rfl
        have hiff : i = P.map (eRel j) ↔ j' = j :=
          ⟨fun h => Sum.inl.inj (he.symm.trans (h ▸ heVar_map j)),
            fun h => eVar.injective (he.trans (h ▸ (heVar_map j).symm))⟩
        rw [hsv, MvPolynomial.pderiv_X]
        simp only [Pi.single_apply, hiff]
        by_cases hjj : j' = j <;> simp [hjj]
      · have hsv : splitVar i = MvPolynomial.C (MvPolynomial.X r') := by
          dsimp [splitVar]; rw [he]; rfl
        have hne : i ≠ P.map (eRel j) := fun h => by rw [h, heVar_map] at he; cases he
        rw [hsv, MvPolynomial.pderiv_C]
        simp only [Pi.single_apply, hne, ↓reduceIte, map_zero, mul_zero, zero_add]
  have hQ_ker : RingHom.ker evalQ.toRingHom =
      Ideal.span (Set.range (fun i : Fin m => splitHom (P.relation (eRel i)))) := by
    ext q
    have hq_eq : splitHom (splitInv q) = q := RingHom.congr_fun hsplit_right q
    constructor
    · intro hq
      have hkerP : splitInv q ∈ P.ker :=
        (P.algebraMap_apply (splitInv q)).trans ((RingHom.congr_fun heval_inv q).trans hq)
      rw [← P.span_range_relation_eq_ker] at hkerP
      rw [← hq_eq]
      refine Submodule.span_induction
        (fun _ ⟨s, hs⟩ => hs ▸ Ideal.subset_span ⟨eRel.symm s, by simp⟩)
        (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun x y _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
        (fun c x _ hx => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) hkerP
    · intro hq
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ hx hy => by rw [RingHom.mem_ker] at hx hy ⊢; rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by
          rw [RingHom.mem_ker] at hx ⊢; rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
      rintro _ ⟨i, rfl⟩
      change (evalQ.toRingHom.comp splitHom) (P.relation (eRel i)) = 0
      rw [heval_comp]
      have hmem : P.relation (eRel i) ∈ P.ker := by
        rw [← P.span_range_relation_eq_ker]; exact Ideal.subset_span ⟨eRel i, rfl⟩
      exact (P.algebraMap_apply (P.relation (eRel i))).symm.trans hmem
  let qGen : Algebra.Generators A B (Fin m) :=
    Algebra.Generators.ofSurjective (fun j => P.val (P.map (eRel j))) (fun s =>
      ⟨splitHom (P.σ s), by
        change (evalQ.toRingHom.comp splitHom) (P.σ s) = s
        rw [heval_comp]; exact P.aeval_val_σ s⟩)
  let qPre : Algebra.PreSubmersivePresentation A B (Fin m) (Fin m) :=
    { toGenerators := qGen
      relation := fun i => splitHom (P.relation (eRel i))
      span_range_relation_eq_ker := hQ_ker.symm
      map := id
      map_inj := Function.injective_id }
  have hjac_unit : IsUnit qPre.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hPjac : P.jacobian =
        (MvPolynomial.aeval P.val) (Matrix.det (P.jacobiMatrix.submatrix eRel eRel)) := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      have hdet : P.jacobiMatrix.det = (P.jacobiMatrix.submatrix eRel eRel).det :=
        (Matrix.det_reindex_self eRel.symm P.jacobiMatrix).symm
      rw [hdet]; exact P.algebraMap_apply _
    have hmat : evalQ.toRingHom (Matrix.det qPre.jacobiMatrix) = P.jacobian := by
      let pHom : MvPolynomial ι R →+* B := (MvPolynomial.aeval P.val).toRingHom
      refine (RingHom.map_det evalQ.toRingHom qPre.jacobiMatrix).trans ?_
      rw [hPjac]
      refine Eq.trans ?_ (RingHom.map_det pHom (P.jacobiMatrix.submatrix eRel eRel)).symm
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
      dsimp only [qPre, id]
      rw [hpderiv_compat]
      exact RingHom.congr_fun heval_comp _
    change IsUnit (evalQ.toRingHom (Matrix.det qPre.jacobiMatrix))
    rw [hmat]; exact P.jacobian_isUnit
  let Q : Algebra.SubmersivePresentation A B (Fin m) (Fin m) :=
    { toPreSubmersivePresentation := qPre
      jacobian_isUnit := hjac_unit }
  have hdim0 : Algebra.IsStandardSmoothOfRelativeDimension 0 A B :=
    ⟨Fin m, Fin m, inferInstance, inferInstance, Q, by
      simp [Algebra.Presentation.dimension]⟩
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr hdim0

lemma isSepClosed_separableClosure (F E : Type u) [Field F] [Field E] [Algebra F E]
    [IsSepClosed E] : IsSepClosed (separableClosure F E) := by
  refine IsSepClosed.of_exists_root _ (fun p _ hpirr hpsep => ?_)
  obtain ⟨r, hr⟩ := IsSepClosed.exists_aeval_eq_zero E p
    (Polynomial.degree_pos_of_irreducible hpirr).ne' hpsep
  have hr_sep : IsSeparable (separableClosure F E) r :=
    hpsep.of_dvd (minpoly.dvd (separableClosure F E) r hr)
  let E' := IntermediateField.adjoin (separableClosure F E) ({r} : Set E)
  let r' : E' := ⟨r, IntermediateField.subset_adjoin (separableClosure F E) ({r} : Set E) rfl⟩
  have : Algebra.IsSeparable (separableClosure F E) E' := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro x rfl
    exact hr_sep
  have : Algebra.IsSeparable F E' :=
    Algebra.IsSeparable.trans F (separableClosure F E) E'
  have hr_sub : IsSeparable F r' := Algebra.IsSeparable.isSeparable F r'
  have hr_F : IsSeparable F r := by
    let valAlg : E' →ₐ[F] E :=
      { toRingHom := E'.val.toRingHom
        commutes' := fun x => rfl }
    have hval_inj : Function.Injective valAlg := E'.val.injective
    have hmin : minpoly F (valAlg r') = minpoly F r' :=
      minpoly.algHom_eq valAlg hval_inj r'
    have hmin' : minpoly F r = minpoly F r' := hmin
    unfold IsSeparable at hr_sub ⊢
    rw [hmin']; exact hr_sub
  have hmem : r ∈ separableClosure F E := (mem_separableClosure_iff).mpr hr_F
  refine ⟨⟨r, hmem⟩, ?_⟩
  apply (separableClosure F E).val.injective
  rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  exact hr

lemma etale_lift_single_sep {R L : Type u} [CommRing R] [Field L]
    (ρ : R →+* L) (c : L)
    (hc : ∀ (K : Type u) [Field K] [Algebra R K] (j : K →+* L),
      j.comp (algebraMap R K) = ρ →
      let _ : Algebra K L := j.toAlgebra
      IsSeparable K c) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R')
      (ρ' : R' →+* L) (c' : R'),
      ρ'.comp (algebraMap R R') = ρ ∧ ρ' c' = c := by
  let p : Ideal R := RingHom.ker ρ
  have hp : p.IsPrime := RingHom.ker_isPrime ρ
  let Q : Type u := R ⧸ p
  let barρ : Q →+* L := RingHom.kerLift ρ
  have hbar_inj : Function.Injective barρ := RingHom.kerLift_injective ρ
  let K : Type u := FractionRing Q
  let _ : Algebra R K := ((algebraMap Q K).comp (Ideal.Quotient.mk p)).toAlgebra
  let jK : K →+* L := IsFractionRing.lift hbar_inj
  have hjK_comp : jK.comp (algebraMap R K) = ρ := by
    ext r
    change jK (algebraMap Q K (Ideal.Quotient.mk p r)) = ρ r
    rw [IsFractionRing.lift_algebraMap]; rfl
  let _ : Algebra K L := jK.toAlgebra
  have hc_sep : IsSeparable K c := hc K jK hjK_comp
  let q : Polynomial K := minpoly K c
  have hq_mon : q.Monic := minpoly.monic hc_sep.isIntegral
  have hq_irr : Irreducible q := minpoly.irreducible hc_sep.isIntegral
  have hq_eval : Polynomial.aeval c q = 0 := minpoly.aeval K c
  have hq_der : Polynomial.aeval c q.derivative ≠ 0 := by
    intro h0
    have hdvd : q ∣ q.derivative := minpoly.dvd K c h0
    have hdeg_lt : q.derivative.natDegree < q.natDegree :=
      Polynomial.natDegree_derivative_lt hq_irr.natDegree_pos.ne'
    have hder0 : q.derivative = 0 := by
      by_contra hne
      exact absurd (Polynomial.natDegree_le_of_dvd hdvd hne) (not_le.mpr hdeg_lt)
    obtain ⟨u, v, huv⟩ := hc_sep
    rw [hder0, mul_zero, add_zero] at huv
    exact hq_irr.not_isUnit (isUnit_iff_exists_inv'.mpr ⟨u, huv⟩)
  let m : ℕ := q.natDegree
  have hsurj : ∀ i : Fin m, ∃ (a b : R), ρ b ≠ 0 ∧
      jK (algebraMap R K b) * jK (q.coeff i.1) = ρ a := by
    intro i
    obtain ⟨⟨qa, qb⟩, hqab⟩ := IsLocalization.surj (nonZeroDivisors Q) (q.coeff i.1)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective qb.1
    have hb0 : ρ b ≠ 0 := fun h => by
      have hqb0 : (qb.1 : Q) = 0 := hb ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr h
      exact mem_nonZeroDivisors_iff_ne_zero.mp qb.2 hqb0
    refine ⟨a, b, hb0, ?_⟩
    dsimp only at hqab
    rw [← hb] at hqab
    have := congr_arg jK hqab
    rw [map_mul, mul_comm] at this
    exact this.trans (by change jK (algebraMap R K a) = ρ a; rw [← RingHom.comp_apply, hjK_comp])
  choose aFn bFn hbFn hcoeffFn using hsurj
  let d : R := ∏ i : Fin m, bFn i
  have hd0 : ρ d ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hbFn i)
  let Rd : Type u := Localization.Away d
  have : Algebra.Etale R Rd := inferInstance
  let ρd : Rd →+* L := IsLocalization.Away.lift d (IsUnit.mk0 (ρ d) hd0)
  have : Nontrivial Rd := ρd.domain_nontrivial
  have hρd_comp : ρd.comp (algebraMap R Rd) = ρ := by
    ext r; exact IsLocalization.Away.lift_eq d (IsUnit.mk0 (ρ d) hd0) r
  have hb_unit : ∀ i : Fin m, IsUnit (algebraMap R Rd (bFn i)) := by
    intro i
    have hdvd : bFn i ∣ d := Finset.dvd_prod_of_mem bFn (Finset.mem_univ i)
    obtain ⟨e, he⟩ := hdvd
    have hdu : IsUnit (algebraMap R Rd d) := IsLocalization.Away.algebraMap_isUnit d
    have hmul : algebraMap R Rd d = algebraMap R Rd (bFn i) * algebraMap R Rd e :=
      (congr_arg (algebraMap R Rd) he).trans (map_mul (algebraMap R Rd) (bFn i) e)
    rw [hmul] at hdu
    exact isUnit_of_mul_isUnit_left hdu
  let cRd : Fin m → Rd := fun i =>
    algebraMap R Rd (aFn i) * ↑((hb_unit i).unit⁻¹)
  have hcRd : ∀ i : Fin m, ρd (cRd i) = jK (q.coeff i.1) := by
    intro i
    have hbi : ρd (↑((hb_unit i).unit⁻¹) : Rd) = (ρ (bFn i))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have : ρ (bFn i) = ρd (algebraMap R Rd (bFn i)) :=
        (RingHom.congr_fun hρd_comp (bFn i)).symm
      rw [this, ← map_mul, IsUnit.mul_val_inv, map_one]
    dsimp [cRd]
    rw [map_mul, show ρd (algebraMap R Rd (aFn i)) = ρ (aFn i) from
      RingHom.congr_fun hρd_comp (aFn i), hbi]
    have h1 := hcoeffFn i
    have h2 : jK (algebraMap R K (bFn i)) = ρ (bFn i) := RingHom.congr_fun hjK_comp (bFn i)
    rw [h2] at h1
    apply mul_left_cancel₀ (hbFn i)
    rw [h1, ← mul_assoc, mul_comm (ρ (bFn i)) (ρ (aFn i)), mul_assoc,
      mul_inv_cancel₀ (hbFn i), mul_one]
  let qRd : Polynomial Rd := Polynomial.X ^ m +
    ∑ i : Fin m, Polynomial.C (cRd i) * Polynomial.X ^ i.1
  have hqRd_mon : qRd.Monic := by
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow m)
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (by rw [Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe m)]
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (cRd i)) ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.2
  have hqRd_map : qRd.map ρd = q.map jK := by
    ext k
    simp only [qRd, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hcRd,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hkm : k < m
    · have hne : ¬ (k = m) := by omega
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨k, hkm⟩]
      · simp
      · intro b _ hb
        have : ¬ (k = b.1) := fun h => hb (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases heq : k = m
      · subst heq
        rw [if_pos rfl, Finset.sum_eq_zero (fun i _ => by
          have : ¬ (m = i.1) := by omega
          simp [this]), add_zero, show q.coeff m = 1 from hq_mon.coeff_natDegree, map_one]
      · have hgt : m < k := by omega
        rw [if_neg heq, Finset.sum_eq_zero (fun i _ => by
          have : ¬ (k = i.1) := by omega
          simp [this]), add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  let pair : StandardEtalePair Rd :=
    { f := qRd
      monic_f := hqRd_mon
      g := qRd.derivative
      cond := ⟨1, 0, 1, by simp⟩ }
  let R' : Type u := pair.Ring
  have : Algebra.Etale Rd R' := inferInstance
  let _ : Algebra R R' := RingHom.toAlgebra ((algebraMap Rd R').comp (algebraMap R Rd))
  have : IsScalarTower R Rd R' := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale R R' := Algebra.Etale.comp R Rd R'
  let _ : Algebra Rd L := ρd.toAlgebra
  have hmap : pair.HasMap c := by
    refine ⟨?_, ?_⟩
    · change Polynomial.eval₂ ρd c qRd = 0
      rw [← Polynomial.eval_map, hqRd_map, Polynomial.eval_map]; exact hq_eval
    · change IsUnit (Polynomial.eval₂ ρd c qRd.derivative)
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hqRd_map,
        Polynomial.derivative_map, Polynomial.eval_map]
      exact IsUnit.mk0 _ hq_der
  let ρ' : R' →+* L := (pair.lift c hmap).toRingHom
  refine ⟨R', inferInstance, inferInstance, inferInstance, ρ', pair.X, ?_, pair.lift_X c hmap⟩
  ext r
  change (pair.lift c hmap) (algebraMap Rd R' (algebraMap R Rd r)) = ρ r
  rw [(pair.lift c hmap).commutes]
  exact RingHom.congr_fun hρd_comp r

lemma etale_lift_fin_sep {R K₀ L : Type u} [CommRing R] [Field K₀] [Field L]
    [Algebra K₀ L] [Algebra.IsSeparable K₀ L]
    (ρ₀ : R →+* L)
    (hK₀ : ∀ (K : Type u) [Field K] (toK : R →+* K) (j : K →+* L),
      j.comp toK = ρ₀ → ∃ i₀ : K₀ →+* K, j.comp i₀ = algebraMap K₀ L)
    (k : ℕ) (c : Fin k → L) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R')
      (ρ' : R' →+* L) (c' : Fin k → R'),
      ρ'.comp (algebraMap R R') = ρ₀ ∧
      ∀ r : Fin k, ρ' (c' r) = c r := by
  induction k with
  | zero =>
    exact ⟨R, inferInstance, inferInstance, inferInstance,
      ρ₀, Fin.elim0, by ext r; simp, fun r => Fin.elim0 r⟩
  | succ k ih =>
    obtain ⟨R₁, _, _, _, ρ₁, c₁, hρ₁, hc₁⟩ := ih (fun r => c r.castSucc)
    have hsep_last : ∀ (K : Type u) [Field K] [Algebra R₁ K] (j : K →+* L),
        j.comp (algebraMap R₁ K) = ρ₁ →
        let _ : Algebra K L := j.toAlgebra
        IsSeparable K (c (Fin.last k)) := by
      intro K _ _ j hj
      let _ : Algebra K L := j.toAlgebra
      let toK : R →+* K := (algebraMap R₁ K).comp (algebraMap R R₁)
      have hj_toK : j.comp toK = ρ₀ := by rw [← RingHom.comp_assoc, hj, hρ₁]
      obtain ⟨i₀, hi₀⟩ := hK₀ K toK j hj_toK
      let _ : Algebra K₀ K := i₀.toAlgebra
      have : IsScalarTower K₀ K L := IsScalarTower.of_algebraMap_eq' hi₀.symm
      have hc₀ : (minpoly K₀ (c (Fin.last k))).Separable :=
        Algebra.IsSeparable.isSeparable K₀ (c (Fin.last k))
      have hdvd : minpoly K (c (Fin.last k)) ∣
          (minpoly K₀ (c (Fin.last k))).map (algebraMap K₀ K) :=
        minpoly.dvd K (c (Fin.last k)) (by
          rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval K₀ (c (Fin.last k)))
      exact hc₀.map.of_dvd hdvd
    obtain ⟨R₂, _, _, _, ρ₂, c₂, hρ₂, hc₂⟩ := etale_lift_single_sep ρ₁ (c (Fin.last k)) hsep_last
    let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
    have : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.Etale R R₂ := Algebra.Etale.comp R R₁ R₂
    refine ⟨R₂, inferInstance, inferInstance, inferInstance, ρ₂,
      Fin.snoc (fun r => algebraMap R₁ R₂ (c₁ r)) c₂, ?_, ?_⟩
    · ext r
      change (ρ₂.comp (algebraMap R₁ R₂)) (algebraMap R R₁ r) = _
      rw [hρ₂]; exact RingHom.congr_fun hρ₁ r
    · intro r
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simpa [Fin.snoc_last] using hc₂
      · simp only [Fin.snoc_castSucc]
        change (ρ₂.comp (algebraMap R₁ R₂)) (c₁ i) = _
        rw [hρ₂, hc₁]

def tensorLiftRingHom {A S B L : Type u}
    [CommRing A] [CommRing S] [CommRing B] [CommRing L] [Algebra A S] [Algebra A B]
    (ρ : S →+* L) (χ : B →+* L)
    (h : χ.comp (algebraMap A B) = ρ.comp (algebraMap A S)) :
    TensorProduct A S B →+* L :=
  let _ : Algebra A L := (ρ.comp (algebraMap A S)).toAlgebra
  let ρAlg : S →ₐ[A] L := { toRingHom := ρ, commutes' := fun _ => rfl }
  let χAlg : B →ₐ[A] L := { toRingHom := χ, commutes' := fun a => RingHom.congr_fun h a }
  (Algebra.TensorProduct.lift ρAlg χAlg (fun _ _ => Commute.all _ _)).toRingHom

lemma tensorLiftRingHom_includeLeft {A S B L : Type u}
    [CommRing A] [CommRing S] [CommRing B] [CommRing L] [Algebra A S] [Algebra A B]
    (ρ : S →+* L) (χ : B →+* L)
    (h : χ.comp (algebraMap A B) = ρ.comp (algebraMap A S)) (s : S) :
    tensorLiftRingHom ρ χ h (TensorProduct.tmul A s (1 : B)) = ρ s := by
  let _ : Algebra A L := (ρ.comp (algebraMap A S)).toAlgebra
  let ρAlg : S →ₐ[A] L := { toRingHom := ρ, commutes' := fun _ => rfl }
  let χAlg : B →ₐ[A] L := { toRingHom := χ, commutes' := fun a => RingHom.congr_fun h a }
  exact (Algebra.TensorProduct.lift_tmul ρAlg χAlg (fun _ _ => Commute.all _ _) s (1 : B)).trans
    (by change ρ s * χ 1 = ρ s; rw [map_one, mul_one])

lemma exists_hom_of_etale_baseChange {A AL B L Ω : Type u}
    [CommRing A] [CommRing AL] [CommRing B] [Field L] [IsSepClosed L] [Field Ω]
    [Algebra A AL] [Algebra A B] [Algebra.Etale A B]
    (alToΩ : AL →+* Ω) (ψ : B →+* Ω)
    (hcomm : alToΩ.comp (algebraMap A AL) = ψ.comp (algebraMap A B))
    {P : (AL →+* L) → Prop}
    (exists_pt : ∀ H : AL, H ≠ 0 → ∃ evc : AL →+* L, P evc ∧ evc H ≠ 0) :
    ∃ (evc : AL →+* L) (χ : B →+* L),
      P evc ∧ χ.comp (algebraMap A B) = evc.comp (algebraMap A AL) := by
  let BL : Type u := TensorProduct A AL B
  have hEtALBL : Algebra.Etale AL BL := inferInstance
  let _ : Algebra A Ω := (ψ.comp (algebraMap A B)).toAlgebra
  let blToΩ : BL →+* Ω :=
    (Algebra.TensorProduct.lift
      { toRingHom := alToΩ, commutes' := fun a => RingHom.congr_fun hcomm a }
      { toRingHom := ψ, commutes' := fun _ => rfl }
      (fun _ _ => mul_comm _ _)).toRingHom
  have hBL_nontriv : Nontrivial BL := blToΩ.domain_nontrivial
  obtain ⟨pt₀⟩ : Nonempty (PrimeSpectrum BL) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr hBL_nontriv
  let fSpec : Spec (CommRingCat.of BL) ⟶ Spec (CommRingCat.of AL) :=
    Spec.map (CommRingCat.ofHom (algebraMap AL BL))
  have hfEt : Etale fSpec := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr hEtALBL
  have hfOpen : IsOpen (Set.range fSpec.base) := fSpec.isOpenMap.isOpen_range
  obtain ⟨Ubas, ⟨_, ⟨H, rfl⟩, hHU⟩, hH_mem, hH_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self (pt₀ : Spec (CommRingCat.of BL))) hfOpen
  rw [← hHU] at hH_mem hH_sub
  have hH_ne : H ≠ 0 := fun h0 => by
    rw [h0, PrimeSpectrum.basicOpen_zero] at hH_mem
    exact hH_mem
  obtain ⟨evc, hPevc, hevcH⟩ := exists_pt H hH_ne
  let sc : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of AL) :=
    Spec.map (CommRingCat.ofHom evc)
  have hsc_mem : sc.base default ∈ (PrimeSpectrum.basicOpen H : Set (PrimeSpectrum AL)) := by
    let pt0 : Spec (CommRingCat.of L) := default
    let ptL : PrimeSpectrum L := pt0
    have hsc_pt : sc.base pt0 = PrimeSpectrum.comap evc ptL := by
      have h1 := ConcreteCategory.congr_hom (Spec.map_base (CommRingCat.ofHom evc)) pt0
      have h2 := TopCat.ofHom_apply
        (X := PrimeSpectrum (CommRingCat.of L)) (Y := PrimeSpectrum (CommRingCat.of AL))
        ⟨PrimeSpectrum.comap (CommRingCat.ofHom evc).hom,
          PrimeSpectrum.continuous_comap (CommRingCat.ofHom evc).hom⟩ ptL
      exact h1.trans h2
    intro hmem
    have hmem' : H ∈ (sc.base pt0).asIdeal := hmem
    rw [hsc_pt, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hmem'
    exact ptL.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem' (IsUnit.mk0 (evc H) hevcH))
  obtain ⟨yBL, hyBL⟩ := hH_sub hsc_mem
  obtain ⟨lc, hlc, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed fSpec sc yBL hyBL
  let χBL : BL →+* L := (Spec.preimage lc).hom
  have hχ_comp : χBL.comp (algebraMap AL BL) = evc := by
    have := congr_arg (fun m => (Spec.preimage m).hom) hlc
    simpa [fSpec, sc, Spec.map_preimage] using this
  let χ : B →+* L := χBL.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨evc, χ, hPevc, ?_⟩
  refine RingHom.ext (fun a => ?_)
  change χBL (TensorProduct.tmul A (1 : AL) (algebraMap A B a)) = evc (algebraMap A AL a)
  have htm : (TensorProduct.tmul A (1 : AL) (algebraMap A B a) : BL) =
      algebraMap AL BL (algebraMap A AL a) := by
    rw [Algebra.algebraMap_eq_smul_one a, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one (A := AL) a]
    rfl
  rw [htm, ← hχ_comp]; rfl

lemma exists_etale_section_of_standardSmooth {R B Ω : Type u}
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.IsStandardSmooth R B]
    [Field Ω] [IsSepClosed Ω] (ψ : B →+* Ω) :
    ∃ (R'' : Type u) (_ : CommRing R'') (_ : Algebra R R'') (_ : Algebra.Etale R R'')
      (σ : B →+* R'') (ω : R'' →+* Ω),
      σ.comp (algebraMap R B) = algebraMap R R'' ∧
      ω.comp (algebraMap R R'') = ψ.comp (algebraMap R B) := by
  obtain ⟨ι, σt, hι, hσt, ⟨P₀⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype σt := Fintype.ofFinite σt
  obtain ⟨k, b, hEt⟩ := submersive_etale_over_mvPolynomial P₀
  let A : Type u := MvPolynomial (Fin k) R
  let _ : Algebra A B := (MvPolynomial.aeval b).toRingHom.toAlgebra
  have hEtAB : Algebra.Etale A B := hEt
  have : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval b).comp_algebraMap.symm
  let ρ₀ : R →+* Ω := ψ.comp (algebraMap R B)
  have hp₀ : (RingHom.ker ρ₀).IsPrime := RingHom.ker_isPrime ρ₀
  let Q₀ : Type u := R ⧸ RingHom.ker ρ₀
  let K₀ : Type u := FractionRing Q₀
  have hbar_inj : Function.Injective (RingHom.kerLift ρ₀) := RingHom.kerLift_injective ρ₀
  let jΩ : K₀ →+* Ω := IsFractionRing.lift hbar_inj
  let _ : Algebra K₀ Ω := jΩ.toAlgebra
  let L : Type u := separableClosure K₀ Ω
  have : IsSepClosed L := isSepClosed_separableClosure K₀ Ω
  have hsepKL : Algebra.IsSeparable K₀ L := inferInstance
  let iLΩ : L →+* Ω := (separableClosure K₀ Ω).val.toRingHom
  let jL : K₀ →+* L := algebraMap K₀ L
  have hiLΩ_jL : iLΩ.comp jL = jΩ := by ext x; rfl
  let ρL : R →+* L := jL.comp ((algebraMap Q₀ K₀).comp (Ideal.Quotient.mk (RingHom.ker ρ₀)))
  have hiLΩ_ρL : iLΩ.comp ρL = ρ₀ := by
    ext r
    change jΩ (algebraMap Q₀ K₀ (Ideal.Quotient.mk (RingHom.ker ρ₀) r)) = ρ₀ r
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hker_eq : RingHom.ker ρL = RingHom.ker ρ₀ := by
    ext r
    simp only [RingHom.mem_ker, ← hiLΩ_ρL, RingHom.comp_apply]
    exact ⟨fun h => by rw [h, map_zero], fun h => iLΩ.injective (h.trans (map_zero iLΩ).symm)⟩
  let _ : Algebra R L := ρL.toAlgebra
  let _ : Algebra R Ω := ρ₀.toAlgebra
  let _ : Algebra B Ω := ψ.toAlgebra
  have : IsScalarTower R B Ω := IsScalarTower.of_algebraMap_eq' rfl
  let AL : Type u := MvPolynomial (Fin k) L
  let aToAL : A →+* AL := MvPolynomial.map ρL
  let alToΩ : AL →+* Ω := MvPolynomial.eval₂Hom iLΩ (fun r => ψ (b r))
  have halToΩ_comm : alToΩ.comp aToAL = ψ.comp (algebraMap A B) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hl : (alToΩ.comp aToAL) (MvPolynomial.C r) = iLΩ (ρL r) :=
        (congr_arg alToΩ (MvPolynomial.map_C ρL r)).trans
          (MvPolynomial.eval₂Hom_C iLΩ (fun r => ψ (b r)) (ρL r))
      have hr : (ψ.comp (algebraMap A B)) (MvPolynomial.C r) = ρ₀ r :=
        congr_arg ψ ((MvPolynomial.aeval b).commutes r)
      exact hl.trans ((RingHom.congr_fun hiLΩ_ρL r).trans hr.symm)
    · intro r
      have hl : (alToΩ.comp aToAL) (MvPolynomial.X r) = ψ (b r) :=
        (congr_arg alToΩ (MvPolynomial.map_X ρL r)).trans
          (MvPolynomial.eval₂Hom_X' iLΩ (fun r => ψ (b r)) r)
      have hr : (ψ.comp (algebraMap A B)) (MvPolynomial.X r) = ψ (b r) :=
        congr_arg ψ (MvPolynomial.aeval_X b r)
      exact hl.trans hr.symm
  obtain ⟨evc, χ, hevc_C, hχ_eq⟩ :=
    @exists_hom_of_etale_baseChange A AL B L Ω _ _ _ _ _ _
      aToAL.toAlgebra ((MvPolynomial.aeval b).toRingHom.toAlgebra) hEtAB
      alToΩ ψ halToΩ_comm (fun ev => ∀ x : L, ev (MvPolynomial.C x) = x)
      (fun H hH => by
        obtain ⟨c₀, hc₀⟩ := exists_eval_ne_zero_of_isSepClosed hH
        exact ⟨MvPolynomial.eval₂Hom (RingHom.id L) c₀,
          fun x => MvPolynomial.eval₂Hom_C (RingHom.id L) c₀ x, hc₀⟩)
  let c : Fin k → L := fun r => evc (MvPolynomial.X r)
  have hχ_R : χ.comp (algebraMap R B) = ρL := by
    refine RingHom.ext (fun r => ?_)
    have h1 : algebraMap R B r = (MvPolynomial.aeval b).toRingHom (MvPolynomial.C r) :=
      ((MvPolynomial.aeval b).commutes r).symm
    have h2 : χ ((MvPolynomial.aeval b).toRingHom (MvPolynomial.C r)) =
        evc (aToAL (MvPolynomial.C r)) :=
      RingHom.congr_fun hχ_eq (MvPolynomial.C r)
    rw [RingHom.comp_apply, h1, h2]
    have hCmap : aToAL (MvPolynomial.C r) = (MvPolynomial.C (ρL r) : AL) :=
      MvPolynomial.map_C ρL r
    exact (congr_arg evc hCmap).trans (hevc_C (ρL r))
  have hχ_b : ∀ r : Fin k, χ (b r) = c r := by
    intro r
    have h1 : b r = (MvPolynomial.aeval b).toRingHom (MvPolynomial.X r : A) :=
      (MvPolynomial.aeval_X b r).symm
    have h2 : χ ((MvPolynomial.aeval b).toRingHom (MvPolynomial.X r : A)) =
        evc (aToAL (MvPolynomial.X r : A)) :=
      RingHom.congr_fun hχ_eq (MvPolynomial.X r : A)
    rw [h1, h2]
    have hXmap : aToAL (MvPolynomial.X r) = (MvPolynomial.X r : AL) :=
      MvPolynomial.map_X ρL r
    exact congr_arg evc hXmap
  have hK₀_lift : ∀ (K : Type u) [Field K] (toK : R →+* K) (j : K →+* L),
      j.comp toK = ρL → ∃ i₀ : K₀ →+* K, j.comp i₀ = algebraMap K₀ L := by
    intro K _ toK j hj
    let qToK : Q₀ →+* K := Ideal.Quotient.lift (RingHom.ker ρ₀) toK (fun r hr => by
      have hrL : ρL r = 0 := by rwa [← RingHom.mem_ker, hker_eq]
      exact j.injective (by
        change (j.comp toK) r = j 0
        rw [hj, hrL, map_zero]))
    have hq_inj : Function.Injective qToK := by
      refine (injective_iff_map_eq_zero qToK).mpr (fun q hq => ?_)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      apply (Ideal.Quotient.eq_zero_iff_mem).mpr
      rw [← hker_eq, RingHom.mem_ker, ← hj]
      change j (qToK (Ideal.Quotient.mk (RingHom.ker ρ₀) r)) = 0
      rw [hq, map_zero]
    refine ⟨IsFractionRing.lift hq_inj, ?_⟩
    refine IsLocalization.ringHom_ext (nonZeroDivisors Q₀) ?_
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext (fun r => ?_)
    have hl : j (IsFractionRing.lift hq_inj
        (algebraMap Q₀ K₀ (Ideal.Quotient.mk (RingHom.ker ρ₀) r))) = j (toK r) :=
      congr_arg j (IsFractionRing.lift_algebraMap hq_inj (Ideal.Quotient.mk (RingHom.ker ρ₀) r))
    exact hl.trans (RingHom.congr_fun hj r)
  obtain ⟨Rk, _, _, hEtRk, ρk, c', hρk_comp, hc'⟩ :=
    etale_lift_fin_sep (K₀ := K₀) ρL hK₀_lift k c
  let aToRk : A →ₐ[R] Rk := MvPolynomial.aeval c'
  let _ : Algebra A Rk := aToRk.toRingHom.toAlgebra
  have : IsScalarTower R A Rk := IsScalarTower.of_algebraMap_eq' aToRk.comp_algebraMap.symm
  let R'' : Type u := TensorProduct A Rk B
  have hEtRkR'' : Algebra.Etale Rk R'' := inferInstance
  have hEtRR'' : Algebra.Etale R R'' := Algebra.Etale.comp R Rk R''
  let σ : B →+* R'' := Algebra.TensorProduct.includeRight.toRingHom
  have hσ_comp : σ.comp (algebraMap R B) = algebraMap R R'' := by
    ext r
    let a₀ : A := algebraMap R A r
    have hB : algebraMap R B r = a₀ • (1 : B) :=
      (IsScalarTower.algebraMap_apply R A B r).trans (Algebra.algebraMap_eq_smul_one a₀)
    have hRk : algebraMap R Rk r = a₀ • (1 : Rk) :=
      (IsScalarTower.algebraMap_apply R A Rk r).trans (Algebra.algebraMap_eq_smul_one a₀)
    change TensorProduct.tmul A (1 : Rk) (algebraMap R B r) =
      TensorProduct.tmul A (algebraMap R Rk r) (1 : B)
    rw [hB, hRk, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hχ_A : χ.comp (algebraMap A B) = ρk.comp (algebraMap A Rk) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hl : (χ.comp (algebraMap A B)) (MvPolynomial.C r) = χ (algebraMap R B r) :=
        congr_arg χ ((MvPolynomial.aeval b).commutes r)
      have hr : (ρk.comp (algebraMap A Rk)) (MvPolynomial.C r) = ρk (algebraMap R Rk r) :=
        congr_arg ρk (aToRk.commutes r)
      exact hl.trans ((RingHom.congr_fun hχ_R r).trans
        ((RingHom.congr_fun hρk_comp r).symm.trans hr.symm))
    · intro r
      have hl : (χ.comp (algebraMap A B)) (MvPolynomial.X r) = χ (b r) :=
        congr_arg χ (MvPolynomial.aeval_X b r)
      have hr : (ρk.comp (algebraMap A Rk)) (MvPolynomial.X r) = ρk (c' r) :=
        congr_arg ρk (MvPolynomial.aeval_X c' r)
      exact hl.trans ((hχ_b r).trans ((hc' r).symm.trans hr.symm))
  let r''ToL : R'' →+* L := tensorLiftRingHom (A := A) ρk χ hχ_A
  let ω : R'' →+* Ω := iLΩ.comp r''ToL
  refine ⟨R'', inferInstance, inferInstance, hEtRR'', σ, ω, hσ_comp, ?_⟩
  ext r
  have hr'' : r''ToL (algebraMap R R'' r) = ρk (algebraMap R Rk r) :=
    tensorLiftRingHom_includeLeft (A := A) ρk χ hχ_A (algebraMap R Rk r)
  exact (congr_arg iLΩ hr'').trans
    ((congr_arg iLΩ (RingHom.congr_fun hρk_comp r)).trans (RingHom.congr_fun hiLΩ_ρL r))

lemma exists_etale_section_of_smooth {W V : Scheme.{u}}
    {K : Type u} [Field K] [IsSepClosed K]
    (g : W ⟶ V) [Smooth g] (w : Spec (CommRingCat.of K) ⟶ W) :
    ∃ (V'' : Scheme.{u}) (h : V'' ⟶ V) (_ : Etale h)
      (σ : V'' ⟶ W) (v'' : Spec (CommRingCat.of K) ⟶ V''),
      σ ≫ g = h ∧ v'' ≫ h = w ≫ g := by
  obtain ⟨U₀, hU₀, W₀, hW₀, hw₀, he, hstd⟩ :=
    Smooth.exists_isStandardSmooth g (w.base default)
  let R : CommRingCat.{u} := Γ(V, U₀)
  let B : CommRingCat.{u} := Γ(W, W₀)
  let φRB : R ⟶ B := g.appLE U₀ W₀ he
  let _ : Algebra R B := φRB.hom.toAlgebra
  have hStdRB : Algebra.IsStandardSmooth R B := RingHom.isStandardSmooth_algebraMap.mp hstd
  have hw_range : Set.range w.base ⊆ Set.range hW₀.fromSpec.base := by
    rintro _ ⟨pt, rfl⟩
    rw [Subsingleton.elim pt default, IsAffineOpen.range_fromSpec]
    exact hw₀
  let w₀ : Spec (CommRingCat.of K) ⟶ Spec B := IsOpenImmersion.lift hW₀.fromSpec w hw_range
  have hw₀_fac : w₀ ≫ hW₀.fromSpec = w := IsOpenImmersion.lift_fac hW₀.fromSpec w hw_range
  let ψ : B →+* K := (Spec.preimage w₀).hom
  obtain ⟨R'', _, _, hEtRR'', σR, ωR, hσ_comp, hω_comp⟩ :=
    exists_etale_section_of_standardSmooth (R := R) (B := B) ψ
  let h₀ : Spec (CommRingCat.of R'') ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R R''))
  have hh₀_et : Etale h₀ := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr hEtRR''
  let h : Spec (CommRingCat.of R'') ⟶ V := h₀ ≫ hU₀.fromSpec
  have hh_et : Etale h := inferInstance
  let σ : Spec (CommRingCat.of R'') ⟶ W := Spec.map (CommRingCat.ofHom σR) ≫ hW₀.fromSpec
  let v'' : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'') :=
    Spec.map (CommRingCat.ofHom ωR)
  refine ⟨Spec (CommRingCat.of R''), h, hh_et, σ, v'', ?_, ?_⟩
  · dsimp [σ, h, h₀]
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec g hU₀ hW₀ he,
      ← Category.assoc, ← Spec.map_comp]
    have hhom : φRB ≫ CommRingCat.ofHom σR = CommRingCat.ofHom (algebraMap R R'') :=
      CommRingCat.hom_ext hσ_comp
    rw [hhom]
  · dsimp [v'', h, h₀]
    rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (algebraMap R R'') ≫ CommRingCat.ofHom ωR =
        φRB ≫ CommRingCat.ofHom ψ from
        CommRingCat.hom_ext (show ωR.comp (algebraMap R R'') = ψ.comp φRB.hom from hω_comp),
      Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec g hU₀ hW₀ he,
      ← Category.assoc]
    have hψ : Spec.map (CommRingCat.ofHom ψ) = w₀ := Spec.map_preimage w₀
    rw [hψ, hw₀_fac]

def etalePointBaseChangeEquiv {U V : Scheme.{u}} (f : U ⟶ V)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (W : V.Etale) :
    (Scheme.pointSmallEtale x).fiber.obj ((etaleBaseChange f).obj W) ≃
      (Scheme.pointSmallEtale (x ≫ f)).fiber.obj W where
  toFun t := Over.homMk (t.left ≫ pullback.fst W.hom f)
    ((Category.assoc t.left (pullback.fst W.hom f) W.hom).trans
      ((congr_arg (t.left ≫ ·) pullback.condition).trans
        ((Category.assoc t.left (pullback.snd W.hom f) f).symm.trans
          (congr_arg (· ≫ f) t.w))))
  invFun s := Over.homMk (pullback.lift s.left x s.w) (pullback.lift_snd s.left x s.w)
  left_inv t := Over.OverMorphism.ext (pullback.hom_ext
    (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans t.w.symm))
  right_inv s := Over.OverMorphism.ext (pullback.lift_fst s.left x s.w)

lemma etalePointBaseChangeEquiv_natural {U V : Scheme.{u}} (f : U ⟶ V)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    {W₁ W₂ : V.Etale} (g : W₁ ⟶ W₂)
    (t : (Scheme.pointSmallEtale x).fiber.obj ((etaleBaseChange f).obj W₁)) :
    etalePointBaseChangeEquiv f x W₂
        ((Scheme.pointSmallEtale x).fiber.map ((etaleBaseChange f).map g) t) =
      (Scheme.pointSmallEtale (x ≫ f)).fiber.map g (etalePointBaseChangeEquiv f x W₁ t) := by
  apply Over.OverMorphism.ext
  exact (Category.assoc t.left _ (pullback.fst W₂.hom f)).trans
    ((congr_arg (t.left ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc t.left (pullback.fst W₁.hom f) g.left).symm)

lemma stalk_of_etaleInverseImage {U V : Scheme.{u}} (f : U ⟶ V)
    (ℬ : Sheaf V.smallEtaleTopology CommRingCat.{u})
    (ℱ 𝒮 : Sheaf U.smallEtaleTopology CommRingCat.{u})
    (η : ℬ.obj ⟶ (etaleBaseChange f).op ⋙ ℱ.obj)
    (τ : ℬ.obj ⟶ (etaleBaseChange f).op ⋙ 𝒮.obj)
    (θ : ℱ ⟶ 𝒮)
    (hη : IsEtaleInverseImage f ℬ ℱ η)
    (hθ : η ≫ Functor.whiskerLeft (etaleBaseChange f).op θ.hom = τ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    ∃ e : (etaleStalk ℬ (x ≫ f) : Type u) ≃+* (etaleStalk ℱ x : Type u),
      ∀ (W : V.Etale) (s : (Scheme.pointSmallEtale (x ≫ f)).fiber.obj W)
        (a : ℬ.obj.obj (op W)),
        etaleStalkRingHom θ x
            (e (((Scheme.pointSmallEtale (x ≫ f)).toPresheafFiber W s ℬ.obj).hom a)) =
          ((Scheme.pointSmallEtale x).toPresheafFiber
            ((etaleBaseChange f).obj W) ((etalePointBaseChangeEquiv f x W).symm s) 𝒮.obj).hom
              ((τ.app (op W)).hom a) := by
  let ΦU := Scheme.pointSmallEtale x
  let ΦV := Scheme.pointSmallEtale (x ≫ f)
  let skyHom (M : CommRingCat.{u}) :
      ΦV.skyscraperPresheaf M ⟶ (etaleBaseChange f).op ⋙ ΦU.skyscraperPresheaf M :=
    { app := fun W => Pi.lift (fun t =>
        Pi.π (fun _ : ΦV.fiber.obj W.unop => M) (etalePointBaseChangeEquiv f x W.unop t))
      naturality := fun {W₁ W₂} g => by
        apply Limits.Pi.hom_ext
        intro t
        have hl : ((ΦV.skyscraperPresheaf M).map g ≫
            Pi.lift (fun t' =>
              Pi.π (fun _ : ΦV.fiber.obj W₂.unop => M)
                (etalePointBaseChangeEquiv f x W₂.unop t'))) ≫
            Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₂.unop) => M) t =
            Pi.π (fun _ : ΦV.fiber.obj W₁.unop => M)
              (ΦV.fiber.map g.unop (etalePointBaseChangeEquiv f x W₂.unop t)) :=
          (Category.assoc _ _ _).trans
            ((congr_arg _ (Limits.Pi.lift_π _ t)).trans
              ((Limits.Pi.lift_π _ _).trans (Category.comp_id _)))
        have hr : (Pi.lift (fun t' =>
              Pi.π (fun _ : ΦV.fiber.obj W₁.unop => M)
                (etalePointBaseChangeEquiv f x W₁.unop t')) ≫
            (ΦU.skyscraperPresheaf M).map ((etaleBaseChange f).map g.unop).op) ≫
            Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₂.unop) => M) t =
            Pi.π (fun _ : ΦV.fiber.obj W₁.unop => M)
              (etalePointBaseChangeEquiv f x W₁.unop
                (ΦU.fiber.map ((etaleBaseChange f).map g.unop) t)) :=
          (Category.assoc _ _ _).trans
            ((congr_arg _ ((Limits.Pi.lift_π _ t).trans (Category.comp_id _))).trans
              (Limits.Pi.lift_π _ _))
        exact hl.trans
          ((congr_arg (Pi.π (fun _ : ΦV.fiber.obj W₁.unop => M))
            (etalePointBaseChangeEquiv_natural f x g.unop t).symm).trans hr.symm) }
  let skyInv (M : CommRingCat.{u}) :
      (etaleBaseChange f).op ⋙ ΦU.skyscraperPresheaf M ⟶ ΦV.skyscraperPresheaf M :=
    { app := fun W => Pi.lift (fun s =>
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => M)
          ((etalePointBaseChangeEquiv f x W.unop).symm s))
      naturality := fun {W₁ W₂} g => by
        apply Limits.Pi.hom_ext
        intro s
        have hnat : ΦU.fiber.map ((etaleBaseChange f).map g.unop)
              ((etalePointBaseChangeEquiv f x W₂.unop).symm s) =
            (etalePointBaseChangeEquiv f x W₁.unop).symm (ΦV.fiber.map g.unop s) := by
          apply (etalePointBaseChangeEquiv f x W₁.unop).injective
          rw [Equiv.apply_symm_apply, etalePointBaseChangeEquiv_natural, Equiv.apply_symm_apply]
        have hl : ((ΦU.skyscraperPresheaf M).map ((etaleBaseChange f).map g.unop).op ≫
            Pi.lift (fun s' =>
              Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₂.unop) => M)
                ((etalePointBaseChangeEquiv f x W₂.unop).symm s'))) ≫
            Pi.π (fun _ : ΦV.fiber.obj W₂.unop => M) s =
            Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₁.unop) => M)
              (ΦU.fiber.map ((etaleBaseChange f).map g.unop)
                ((etalePointBaseChangeEquiv f x W₂.unop).symm s)) :=
          (Category.assoc _ _ _).trans
            ((congr_arg _ (Limits.Pi.lift_π _ s)).trans
              ((Limits.Pi.lift_π _ _).trans (Category.comp_id _)))
        have hr : (Pi.lift (fun s' =>
              Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₁.unop) => M)
                ((etalePointBaseChangeEquiv f x W₁.unop).symm s')) ≫
            (ΦV.skyscraperPresheaf M).map g) ≫
            Pi.π (fun _ : ΦV.fiber.obj W₂.unop => M) s =
            Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₁.unop) => M)
              ((etalePointBaseChangeEquiv f x W₁.unop).symm (ΦV.fiber.map g.unop s)) :=
          (Category.assoc _ _ _).trans
            ((congr_arg _ ((Limits.Pi.lift_π _ s).trans (Category.comp_id _))).trans
              (Limits.Pi.lift_π _ _))
        exact hl.trans
          ((congr_arg (Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W₁.unop) => M))
            hnat).trans hr.symm) }
  let RF : CommRingCat.{u} := (ΦU.presheafFiber (A := CommRingCat.{u})).obj ℱ.obj
  let RB : CommRingCat.{u} := (ΦV.presheafFiber (A := CommRingCat.{u})).obj ℬ.obj
  let fwd : RB ⟶ RF :=
    ΦV.skyscraperPresheafHomEquiv.symm
      ((η ≫ Functor.whiskerLeft (etaleBaseChange f).op
        (ΦU.skyscraperPresheafHomEquiv (𝟙 RF))) ≫ skyInv RF)
  have hfwd_germ : ∀ (W : V.Etale) (s : ΦV.fiber.obj W),
      ΦV.toPresheafFiber W s ℬ.obj ≫ fwd =
        η.app (op W) ≫
          ΦU.toPresheafFiber ((etaleBaseChange f).obj W)
            ((etalePointBaseChangeEquiv f x W).symm s) ℱ.obj := by
    intro W s
    dsimp only [fwd]
    rw [GrothendieckTopology.Point.toPresheafFiber_skyscraperPresheafHomEquiv_symm]
    have hπ : (skyInv RF).app (op W) ≫ Pi.π (fun _ : ΦV.fiber.obj W => RF) s =
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W) => RF)
          ((etalePointBaseChangeEquiv f x W).symm s) :=
      Limits.Pi.lift_π _ s
    have hπ2 : (ΦU.skyscraperPresheafHomEquiv (𝟙 RF)).app (op ((etaleBaseChange f).obj W)) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W) => RF)
          ((etalePointBaseChangeEquiv f x W).symm s) =
        ΦU.toPresheafFiber ((etaleBaseChange f).obj W)
          ((etalePointBaseChangeEquiv f x W).symm s) ℱ.obj :=
      (ΦU.skyscraperPresheafHomEquiv_app_π (𝟙 RF)
        ((etaleBaseChange f).obj W) ((etalePointBaseChangeEquiv f x W).symm s)).trans
        (Category.comp_id _)
    exact (Category.assoc _ ((skyInv RF).app (op W)) _).trans
      ((congr_arg _ hπ).trans ((Category.assoc (η.app (op W)) _ _).trans
        (congr_arg (η.app (op W) ≫ ·) hπ2)))
  let skyRB : Sheaf U.smallEtaleTopology CommRingCat.{u} :=
    ⟨ΦU.skyscraperPresheaf RB, ΦU.isSheaf_skyscraperPresheaf RB⟩
  let αRB : ℬ.obj ⟶ (etaleBaseChange f).op ⋙ skyRB.obj :=
    ΦV.skyscraperPresheafHomEquiv (𝟙 RB) ≫ skyHom RB
  obtain ⟨βRB, hβRB, _⟩ := hη skyRB αRB
  let bwd : RF ⟶ RB := ΦU.skyscraperPresheafHomEquiv.symm βRB.hom
  have hf_b : fwd ≫ bwd = 𝟙 RB := by
    apply ΦV.presheafFiber_hom_ext
    intro W s
    change (ΦV.toPresheafFiber W s ℬ.obj ≫ fwd) ≫ bwd =
      ΦV.toPresheafFiber W s ℬ.obj ≫ 𝟙 RB
    rw [hfwd_germ, Category.assoc,
      GrothendieckTopology.Point.toPresheafFiber_skyscraperPresheafHomEquiv_symm,
      Category.comp_id]
    have happ : (η.app (op W) ≫ βRB.hom.app (op ((etaleBaseChange f).obj W))) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W) => RB)
          ((etalePointBaseChangeEquiv f x W).symm s) =
        ((ΦV.skyscraperPresheafHomEquiv (𝟙 RB)).app (op W) ≫ (skyHom RB).app (op W)) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W) => RB)
          ((etalePointBaseChangeEquiv f x W).symm s) :=
      congr_arg (· ≫ _) (congr_app hβRB (op W))
    have hπ : (skyHom RB).app (op W) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W) => RB)
          ((etalePointBaseChangeEquiv f x W).symm s) =
        Pi.π (fun _ : ΦV.fiber.obj W => RB) s :=
      (Limits.Pi.lift_π _ ((etalePointBaseChangeEquiv f x W).symm s)).trans
        (congr_arg (Pi.π (fun _ : ΦV.fiber.obj W => RB))
          ((etalePointBaseChangeEquiv f x W).apply_symm_apply s))
    exact (Category.assoc (η.app (op W)) _ _).symm.trans
      (happ.trans ((Category.assoc _ ((skyHom RB).app (op W)) _).trans
        ((congr_arg _ hπ).trans
          ((ΦV.skyscraperPresheafHomEquiv_app_π (𝟙 RB) W s).trans
            (Category.comp_id _)))))
  have hb_f : bwd ≫ fwd = 𝟙 RF := by
    apply ΦU.skyscraperPresheafHomEquiv.injective
    let skyRF : Sheaf U.smallEtaleTopology CommRingCat.{u} :=
      ⟨ΦU.skyscraperPresheaf RF, ΦU.isSheaf_skyscraperPresheaf RF⟩
    let β₁ : ℱ ⟶ skyRF := ⟨ΦU.skyscraperPresheafHomEquiv (bwd ≫ fwd)⟩
    let β₂ : ℱ ⟶ skyRF := ⟨ΦU.skyscraperPresheafHomEquiv (𝟙 RF)⟩
    suffices h12 : β₁ = β₂ from show β₁.hom = β₂.hom by rw [h12]
    refine (hη skyRF (η ≫ Functor.whiskerLeft (etaleBaseChange f).op β₂.hom)).unique ?_ rfl
    ext W : 2
    dsimp [β₁, β₂, skyRF]
    rw [GrothendieckTopology.Point.skyscraperPresheafHomEquiv_naturality_right,
      Equiv.apply_symm_apply]
    apply Limits.Pi.hom_ext
    intro t
    have hmap_π : (ΦU.skyscraperPresheafFunctor.map fwd).app
          (op ((etaleBaseChange f).obj W.unop)) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => RF) t =
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => RB) t ≫ fwd :=
      Limits.Pi.map_π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => fwd) t
    have happ : (η.app W ≫ βRB.hom.app (op ((etaleBaseChange f).obj W.unop))) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => RB) t =
        ΦV.toPresheafFiber W.unop (etalePointBaseChangeEquiv f x W.unop t) ℬ.obj :=
      (congr_arg (· ≫ _) (congr_app hβRB W)).trans
        ((Category.assoc _ ((skyHom RB).app W) _).trans
          ((congr_arg _ (Limits.Pi.lift_π _ t)).trans
            ((ΦV.skyscraperPresheafHomEquiv_app_π (𝟙 RB) W.unop
              (etalePointBaseChangeEquiv f x W.unop t)).trans (Category.comp_id _))))
    have hlhs : (η.app W ≫ (βRB.hom ≫ ΦU.skyscraperPresheafFunctor.map fwd).app
          (op ((etaleBaseChange f).obj W.unop))) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => RF) t =
        η.app W ≫ ΦU.toPresheafFiber ((etaleBaseChange f).obj W.unop) t ℱ.obj :=
      (Category.assoc (η.app W) _ _).trans
        ((congr_arg (η.app W ≫ ·)
          ((Category.assoc _ _ _).trans (congr_arg _ hmap_π))).trans
          ((Category.assoc (η.app W) _ _).symm.trans
            (((Category.assoc _ _ fwd).symm.trans (congr_arg (· ≫ fwd) happ)).trans
              ((hfwd_germ W.unop (etalePointBaseChangeEquiv f x W.unop t)).trans
                (congr_arg (fun u => η.app W ≫
                    ΦU.toPresheafFiber ((etaleBaseChange f).obj W.unop) u ℱ.obj)
                  ((etalePointBaseChangeEquiv f x W.unop).symm_apply_apply t))))))
    have hrhs : (η.app W ≫ (ΦU.skyscraperPresheafHomEquiv (𝟙 RF)).app
          (op ((etaleBaseChange f).obj W.unop))) ≫
        Pi.π (fun _ : ΦU.fiber.obj ((etaleBaseChange f).obj W.unop) => RF) t =
        η.app W ≫ ΦU.toPresheafFiber ((etaleBaseChange f).obj W.unop) t ℱ.obj :=
      (Category.assoc (η.app W) _ _).trans
        (congr_arg (η.app W ≫ ·)
          ((ΦU.skyscraperPresheafHomEquiv_app_π (𝟙 RF)
            ((etaleBaseChange f).obj W.unop) t).trans (Category.comp_id _)))
    exact hlhs.trans hrhs.symm
  let iso : RB ≅ RF := ⟨fwd, bwd, hf_b, hb_f⟩
  refine ⟨iso.commRingCatIsoToRingEquiv, fun W s a => ?_⟩
  have hcomp : (ΦV.toPresheafFiber W s ℬ.obj ≫ fwd) ≫ ΦU.presheafFiber.map θ.hom =
      τ.app (op W) ≫
        ΦU.toPresheafFiber ((etaleBaseChange f).obj W)
          ((etalePointBaseChangeEquiv f x W).symm s) 𝒮.obj := by
    rw [hfwd_germ, Category.assoc,
      GrothendieckTopology.Point.toPresheafFiber_naturality, ← Category.assoc]
    have hτ := congr_app hθ (op W)
    dsimp at hτ
    rw [hτ]
  exact ConcreteCategory.congr_hom hcomp a

lemma point_lift_fin {C : Type (u + 1)} [Category.{u} C] [LocallySmall.{u} C]
    {J : GrothendieckTopology C} (Φ : GrothendieckTopology.Point.{u} J)
    (P : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ∀ (M : ℕ) (v : Fin M → ((Φ.presheafFiber (A := CommRingCat.{u})).obj P : Type u)),
      ∃ (X : C) (x : Φ.fiber.obj X) (v' : Fin M → P.obj (op X)),
        ∀ l : Fin M, (Φ.toPresheafFiber X x P).hom (v' l) = v l
  | 0, _ =>
    let ⟨X, x⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
    ⟨X, x, Fin.elim0, fun l => Fin.elim0 l⟩
  | M + 1, v => by
    obtain ⟨X₁, x₁, v₁, hv₁⟩ := point_lift_fin Φ P M (fun l => v l.castSucc)
    obtain ⟨X₂, x₂, a₂, ha₂⟩ := Φ.toPresheafFiber_jointly_surjective (v (Fin.last M))
    let e₁ : Φ.fiber.Elements := ⟨X₁, x₁⟩
    let e₂ : Φ.fiber.Elements := ⟨X₂, x₂⟩
    let e : Φ.fiber.Elements := IsCofiltered.min e₁ e₂
    let g₁ : e ⟶ e₁ := IsCofiltered.minToLeft e₁ e₂
    let g₂ : e ⟶ e₂ := IsCofiltered.minToRight e₁ e₂
    refine ⟨e.1, e.2,
      Fin.snoc (fun l => (P.map g₁.1.op).hom (v₁ l)) ((P.map g₂.1.op).hom a₂),
      fun l => Fin.lastCases ?_ (fun i => ?_) l⟩
    · simp only [Fin.snoc_last]
      have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w g₂.1 e.2 P) a₂
      have hg₂ : Φ.fiber.map g₂.1 e.2 = x₂ := g₂.2
      exact hw.trans (by rw [hg₂]; exact ha₂)
    · simp only [Fin.snoc_castSucc]
      have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w g₁.1 e.2 P) (v₁ i)
      have hg₁ : Φ.fiber.map g₁.1 e.2 = x₁ := g₁.2
      exact hw.trans (by rw [hg₁]; exact hv₁ i)

lemma point_lift_fin_over {C : Type (u + 1)} [Category.{u} C] [LocallySmall.{u} C]
    {J : GrothendieckTopology C} (Φ : GrothendieckTopology.Point.{u} J)
    (P : Cᵒᵖ ⥤ CommRingCat.{u}) (X₀ : C) (x₀ : Φ.fiber.obj X₀)
    (M : ℕ) (v : Fin M → ((Φ.presheafFiber (A := CommRingCat.{u})).obj P : Type u)) :
    ∃ (X : C) (x : Φ.fiber.obj X) (q : X ⟶ X₀) (v' : Fin M → P.obj (op X)),
      Φ.fiber.map q x = x₀ ∧
      ∀ l : Fin M, (Φ.toPresheafFiber X x P).hom (v' l) = v l := by
  obtain ⟨X₁, x₁, v₁, hv₁⟩ := point_lift_fin Φ P M v
  let e₀ : Φ.fiber.Elements := ⟨X₀, x₀⟩
  let e₁ : Φ.fiber.Elements := ⟨X₁, x₁⟩
  let e : Φ.fiber.Elements := IsCofiltered.min e₀ e₁
  let q : e ⟶ e₀ := IsCofiltered.minToLeft e₀ e₁
  let g₁ : e ⟶ e₁ := IsCofiltered.minToRight e₀ e₁
  refine ⟨e.1, e.2, q.1, fun l => (P.map g₁.1.op).hom (v₁ l), q.2, fun l => ?_⟩
  have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w g₁.1 e.2 P) (v₁ l)
  have hg₁ : Φ.fiber.map g₁.1 e.2 = x₁ := g₁.2
  exact hw.trans (by rw [hg₁]; exact hv₁ l)

lemma olsson_of_lmb {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u})
    (hlmb : IsFlatSheafOfRingsLMB 𝒳 𝒜) :
    IsFlatSheafOfRingsOlsson 𝒳 𝒜 := by
  intro x y φ hφ ιx ιy hV hU τ ℱ η θ hτ hη hθ Ω _ _ xpt
  have hflat : (etaleStalkRingHom θ xpt).Flat :=
    hlmb φ hφ ιx ιy hV hU τ ℱ η θ hτ hη hθ Ω xpt
  let f : x.scheme ⟶ y.scheme := LisEt.schemeHom φ
  let AV : Sheaf y.scheme.smallEtaleTopology CommRingCat.{u} := ⟨ιy.functor.op ⋙ 𝒜.obj, hV⟩
  let AU : Sheaf x.scheme.smallEtaleTopology CommRingCat.{u} := ⟨ιx.functor.op ⋙ 𝒜.obj, hU⟩
  let ΦU := Scheme.pointSmallEtale xpt
  let ΦV := Scheme.pointSmallEtale (xpt ≫ f)
  obtain ⟨e, he_germ⟩ := stalk_of_etaleInverseImage f AV ℱ AU η τ θ hη hθ xpt
  let _ : Algebra (etaleStalk ℱ xpt : Type u) (etaleStalk AU xpt : Type u) :=
    (etaleStalkRingHom θ xpt).toAlgebra
  have hFlatMod : Module.Flat (etaleStalk ℱ xpt : Type u) (etaleStalk AU xpt : Type u) := hflat
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨hFlatMod, fun IF hIF => ?_⟩
  by_contra htop
  have h1_map : (1 : (etaleStalk AU xpt : Type u)) ∈
      Ideal.map (etaleStalkRingHom θ xpt) IF := by
    have hmem_top : (1 : (etaleStalk AU xpt : Type u)) ∈ (IF • ⊤ :
        Submodule (etaleStalk ℱ xpt : Type u) (etaleStalk AU xpt : Type u)) := by
      rw [htop]; exact Submodule.mem_top
    rwa [Ideal.smul_top_eq_map] at hmem_top
  let IV : Ideal (etaleStalk AV (xpt ≫ f) : Type u) := Ideal.comap e.toRingHom IF
  let ψ₀ : (etaleStalk AV (xpt ≫ f) : Type u) →+* (etaleStalk AU xpt : Type u) :=
    (etaleStalkRingHom θ xpt).comp e.toRingHom
  have h1_mapV : (1 : (etaleStalk AU xpt : Type u)) ∈ Ideal.map ψ₀ IV := by
    have heIV : Ideal.map e.toRingHom IV = IF :=
      Ideal.map_comap_of_surjective e.toRingHom e.surjective IF
    have hmap_eq : Ideal.map ψ₀ IV = Ideal.map (etaleStalkRingHom θ xpt) IF := by
      rw [show ψ₀ = (etaleStalkRingHom θ xpt).comp e.toRingHom from rfl,
        ← Ideal.map_map, heIV]
    rwa [hmap_eq]
  have hsum : ∃ (M : ℕ) (iv : Fin M → (etaleStalk AV (xpt ≫ f) : Type u))
      (bu : Fin M → (etaleStalk AU xpt : Type u)),
      (∀ l, iv l ∈ IV) ∧ ∑ l : Fin M, ψ₀ (iv l) * bu l = 1 := by
    refine Submodule.span_induction
      (p := fun (z : (etaleStalk AU xpt : Type u)) _ =>
        ∃ (M : ℕ) (iv : Fin M → (etaleStalk AV (xpt ≫ f) : Type u))
          (bu : Fin M → (etaleStalk AU xpt : Type u)),
          (∀ l, iv l ∈ IV) ∧ ∑ l : Fin M, ψ₀ (iv l) * bu l = z)
      ?_ ?_ ?_ ?_ h1_mapV
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨1, fun _ => a, fun _ => 1, fun _ => ha, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, by simp⟩
    · rintro z₁ z₂ _ _ ⟨M₁, i₁, b₁, hi₁, hz₁⟩ ⟨M₂, i₂, b₂, hi₂, hz₂⟩
      refine ⟨M₁ + M₂, Fin.append i₁ i₂, Fin.append b₁ b₂,
        fun l => Fin.addCases
          (fun i => by simpa [Fin.append_left] using hi₁ i)
          (fun i => by simpa [Fin.append_right] using hi₂ i) l, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hz₁, hz₂]
    · rintro c z _ ⟨M, iv, bu, hiv, hz⟩
      refine ⟨M, iv, fun l => c * bu l, hiv, ?_⟩
      rw [← hz, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
  obtain ⟨M, iv, bu, hiv, hsum1⟩ := hsum
  obtain ⟨W, s, ivW, hivW⟩ := point_lift_fin ΦV AV.obj M iv
  let WU : x.scheme.Etale := (etaleBaseChange f).obj W
  let sU : ΦU.fiber.obj WU := (etalePointBaseChangeEquiv f xpt W).symm s
  obtain ⟨Z₁, z₁, q₁, buZ₁, hq₁, hbuZ₁⟩ := point_lift_fin_over ΦU AU.obj WU sU M bu
  let lhs₁ : AU.obj.obj (op Z₁) :=
    ∑ l : Fin M,
      (AU.obj.map q₁.op).hom ((τ.app (op W)).hom (ivW l)) * buZ₁ l
  have hlhs₁_germ : (ΦU.toPresheafFiber Z₁ z₁ AU.obj).hom lhs₁ =
      (ΦU.toPresheafFiber Z₁ z₁ AU.obj).hom 1 := by
    dsimp only [lhs₁]
    rw [map_one, map_sum]
    refine Eq.trans ?_ hsum1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, hbuZ₁ l]
    congr 1
    have hw := ConcreteCategory.congr_hom
      (ΦU.toPresheafFiber_w q₁ z₁ AU.obj) ((τ.app (op W)).hom (ivW l))
    rw [hq₁] at hw
    exact hw.trans ((he_germ W s (ivW l)).symm.trans (by rw [hivW l]; rfl))
  obtain ⟨Z, q₂, z, hq₂, heqZ⟩ :=
    (ΦU.toPresheafFiber_eq_iff' Z₁ z₁ lhs₁ 1).mp hlhs₁_germ
  let q : Z ⟶ WU := q₂ ≫ q₁
  have hqz : ΦU.fiber.map q z = sU := by
    rw [Functor.map_comp, types_comp_apply, hq₂, hq₁]
  let lamZ : (ιx.functor.obj Z).obj ⟶ (ιx.functor.obj WU).obj := ιx.functor.map q
  let lamZW : (ιx.functor.obj Z).obj ⟶ (ιy.functor.obj W).obj :=
    lamZ ≫ chartBaseChangeLift 𝒳 φ ιx ιy W
  let buZ : Fin M → 𝒜.obj.obj (op (ιx.functor.obj Z)) :=
    fun l => (AU.obj.map q₂.op).hom (buZ₁ l)
  have heqZ' : ∑ l : Fin M,
      (𝒜.obj.map (op lamZW)).hom (ivW l) * buZ l = 1 := by
    have h1 : (AU.obj.map q₂.op).hom lhs₁ = 1 := by simpa [map_one] using heqZ
    rw [← h1]
    dsimp [lhs₁, buZ, lamZW, lamZ, q]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul]
    congr 1
    rw [hτ W]
    have hcomp_map : (𝒜.obj.map (op (chartBaseChangeLift 𝒳 φ ιx ιy W)) ≫
        𝒜.obj.map (op (ιx.functor.map q₁))) ≫ 𝒜.obj.map (op (ιx.functor.map q₂)) =
        𝒜.obj.map (op ((ιx.functor.map (q₂ ≫ q₁) :
          (ιx.functor.obj Z).obj ⟶ (ιx.functor.obj WU).obj) ≫
          chartBaseChangeLift 𝒳 φ ιx ιy W)) := by
      rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [ιx.functor.map_comp]
      rfl
    exact (ConcreteCategory.congr_hom hcomp_map (ivW l)).symm
  let gSch : Z.left ⟶ W.left := q.left ≫ pullback.fst W.hom f
  have hEtq : Etale q.left := MorphismProperty.of_postcomp (@Etale) q.left WU.hom WU.prop
    (by rw [MorphismProperty.Over.w q]; exact Z.prop)
  have hSmoothq : Smooth q.left := SmoothOfRelativeDimension.smooth (n := 0) q.left
  have hSmoothFst : Smooth (pullback.fst W.hom f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback W.hom f).flip hφ
  have hSmoothg : Smooth gSch :=
    MorphismProperty.comp_mem (@Smooth) q.left (pullback.fst W.hom f) hSmoothq hSmoothFst
  have hzg_eq : z.left ≫ gSch = s.left := by
    have h1 : etalePointBaseChangeEquiv f xpt W (ΦU.fiber.map q z) = s := by
      rw [hqz]; exact (etalePointBaseChangeEquiv f xpt W).apply_symm_apply s
    have h2 : (z.left ≫ q.left) ≫ pullback.fst W.hom f = s.left :=
      congr_arg CommaMorphism.left h1
    exact (Category.assoc z.left q.left (pullback.fst W.hom f)).symm.trans h2
  obtain ⟨V'', h, hh_et, σ, v'', hσg, hv''h⟩ :=
    exists_etale_section_of_smooth gSch z.left
  let W'' : y.scheme.Etale := Scheme.Etale.mk (h ≫ W.hom)
  let hEt : W'' ⟶ W := MorphismProperty.Over.homMk h (show h ≫ W.hom = W''.hom from rfl) trivial
  let s'' : ΦV.fiber.obj W'' := Over.homMk v''
    ((Category.assoc v'' h W.hom).symm.trans
      ((congr_arg (· ≫ W.hom) (hv''h.trans hzg_eq)).trans s.w))
  have hs'' : ΦV.fiber.map hEt s'' = s :=
    Over.OverMorphism.ext (hv''h.trans hzg_eq)
  have : 𝒳.proj.IsHomLift (etaleOverHom y W'') (ιy.lift W'') := ιy.isLift W''
  have : 𝒳.proj.IsHomLift (etaleOverHom x Z) (ιx.lift Z) := ιx.isLift Z
  have hdomW'' : 𝒳.proj.obj (ιy.functor.obj W'').obj = Over.mk (W''.hom ≫ y.overObj.hom) :=
    IsHomLift.domain_eq 𝒳.proj (etaleOverHom y W'') (ιy.lift W'')
  have hdomZ : 𝒳.proj.obj (ιx.functor.obj Z).obj = Over.mk (Z.hom ≫ x.overObj.hom) :=
    IsHomLift.domain_eq 𝒳.proj (etaleOverHom x Z) (ιx.lift Z)
  have hσ_over : σ ≫ Z.hom ≫ x.overObj.hom = W''.hom ≫ y.overObj.hom := by
    have hpb_over : pullback.fst W.hom f ≫ W.hom ≫ y.overObj.hom = WU.hom ≫ x.overObj.hom :=
      (Category.assoc (pullback.fst W.hom f) W.hom y.overObj.hom).symm.trans
        ((congr_arg (· ≫ y.overObj.hom) pullback.condition).trans
          ((Category.assoc (pullback.snd W.hom f) f y.overObj.hom).trans
            (congr_arg (pullback.snd W.hom f ≫ ·) (Over.w (𝒳.proj.map φ)))))
    have hg_over : gSch ≫ W.hom ≫ y.overObj.hom = Z.hom ≫ x.overObj.hom :=
      (Category.assoc q.left (pullback.fst W.hom f) (W.hom ≫ y.overObj.hom)).trans
        ((congr_arg (q.left ≫ ·) hpb_over).trans
          ((Category.assoc q.left WU.hom x.overObj.hom).symm.trans
            (congr_arg (· ≫ x.overObj.hom) (MorphismProperty.Over.w q))))
    exact (congr_arg (σ ≫ ·) hg_over.symm).trans
      ((Category.assoc σ gSch (W.hom ≫ y.overObj.hom)).symm.trans
        ((congr_arg (· ≫ (W.hom ≫ y.overObj.hom)) hσg).trans
          (Category.assoc h W.hom y.overObj.hom).symm))
  let σMid : Over.mk (W''.hom ≫ y.overObj.hom) ⟶ Over.mk (Z.hom ≫ x.overObj.hom) :=
    Over.homMk σ hσ_over
  let σOver : 𝒳.proj.obj (ιy.functor.obj W'').obj ⟶ 𝒳.proj.obj (ιx.functor.obj Z).obj :=
    eqToHom hdomW'' ≫ σMid ≫ eqToHom hdomZ.symm
  let hMap : (ιy.functor.obj W'').obj ⟶ (ιy.functor.obj W).obj := ιy.functor.map hEt
  have hfac_over : 𝒳.proj.map hMap = σOver ≫ 𝒳.proj.map lamZW := by
    have : 𝒳.proj.IsHomLift (etaleOverMap x q) lamZ := ιx.map_isLift q
    let p₁ : Over.mk (WU.hom ≫ x.overObj.hom) ⟶ Over.mk (W.hom ≫ y.overObj.hom) :=
      Over.homMk (pullback.fst W.hom f)
        ((Category.assoc (pullback.fst W.hom f) W.hom y.overObj.hom).symm.trans
          ((congr_arg (· ≫ y.overObj.hom) pullback.condition).trans
            ((Category.assoc (pullback.snd W.hom f) f y.overObj.hom).trans
              (congr_arg (pullback.snd W.hom f ≫ ·) (Over.w (𝒳.proj.map φ))))))
    have : 𝒳.proj.IsHomLift p₁ (chartBaseChangeLift 𝒳 φ ιx ιy W) := by
      dsimp [chartBaseChangeLift]; infer_instance
    have : 𝒳.proj.IsHomLift (etaleOverMap x q ≫ p₁) lamZW := inferInstance
    have : 𝒳.proj.IsHomLift (etaleOverMap y hEt) hMap := ιy.map_isLift hEt
    have hh_eq := IsHomLift.fac' 𝒳.proj (etaleOverMap y hEt) hMap
    have hlam_eq := IsHomLift.fac' 𝒳.proj (etaleOverMap x q ≫ p₁) lamZW
    rw [hh_eq, hlam_eq]
    dsimp [σOver]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    dsimp [σMid, etaleOverMap, p₁, hEt, gSch]
    exact hσg.symm
  have : 𝒳.proj.IsStronglyCartesian (𝒳.proj.map lamZW) lamZW :=
    𝒳.isGroupoidFibered (𝒳.proj.map lamZW) lamZW inferInstance
  have : 𝒳.proj.IsHomLift (σOver ≫ 𝒳.proj.map lamZW) hMap :=
    hfac_over ▸ (inferInstance : 𝒳.proj.IsHomLift (𝒳.proj.map hMap) hMap)
  let σLift : (ιy.functor.obj W'').obj ⟶ (ιx.functor.obj Z).obj :=
    Functor.IsStronglyCartesian.map 𝒳.proj (𝒳.proj.map lamZW) lamZW (g := σOver) rfl hMap
  have hσLift_fac : σLift ≫ lamZW = hMap :=
    Functor.IsStronglyCartesian.fac 𝒳.proj (𝒳.proj.map lamZW) lamZW (g := σOver) rfl hMap
  have heqW'' := congr_arg (𝒜.obj.map (op σLift)).hom heqZ'
  rw [map_one, map_sum] at heqW''
  have h1_germ := congr_arg (ΦV.toPresheafFiber W'' s'' AV.obj).hom heqW''
  rw [map_one, map_sum] at h1_germ
  have h1_mem : (1 : (etaleStalk AV (xpt ≫ f) : Type u)) ∈ IV := by
    have hsum_mem : (∑ l : Fin M,
        (ΦV.toPresheafFiber W'' s'' AV.obj).hom
          ((𝒜.obj.map (op σLift)).hom
            ((𝒜.obj.map (op lamZW)).hom (ivW l) * buZ l)) :
        (etaleStalk AV (xpt ≫ f) : Type u)) ∈ IV := by
      refine Ideal.sum_mem IV (fun l _ => ?_)
      rw [map_mul, map_mul]
      refine Ideal.mul_mem_right _ IV ?_
      have hmap_eq : (𝒜.obj.map (op σLift)).hom ((𝒜.obj.map (op lamZW)).hom (ivW l)) =
          (AV.obj.map hEt.op).hom (ivW l) := by
        have : 𝒜.obj.map (op lamZW) ≫ 𝒜.obj.map (op σLift) = 𝒜.obj.map (op hMap) := by
          rw [← Functor.map_comp, ← hσLift_fac]; rfl
        exact ConcreteCategory.congr_hom this (ivW l)
      rw [hmap_eq]
      have hw : (ΦV.toPresheafFiber W'' s'' AV.obj).hom ((AV.obj.map hEt.op).hom (ivW l)) =
          iv l := by
        have hw₀ := ConcreteCategory.congr_hom (ΦV.toPresheafFiber_w hEt s'' AV.obj) (ivW l)
        rw [hs'', hivW l] at hw₀
        exact hw₀
      exact hw.symm ▸ hiv l
    exact h1_germ ▸ hsum_mem
  have h1_IF : (1 : (etaleStalk ℱ xpt : Type u)) ∈ IF := by
    have : e 1 ∈ IF := h1_mem
    rwa [map_one] at this
  exact hIF (Ideal.eq_top_of_isUnit_mem IF h1_IF isUnit_one)

lemma lmb_of_olsson {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u})
    (hols : IsFlatSheafOfRingsOlsson 𝒳 𝒜) :
    IsFlatSheafOfRingsLMB 𝒳 𝒜 := by
  intro x y φ hφ ιx ιy hV hU τ ℱ η θ hτ hη hθ Ω _ _ xpt
  let AU : Sheaf x.scheme.smallEtaleTopology CommRingCat.{u} := ⟨ιx.functor.op ⋙ 𝒜.obj, hU⟩
  let _ : Algebra (etaleStalk ℱ xpt : Type u) (etaleStalk AU xpt : Type u) :=
    (etaleStalkRingHom θ xpt).toAlgebra
  have hff : Module.FaithfullyFlat (etaleStalk ℱ xpt : Type u) (etaleStalk AU xpt : Type u) :=
    hols φ hφ ιx ιy hV hU τ ℱ η θ hτ hη hθ Ω xpt
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal
    (R := (etaleStalk ℱ xpt : Type u))
    (M := (etaleStalk AU xpt : Type u))).mp hff).1

end

end MO362905Proof

theorem OMA.solution : type_of% @OMA.S_mo_362905.main :=
  fun _ 𝒳 𝒜 => ⟨MO362905Proof.lmb_of_olsson 𝒳 𝒜, MO362905Proof.olsson_of_lmb 𝒳 𝒜⟩
