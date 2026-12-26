import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1.R2.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1.R2
-- Credit: @GusEllerm

namespace OMA.Proof_weakBSD_R1_H2_R3_H1_R2_H2

open Polynomial

private def toAut {K : Type*} [Field K] (s : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s

private lemma algHom_surjective_of_isAlgClosed
    {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    [IsAlgClosed A] [Algebra.IsAlgebraic K B] (g : A →ₐ[K] B) :
    Function.Surjective g := by
  intro y
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set p : K[X] := minpoly K y
  have hp_ne : p ≠ 0 := minpoly.ne_zero hint
  have hsplits : Splits (p.map (algebraMap K A)) := IsAlgClosed.splits _
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hsplits
  have hlead : (p.map (algebraMap K A)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    exact Polynomial.map_ne_zero hp_ne
  have hmap : p.map (algebraMap K B) = (p.map (algebraMap K A)).map g.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact (g.commutes x).symm
  have heval0 : Polynomial.eval y (p.map (algebraMap K B)) = 0 := by
    rw [Polynomial.eval_map, ← aeval_def]
    exact minpoly.aeval K y
  rw [hmap, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at heval0
  have hglead : g (p.map (algebraMap K A)).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff g g.injective).mpr hlead
  have hprod0 : (s.map (fun r => Polynomial.eval y ((X - C r).map g.toRingHom))).prod = 0 :=
    (mul_eq_zero.mp heval0).resolve_left hglead
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sub_eq_zero] at hr
  exact ⟨r, hr.symm⟩

private lemma algEquiv_bijective_of_isAlgClosed
    {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    [IsAlgClosed A] [Algebra.IsAlgebraic K B] (g : A →ₐ[K] B) :
    Function.Bijective g :=
  ⟨g.injective, algHom_surjective_of_isAlgClosed g⟩

private lemma range_mapOfAlgebra_eq_fixingSubgroup
    {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
    (L_sub : IntermediateField K (AlgebraicClosure K))
    (eL : L_sub ≃+* L) (heL : ∀ x : K, eL (algebraMap K L_sub x) = algebraMap K L x)
    (hNorm : L_sub.fixingSubgroup.Normal)
    (s : Field.absoluteGaloisGroup K) :
    toAut s ∈ L_sub.fixingSubgroup ↔
      ∃ t : Field.absoluteGaloisGroup L,
        Field.absoluteGaloisGroup.mapOfAlgebra K L t = s := by
  have _hAlgKCL : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)
  let e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
    AlgEquiv.ofBijective g (algEquiv_bijective_of_isAlgClosed g)
  let φ : L_sub →ₐ[K] AlgebraicClosure K :=
    { toFun := fun y => e.symm (algebraMap L (AlgebraicClosure L) (eL y))
      map_one' := by simp
      map_mul' := by intro a b; simp
      map_zero' := by simp
      map_add' := by intro a b; simp
      commutes' := fun x => by
        simp only [heL x]
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change algebraMap L (AlgebraicClosure L) (algebraMap K L x) =
          g (algebraMap K (AlgebraicClosure K) x)
        rw [g.commutes x]
        rfl }
  let σ₀_hom : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    φ.liftNormal (AlgebraicClosure K)
  let σ₀ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    AlgEquiv.ofBijective σ₀_hom
      (AlgHom.normal_bijective K (AlgebraicClosure K) (AlgebraicClosure K) σ₀_hom)
  have hσ₀ : ∀ y : L_sub, σ₀ (y : AlgebraicClosure K) = φ y :=
    fun y => φ.liftNormal_commutes (AlgebraicClosure K) y
  have hmap_spec : ∀ (t : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      e (toAut (Field.absoluteGaloisGroup.mapOfAlgebra K L t) x) = toAut t (e x) := by
    intro t x
    exact ((toAut t).restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x
  constructor
  · intro hs
    have hconj : σ₀⁻¹ * toAut s * σ₀ ∈ L_sub.fixingSubgroup := by
      have h1 : σ₀⁻¹ * toAut s * (σ₀⁻¹)⁻¹ ∈ L_sub.fixingSubgroup :=
        hNorm.conj_mem (toAut s) hs σ₀⁻¹
      simpa only [inv_inv] using h1
    let t_K : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L := e.symm.trans ((toAut s).trans e)
    have ht_L : ∀ z : L,
        t_K (algebraMap L (AlgebraicClosure L) z) = algebraMap L (AlgebraicClosure L) z := by
      intro z
      let y : L_sub := eL.symm z
      have hz : eL y = z := eL.apply_symm_apply z
      have hfix_y : (σ₀⁻¹ * toAut s * σ₀) (y : AlgebraicClosure K) = (y : AlgebraicClosure K) :=
        hconj ⟨y, y.2⟩
      have hsy : toAut s (φ y) = φ y := by
        rw [← hσ₀ y]
        have h1 : σ₀ ((σ₀⁻¹ * toAut s * σ₀) (y : AlgebraicClosure K)) = σ₀ (y : AlgebraicClosure K) :=
          congrArg σ₀ hfix_y
        have h2 : σ₀ ((σ₀⁻¹ * toAut s * σ₀) (y : AlgebraicClosure K)) =
            toAut s (σ₀ (y : AlgebraicClosure K)) := by
          change (σ₀ * (σ₀⁻¹ * toAut s * σ₀)) (y : AlgebraicClosure K) =
            (toAut s * σ₀) (y : AlgebraicClosure K)
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        exact h2.symm.trans h1
      have hφy : φ y = e.symm (algebraMap L (AlgebraicClosure L) z) := by
        change e.symm (algebraMap L (AlgebraicClosure L) (eL y)) = _
        rw [hz]
      change e (toAut s (e.symm (algebraMap L (AlgebraicClosure L) z))) =
        algebraMap L (AlgebraicClosure L) z
      rw [← hφy, hsy, hφy, AlgEquiv.apply_symm_apply]
    let t : Field.absoluteGaloisGroup L :=
      ({ t_K with commutes' := ht_L } : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    refine ⟨t, ?_⟩
    change toAut (Field.absoluteGaloisGroup.mapOfAlgebra K L t) = toAut s
    ext x
    apply e.injective
    rw [hmap_spec t x]
    change e (toAut s (e.symm (e x))) = e (toAut s x)
    rw [AlgEquiv.symm_apply_apply]
  · rintro ⟨t, rfl⟩
    let s' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
      toAut (Field.absoluteGaloisGroup.mapOfAlgebra K L t)
    have hconj : σ₀⁻¹ * s' * σ₀ ∈ L_sub.fixingSubgroup := by
      intro ⟨x, hx⟩
      let y : L_sub := ⟨x, hx⟩
      change (σ₀⁻¹ * s' * σ₀) (y : AlgebraicClosure K) = (y : AlgebraicClosure K)
      apply σ₀.injective
      have h2 : σ₀ ((σ₀⁻¹ * s' * σ₀) (y : AlgebraicClosure K)) = s' (σ₀ (y : AlgebraicClosure K)) := by
        change (σ₀ * (σ₀⁻¹ * s' * σ₀)) (y : AlgebraicClosure K) = (s' * σ₀) (y : AlgebraicClosure K)
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [h2, hσ₀ y]
      apply e.injective
      rw [hmap_spec t (φ y)]
      have heφ : e (φ y) = algebraMap L (AlgebraicClosure L) (eL y) :=
        AlgEquiv.apply_symm_apply e _
      rw [heφ, (toAut t).commutes (eL y)]
    have hback := hNorm.conj_mem _ hconj σ₀
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel,
      one_mul] at hback
    exact hback

private lemma numberField_of_finiteDimensional
    (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : NumberField L := by
  have _hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have _hsc : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    simp only [eq_ratCast, map_ratCast]
  have _hfin : FiniteDimensional ℚ L := Module.Finite.trans K L
  exact ⟨⟩

private lemma range_map_of_ringHom
    {K L : Type} [Field K] [Field L] (f : K →+* L)
    (L_sub : IntermediateField K (AlgebraicClosure K))
    (eL : L_sub ≃+* L) (heL : ∀ x : K, eL (algebraMap K L_sub x) = f x)
    (hInt : ∀ y : L, ∃ p : K[X], p.Monic ∧ Polynomial.eval₂ f y p = 0)
    (hNorm : L_sub.fixingSubgroup.Normal)
    (s : Field.absoluteGaloisGroup K) :
    toAut s ∈ L_sub.fixingSubgroup ↔
      ∃ t : Field.absoluteGaloisGroup L,
        Field.absoluteGaloisGroup.map f t = s := by
  let _instKL : Algebra K L := f.toAlgebra
  have _hInt : Algebra.IsIntegral K L := ⟨hInt⟩
  have _hAlgKL : Algebra.IsAlgebraic K L := Algebra.IsIntegral.isAlgebraic
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _instCL : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact range_mapOfAlgebra_eq_fixingSubgroup L_sub eL heL hNorm s

private lemma range_map_eq_fixingSubgroup
    (K : Type) [Field K] [NumberField K]
    (L_sub : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L_sub]
    (hNorm : L_sub.fixingSubgroup.Normal) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      ∀ s : Field.absoluteGaloisGroup K,
        toAut s ∈ L_sub.fixingSubgroup ↔
          ∃ t : Field.absoluteGaloisGroup L,
            Field.absoluteGaloisGroup.map (algebraMap K L) t = s := by
  have _hNF : NumberField L_sub := numberField_of_finiteDimensional K L_sub
  refine ⟨L_sub, inferInstance, _hNF, inferInstance, fun s => ?_⟩
  have hAlgOrig : Algebra.IsAlgebraic K L_sub := Algebra.IsAlgebraic.of_finite K L_sub
  exact range_map_of_ringHom (algebraMap K L_sub) L_sub (RingEquiv.refl L_sub) (fun _ => rfl)
    (fun y => hAlgOrig.isIntegral.isIntegral y) hNorm s

end OMA.Proof_weakBSD_R1_H2_R3_H1_R2_H2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2.H2 := by
  classical
  intro K _ _ U hU_open hU_mul
  have hU1 : U 1 := by
    have h := hU_mul 1 1
    rw [one_mul] at h
    exact h.mpr Iff.rfl
  have hU_inv : ∀ s, U s → U s⁻¹ := fun s hs => by
    have h := hU_mul s s⁻¹
    rw [mul_inv_cancel] at h
    exact (h.mp hU1).mp hs
  have hU_inv_iff : ∀ s, U s⁻¹ ↔ U s := fun s => by
    have h := hU_mul s s⁻¹
    rw [mul_inv_cancel] at h
    exact (h.mp hU1).symm
  let H_gal : Subgroup (Field.absoluteGaloisGroup K) :=
    { carrier := {s | U s}
      mul_mem' := fun {s t} hs ht => (hU_mul s t).mpr (iff_of_true hs ht)
      one_mem' := hU1
      inv_mem' := fun {s} hs => hU_inv s hs }
  have hH_gal_normal : H_gal.Normal := by
    constructor
    intro s hs g
    change U (g * s * g⁻¹)
    rw [hU_mul (g * s) g⁻¹, hU_mul g s, hU_inv_iff g]
    exact ⟨fun h => h.mpr hs, fun h => iff_of_true h hs⟩
  let H : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := H_gal
  have hH_open : IsOpen (H : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := hU_open
  have hH_closed : IsClosed (H : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
    Subgroup.isClosed_of_isOpen H hH_open
  let Hc : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := ⟨H, hH_closed⟩
  let L_sub : IntermediateField K (AlgebraicClosure K) := IntermediateField.fixedField H
  have hfix : L_sub.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have _hfinKL : FiniteDimensional K L_sub := by
    rw [← InfiniteGalois.isOpen_iff_finite L_sub, hfix]
    exact hH_open
  have hNorm : L_sub.fixingSubgroup.Normal := hfix.symm ▸ hH_gal_normal
  obtain ⟨L, instF, instNF, instA, hspec⟩ :=
    OMA.Proof_weakBSD_R1_H2_R3_H1_R2_H2.range_map_eq_fixingSubgroup K L_sub hNorm
  refine ⟨L, instF, instNF, instA, fun s => ?_⟩
  rw [← hspec s, hfix]
  rfl
