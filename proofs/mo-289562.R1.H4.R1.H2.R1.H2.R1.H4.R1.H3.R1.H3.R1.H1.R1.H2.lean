import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_289562

noncomputable section

section Completion

open PowerSeries

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

private def completion : Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simp [(A i).zero_mem]
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def homogeneousSeries (i : ℕ) : A i →+ completion A where
  toFun x := ⟨monomial i (x : R), fun j => by
    by_cases h : j = i
    · subst j
      simp [coeff_monomial_same, x.2]
    · simp [coeff_monomial, h]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (monomial i) (x : R) (y : R))

private def homogeneousSum : (DirectSum ℕ fun i => ↥(A i)) →+* completion A :=
  DirectSum.toSemiring (homogeneousSeries A)
    (Subtype.ext (by
      apply PowerSeries.ext
      intro n
      change coeff n (monomial 0 (1 : R)) = coeff n 1
      rw [coeff_monomial, coeff_one]))
    (fun a b => Subtype.ext (monomial_mul_monomial _ _ _ _).symm)

private def includeRing : R →+* completion A :=
  (homogeneousSum A).comp (DirectSum.decomposeRingEquiv A).toRingHom

private lemma coeff_includeRing (r : R) (i : ℕ) :
    coeff i (includeRing A r : PowerSeries R) = (DirectSum.decompose A r i : R) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
  · simp
  · intro j x
    have he : includeRing A (x : R) =
        homogeneousSum A (DirectSum.of (fun j => ↥(A j)) j x) := by
      change homogeneousSum A (DirectSum.decompose A (x : R)) = _
      rw [DirectSum.decompose_coe]
    rw [he, homogeneousSum, DirectSum.toSemiring_of]
    change coeff i (monomial j (x : R)) = _
    by_cases h : i = j
    · subst i
      simp [coeff_monomial_same, DirectSum.of_eq_same]
    · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A x.2 (Ne.symm h)]
  · intro x y hx hy
    rw [map_add, Subring.coe_add, map_add, hx, hy, DirectSum.decompose_add]
    rfl

private lemma includeRing_of_mem {d : ℕ} {x : R} (hx : x ∈ A d) :
    (includeRing A x : PowerSeries R) = monomial d x := by
  apply PowerSeries.ext
  intro i
  rw [coeff_includeRing]
  by_cases h : i = d
  · subst i
    rw [coeff_monomial_same, DirectSum.decompose_of_mem_same A hx]
  · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A hx (Ne.symm h)]

private lemma coeff_monomial_mul (d k : ℕ) (a : R) (f : PowerSeries R) :
    coeff k (monomial d a * f) = if d ≤ k then a * coeff (k - d) f else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (d, k - d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hfst : p.1 ≠ d := fun he => hpne (Prod.ext he (by omega))
      simp [coeff_monomial, hfst]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hfst : p.1 ≠ d := by omega
    simp [coeff_monomial, hfst]

private lemma coeff_mul_monomial (d k : ℕ) (a : R) (f : PowerSeries R) :
    coeff k (f * monomial d a) = if d ≤ k then coeff (k - d) f * a else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (k - d, d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsnd : p.2 ≠ d := fun he => hpne (Prod.ext (by omega) he)
      simp [coeff_monomial, hsnd]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsnd : p.2 ≠ d := by omega
    simp [coeff_monomial, hsnd]

private abbrev c (f : completion A) (i : ℕ) : R := coeff i (f : PowerSeries R)

private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom)
            (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

private lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

private def oppositeCompletionEquiv : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨PowerSeries.mk (fun i => (c (oppositeGrade A) f i).unop), by
    intro i
    rw [coeff_mk]
    exact f.2 i⟩
  invFun f := ⟨PowerSeries.mk (fun i => MulOpposite.op (c A f.unop i)), by
    intro i
    rw [coeff_mk]
    exact f.unop.2 i⟩
  left_inv f := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  right_inv f := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op]
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f + g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop) +
        PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop))
    simp only [coeff_mk, c, Subring.coe_add, map_add, MulOpposite.unop_add]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f * g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop) *
        PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop))
    simp only [coeff_mk, c, Subring.coe_mul, coeff_mul]
    change (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, _) = _
    rw [map_sum]
    simp only [MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_mul]
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p =>
      (c (oppositeGrade A) g p.1).unop * (c (oppositeGrade A) f p.2).unop)

end Completion

section ProjectiveTransport

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

private lemma projective_compHom_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (M : Type) [AddCommGroup M] [Module R₂ M]
    (hP : Projective (ModuleCat.of R₂ M)) :
    letI : Module R₁ M := Module.compHom M e.toRingHom
    Projective (ModuleCat.of R₁ M) := by
  letI : Module R₁ M := Module.compHom M e.toRingHom
  have hModP : Module.Projective R₂ M := (IsProjective.iff_projective M).mpr hP
  refine (IsProjective.iff_projective M).mp (Module.Projective.of_lifting_property ?_)
  intro A B _ _ _ _ f g hf
  letI : Module R₂ A := Module.compHom A e.symm.toRingHom
  letI : Module R₂ B := Module.compHom B e.symm.toRingHom
  let f' : A →ₗ[R₂] B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r a => f.map_smul (e.symm r) a }
  let g' : M →ₗ[R₂] B :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r m => by
        change g (r • m) = e.symm r • g m
        have hsm : r • m = e (e.symm r) • m := by simp
        rw [hsm]
        exact g.map_smul (e.symm r) m }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{
    toFun := h'
    map_add' := h'.map_add
    map_smul' := fun r m => by
      change h' (e r • m) = r • h' m
      have := h'.map_smul (e r) m
      change h' (e r • m) = e.symm (e r) • h' m at this
      simpa using this }, ?_⟩
  apply LinearMap.ext
  intro m
  exact LinearMap.congr_fun hh' m

private lemma hasProjectiveDimensionLE_compHom_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R₂ M],
      HasProjectiveDimensionLE (ModuleCat.of R₂ M) n →
      letI : Module R₁ M := Module.compHom M e.toRingHom
      HasProjectiveDimensionLE (ModuleCat.of R₁ M) n
  | 0, M, _, _, hM => by
    letI : Module R₁ M := Module.compHom M e.toRingHom
    rw [← projective_iff_hasProjectiveDimensionLE_zero _] at hM ⊢
    exact projective_compHom_of_ringEquiv e M hM
  | n + 1, M, _, _, hM => by
    letI : Module R₁ M := Module.compHom M e.toRingHom
    let p : (M →₀ R₂) →ₗ[R₂] M := Finsupp.linearCombination R₂ id
    have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
    have hFreeProj : Projective (ModuleCat.of R₂ (M →₀ R₂)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis M R₂ (M →₀ R₂))
    have hKer : HasProjectiveDimensionLE (ModuleCat.of R₂ (LinearMap.ker p)) n :=
      ((LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₃_iff n hFreeProj).mp hM
    letI : Module R₁ (M →₀ R₂) := Module.compHom (M →₀ R₂) e.toRingHom
    let p₁ : (M →₀ R₂) →ₗ[R₁] M :=
      { toFun := p
        map_add' := p.map_add
        map_smul' := fun r x => p.map_smul (e r) x }
    have hp₁ : Function.Surjective p₁ := hp
    have hFreeProj₁ : Projective (ModuleCat.of R₁ (M →₀ R₂)) :=
      projective_compHom_of_ringEquiv e (M →₀ R₂) hFreeProj
    have hKer₁ : HasProjectiveDimensionLE (ModuleCat.of R₁ (LinearMap.ker p₁)) n := by
      let : Module R₁ (LinearMap.ker p) := Module.compHom (LinearMap.ker p) e.toRingHom
      have : HasProjectiveDimensionLE (ModuleCat.of R₁ (LinearMap.ker p)) n :=
        hasProjectiveDimensionLE_compHom_of_ringEquiv e n (LinearMap.ker p) hKer
      let eIso : ModuleCat.of R₁ (LinearMap.ker p) ≅ ModuleCat.of R₁ (LinearMap.ker p₁) :=
        { hom := ModuleCat.ofHom
            { toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl }
      exact hasProjectiveDimensionLT_of_iso eIso (n + 1)
    exact ((LinearMap.shortExact_shortComplexKer hp₁).hasProjectiveDimensionLT_X₃_iff
      n hFreeProj₁).mpr hKer₁

private lemma hasProjectiveDimensionLE_quotient_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (n : ℕ)
    (hR₂ : ∀ K' : Submodule R₂ R₂, HasProjectiveDimensionLE (ModuleCat.of R₂ (R₂ ⧸ K')) n)
    (K : Submodule R₁ R₁) :
    HasProjectiveDimensionLE (ModuleCat.of R₁ (R₁ ⧸ K)) n := by
  let K' : Submodule R₂ R₂ :=
    { carrier := {y | e.symm y ∈ K}
      zero_mem' := by
        change e.symm 0 ∈ K
        rw [map_zero]
        exact K.zero_mem
      add_mem' := fun {a b} ha hb => by
        change e.symm (a + b) ∈ K
        rw [map_add]
        exact K.add_mem ha hb
      smul_mem' := fun r y hy => by
        change e.symm (r * y) ∈ K
        rw [map_mul]
        exact K.smul_mem (e.symm r) hy }
  let : Module R₁ (R₂ ⧸ K') := Module.compHom (R₂ ⧸ K') e.toRingHom
  have : HasProjectiveDimensionLE (ModuleCat.of R₁ (R₂ ⧸ K')) n :=
    hasProjectiveDimensionLE_compHom_of_ringEquiv e n (R₂ ⧸ K') (hR₂ K')
  let toF : (R₁ ⧸ K) →ₗ[R₁] (R₂ ⧸ K') :=
    Submodule.liftQ K
      { toFun := fun x => Submodule.Quotient.mk (e x)
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul]
          rfl }
      (fun x hx => by
        change Submodule.Quotient.mk (e x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change e.symm (e x) ∈ K
        simpa using hx)
  let : Module R₂ (R₁ ⧸ K) := Module.compHom (R₁ ⧸ K) e.symm.toRingHom
  let invF2 : (R₂ ⧸ K') →ₗ[R₂] (R₁ ⧸ K) :=
    Submodule.liftQ K'
      { toFun := fun y => Submodule.Quotient.mk (e.symm y)
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r y => by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul]
          rfl }
      (fun y hy => by
        change Submodule.Quotient.mk (e.symm y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hy)
  let invF : (R₂ ⧸ K') →ₗ[R₁] (R₁ ⧸ K) :=
    { toFun := invF2
      map_add' := invF2.map_add
      map_smul' := fun r y => by
        change invF2 (e r • y) = r • invF2 y
        rw [invF2.map_smul (e r) y]
        change e.symm (e r) • invF2 y = r • invF2 y
        simp }
  let eqv : (R₁ ⧸ K) ≃ₗ[R₁] (R₂ ⧸ K') :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply LinearMap.ext
        intro y
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K' y
        change Submodule.Quotient.mk (e (e.symm r)) = Submodule.Quotient.mk r
        simp)
      (by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
        change Submodule.Quotient.mk (e.symm (e r)) = Submodule.Quotient.mk r
        simp)
  exact hasProjectiveDimensionLT_of_iso eqv.symm.toModuleIso (n + 1)

end ProjectiveTransport

section GradedMatrices

private def matMap {R : Type} [Ring R] {m₁ m₂ : ℕ} (M : Fin m₁ → Fin m₂ → R) :
    (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) where
  toFun v b := ∑ a, v a * M a b
  map_add' u v := by
    funext b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext b
    simp [mul_assoc, Finset.mul_sum]

private lemma matMap_single {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M : Fin m₁ → Fin m₂ → R) (a : Fin m₁) (b : Fin m₂) :
    matMap M (Pi.single a 1) b = M a b := by
  classical
  simp only [matMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private lemma linearMap_eq_matMap {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R)) :
    f = matMap (fun a b => f (Pi.single a 1) b) := by
  classical
  apply LinearMap.ext
  intro v
  funext b
  have hv : v = ∑ a : Fin m₁, v a • Pi.single a (1 : R) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma matMap_comp {R : Type} [Ring R] {m₁ m₂ m₃ : ℕ}
    (M₁ : Fin m₁ → Fin m₂ → R) (M₂ : Fin m₂ → Fin m₃ → R) :
    (matMap M₂).comp (matMap M₁) = matMap (fun a c => ∑ b, M₁ a b * M₂ b c) := by
  apply LinearMap.ext
  intro v
  funext c
  change (∑ b, (∑ a, v a * M₁ a b) * M₂ b c) = ∑ a, v a * ∑ b, M₁ a b * M₂ b c
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma matMap_eq_iff {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M₁ M₂ : Fin m₁ → Fin m₂ → R) :
    matMap M₁ = matMap M₂ ↔ M₁ = M₂ := by
  constructor
  · intro h
    funext a b
    have := congrArg (fun f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) => f (Pi.single a 1) b) h
    simpa only [matMap_single] using this
  · rintro rfl; rfl

private lemma matMap_eq_zero_iff {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M : Fin m₁ → Fin m₂ → R) :
    matMap M = 0 ↔ ∀ a b, M a b = 0 := by
  constructor
  · intro h a b
    have := congrArg (fun f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) => f (Pi.single a 1) b) h
    simpa only [matMap_single, LinearMap.zero_apply, Pi.zero_apply] using this
  · intro h
    apply LinearMap.ext
    intro v
    funext b
    simp [matMap, h]

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def IsHomogVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) : Prop :=
  ∀ a : Fin m, (d a ≤ t → v a ∈ G (t - d a)) ∧ (t < d a → v a = 0)

private def projVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) : Fin m → S :=
  fun a => if d a ≤ t then GradedRing.proj G (t - d a) (v a) else 0

private lemma isHomogVec_projVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) :
    IsHomogVec G d t (projVec G d t v) := by
  intro a
  constructor
  · intro hle
    simp only [projVec, if_pos hle, GradedRing.proj_apply]
    exact (DirectSum.decompose G (v a) (t - d a)).2
  · intro hlt
    simp only [projVec, if_neg (Nat.not_le.mpr hlt)]

private lemma projVec_of_isHomogVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) {v : Fin m → S}
    (hv : IsHomogVec G d t v) : projVec G d t v = v := by
  funext a
  by_cases h : d a ≤ t
  · simp only [projVec, if_pos h, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same G ((hv a).1 h)
  · simp only [projVec, if_neg h]
    exact ((hv a).2 (Nat.lt_of_not_ge h)).symm

private lemma exists_sum_projVec {m : ℕ} (d : Fin m → ℕ) (v : Fin m → S) :
    ∃ N : ℕ, v = ∑ t ∈ Finset.range N, projVec G d t v := by
  classical
  let s : Finset ℕ :=
    Finset.univ.biUnion fun a : Fin m =>
      (DirectSum.decompose G (v a)).support.image (fun k => k + d a)
  refine ⟨s.sup id + 1, ?_⟩
  funext a
  rw [Finset.sum_apply]
  have hsum : (∑ k ∈ (DirectSum.decompose G (v a)).support, GradedRing.proj G k (v a)) = v a := by
    simpa [GradedRing.proj_apply] using DirectSum.sum_support_decompose G (v a)
  rw [← hsum]
  symm
  refine Finset.sum_bij_ne_zero (fun t _ _ => t - d a) ?_ ?_ ?_ ?_
  · intro t ht hne
    have hle : d a ≤ t := by
      by_contra hlt
      exact hne (by simp [projVec, hlt])
    simp only [projVec, if_pos hle, GradedRing.proj_apply] at hne
    rw [DFinsupp.mem_support_iff]
    intro h0
    apply hne
    rw [h0]
    rfl
  · intro t₁ _ hne₁ t₂ _ hne₂ heq
    have hle₁ : d a ≤ t₁ := by
      by_contra hlt
      exact hne₁ (by simp [projVec, hlt])
    have hle₂ : d a ≤ t₂ := by
      by_contra hlt
      exact hne₂ (by simp [projVec, hlt])
    omega
  · intro k hk hne
    have hmem : k + d a ∈ s := by
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
    have hlt : k + d a < s.sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)
    refine ⟨k + d a, Finset.mem_range.mpr hlt, ?_, by omega⟩
    have hle : d a ≤ k + d a := by omega
    simpa [projVec, if_pos hle] using hne
  · intro t _ hne
    have hle : d a ≤ t := by
      by_contra hlt
      exact hne (by simp [projVec, hlt])
    simp [projVec, if_pos hle]

private def IsGradedMat {m₁ m₂ : ℕ} (d₁ : Fin m₁ → ℕ) (d₂ : Fin m₂ → ℕ)
    (M : Fin m₁ → Fin m₂ → S) : Prop :=
  ∀ a : Fin m₁, IsHomogVec G d₂ (d₁ a) (M a)

private lemma projVec_matMap {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M) (t : ℕ) (v : Fin m₁ → S) :
    projVec G d₂ t (matMap M v) = matMap M (projVec G d₁ t v) := by
  funext b
  by_cases htb : d₂ b ≤ t
  · simp only [projVec, if_pos htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : d₂ b ≤ d₁ a
    · have hmem : M a b ∈ G (d₁ a - d₂ b) := (hM a b).1 hab
      by_cases hta : d₁ a ≤ t
      · rw [if_pos hta, GradedRing.proj_apply, GradedRing.proj_apply]
        have hle : d₁ a - d₂ b ≤ t - d₂ b := by omega
        rw [DirectSum.coe_decompose_mul_of_right_mem_of_le G hmem hle]
        have hsub : t - d₂ b - (d₁ a - d₂ b) = t - d₁ a := by omega
        rw [hsub]
      · rw [if_neg hta, zero_mul, GradedRing.proj_apply]
        have hnot : ¬ (d₁ a - d₂ b ≤ t - d₂ b) := by omega
        exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le G hmem hnot
    · have h0 : M a b = 0 := (hM a b).2 (Nat.lt_of_not_ge hab)
      simp [h0]
  · simp only [projVec, if_neg htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hta : d₁ a ≤ t
    · have h0 : M a b = 0 := (hM a b).2 (by omega)
      simp [h0]
    · simp [hta]

private lemma exists_graded_cover [IsNoetherianRing S] {m : ℕ} (d : Fin m → ℕ)
    (N : Submodule S (Fin m → S)) (hN : ∀ v ∈ N, ∀ t : ℕ, projVec G d t v ∈ N) :
    ∃ (m' : ℕ) (d' : Fin m' → ℕ) (M : Fin m' → Fin m → S),
      IsGradedMat G d' d M ∧ LinearMap.range (matMap M) = N := by
  classical
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨s, hs⟩ := hfg
  have hchoice : ∀ x : s, ∃ K : ℕ, (x : Fin m → S) = ∑ t ∈ Finset.range K, projVec G d t x :=
    fun x => exists_sum_projVec G d x.1
  choose K hK using hchoice
  let ι := Σ x : s, Fin (K x)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d' : Fin (Fintype.card ι) → ℕ := fun i => (e.symm i).2.1
  let M : Fin (Fintype.card ι) → Fin m → S := fun i => projVec G d (e.symm i).2.1 (e.symm i).1.1
  refine ⟨Fintype.card ι, d', M, fun i => isHomogVec_projVec G d (e.symm i).2.1 (e.symm i).1.1, ?_⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : matMap M v = ∑ i, v i • M i := by
      funext b
      simp [matMap, Finset.sum_apply]
    rw [hv]
    refine N.sum_mem fun i _ => N.smul_mem (v i) ?_
    have hmem : (e.symm i).1.1 ∈ N := by
      rw [← hs]
      exact Submodule.subset_span (e.symm i).1.2
    exact hN _ hmem _
  · rw [← hs, Submodule.span_le]
    intro x hx
    change x ∈ LinearMap.range (matMap M)
    have hxeq : x = ∑ t ∈ Finset.range (K ⟨x, hx⟩), projVec G d t x := hK ⟨x, hx⟩
    rw [hxeq]
    refine (LinearMap.range (matMap M)).sum_mem fun t ht => ?_
    let idx : Fin (Fintype.card ι) := e ⟨⟨x, hx⟩, ⟨t, Finset.mem_range.mp ht⟩⟩
    refine ⟨Pi.single idx 1, ?_⟩
    funext b
    rw [matMap_single]
    have hidx : e.symm idx = ⟨⟨x, hx⟩, ⟨t, Finset.mem_range.mp ht⟩⟩ := e.symm_apply_apply _
    exact congrArg (fun u : ι => projVec G d u.2.1 u.1.1 b) hidx

end GradedMatrices

section CompletedExact

open PowerSeries

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def slice {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → completion G) : Fin m → S :=
  fun a => if d a ≤ t then coeff (t - d a) (v a : PowerSeries S) else 0

private lemma isHomogVec_slice {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → completion G) :
    IsHomogVec G d t (slice G d t v) := by
  intro a
  constructor
  · intro hle
    simp only [slice, if_pos hle]
    exact (v a).2 (t - d a)
  · intro hlt
    simp only [slice, if_neg (Nat.not_le.mpr hlt)]

private lemma slice_eq_iff {m : ℕ} (d : Fin m → ℕ) (u v : Fin m → completion G) :
    (∀ t : ℕ, slice G d t u = slice G d t v) ↔ u = v := by
  constructor
  · intro h
    funext a
    apply Subtype.ext
    apply PowerSeries.ext
    intro k
    have htk := congrFun (h (k + d a)) a
    have hle : d a ≤ k + d a := by omega
    simpa [slice, if_pos hle] using htk
  · rintro rfl _
    rfl

private lemma slice_matMap {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M) (t : ℕ)
    (v : Fin m₁ → completion G) :
    slice G d₂ t (matMap (fun a b => includeRing G (M a b)) v) = matMap M (slice G d₁ t v) := by
  funext b
  by_cases htb : d₂ b ≤ t
  · simp only [slice, if_pos htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    change coeff (t - d₂ b) (((∑ a, v a * includeRing G (M a b)) : completion G) : PowerSeries S) = _
    rw [← Subring.coe_subtype, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul]
    by_cases hab : d₂ b ≤ d₁ a
    · have hmem : M a b ∈ G (d₁ a - d₂ b) := (hM a b).1 hab
      rw [includeRing_of_mem G hmem, coeff_mul_monomial]
      by_cases hta : d₁ a ≤ t
      · rw [if_pos (by omega : d₁ a - d₂ b ≤ t - d₂ b), if_pos hta]
        have hsub : t - d₂ b - (d₁ a - d₂ b) = t - d₁ a := by omega
        rw [hsub]
      · rw [if_neg (by omega : ¬ (d₁ a - d₂ b ≤ t - d₂ b)), if_neg hta, zero_mul]
    · have h0 : M a b = 0 := (hM a b).2 (Nat.lt_of_not_ge hab)
      simp [h0]
  · simp only [slice, if_neg htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hta : d₁ a ≤ t
    · have h0 : M a b = 0 := (hM a b).2 (by omega)
      simp [h0]
    · simp [hta]

private lemma completed_exact {m₂ m₁ m₀ : ℕ}
    {d₂ : Fin m₂ → ℕ} {d₁ : Fin m₁ → ℕ} {d₀ : Fin m₀ → ℕ}
    {M₂ : Fin m₂ → Fin m₁ → S} {M₁ : Fin m₁ → Fin m₀ → S}
    (hM₂ : IsGradedMat G d₂ d₁ M₂) (hM₁ : IsGradedMat G d₁ d₀ M₁)
    (hex : LinearMap.range (matMap M₂) = LinearMap.ker (matMap M₁)) :
    LinearMap.range (matMap (fun a b => includeRing G (M₂ a b))) =
      LinearMap.ker (matMap (fun a b => includeRing G (M₁ a b))) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    rw [← slice_eq_iff G d₀]
    intro t
    rw [slice_matMap G hM₁, slice_matMap G hM₂]
    have hmem : matMap M₂ (slice G d₂ t u) ∈ LinearMap.ker (matMap M₁) := by
      rw [← hex]
      exact ⟨slice G d₂ t u, rfl⟩
    rw [LinearMap.mem_ker.mp hmem]
    funext c
    simp [slice]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hstep : ∀ t : ℕ, ∃ u : Fin m₂ → S, IsHomogVec G d₂ t u ∧ matMap M₂ u = slice G d₁ t v := by
      intro t
      have hker : slice G d₁ t v ∈ LinearMap.ker (matMap M₁) := by
        rw [LinearMap.mem_ker, ← slice_matMap G hM₁, hv]
        funext c
        simp [slice]
      rw [← hex] at hker
      obtain ⟨w, hw⟩ := hker
      refine ⟨projVec G d₂ t w, isHomogVec_projVec G d₂ t w, ?_⟩
      rw [← projVec_matMap G hM₂, hw]
      exact projVec_of_isHomogVec G d₁ t (isHomogVec_slice G d₁ t v)
    choose u hu_hom hu_eq using hstep
    let U : Fin m₂ → completion G := fun a =>
      ⟨PowerSeries.mk (fun k => u (k + d₂ a) a), fun k => by
        rw [coeff_mk]
        have hle : d₂ a ≤ k + d₂ a := by omega
        simpa using (hu_hom (k + d₂ a) a).1 hle⟩
    refine ⟨U, ?_⟩
    rw [← slice_eq_iff G d₁]
    intro t
    rw [slice_matMap G hM₂]
    have hU : slice G d₂ t U = u t := by
      funext a
      by_cases hle : d₂ a ≤ t
      · simp only [slice, if_pos hle, U, coeff_mk]
        have hadd : t - d₂ a + d₂ a = t := by omega
        rw [hadd]
      · simp only [slice, if_neg hle]
        exact ((hu_hom t a).2 (Nat.lt_of_not_ge hle)).symm
    rw [hU, hu_eq t]

end CompletedExact

section SplittingAndShift

private lemma projective_fin_fun (R : Type) [Ring R] (m : ℕ) :
    Projective (ModuleCat.of R (Fin m → R)) :=
  ModuleCat.projective_of_free (Pi.basisFun R (Fin m))

private lemma projective_iff_exists_endo {R : Type} [Ring R] {m₁ m₂ : ℕ} {Q : Type}
    [AddCommGroup Q] [Module R Q]
    (p : (Fin m₁ → R) →ₗ[R] Q) (hp : Function.Surjective p)
    (g : (Fin m₂ → R) →ₗ[R] (Fin m₁ → R)) (hker : LinearMap.range g = LinearMap.ker p) :
    Projective (ModuleCat.of R Q) ↔
      ∃ e : (Fin m₁ → R) →ₗ[R] (Fin m₁ → R), e.comp g = 0 ∧ p.comp e = p := by
  constructor
  · intro hP
    have hModP : Module.Projective R Q := (IsProjective.iff_projective Q).mpr hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    refine ⟨s.comp p, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      have hx : g x ∈ LinearMap.ker p := by
        rw [← hker]
        exact ⟨x, rfl⟩
      simp [LinearMap.mem_ker.mp hx]
    · apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun hs (p x)
  · rintro ⟨e, heg, hpe⟩
    have hle : LinearMap.ker p ≤ LinearMap.ker e := by
      rw [← hker]
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun heg x
    let s : Q →ₗ[R] (Fin m₁ → R) :=
      (Submodule.liftQ (LinearMap.ker p) e hle).comp
        (p.quotKerEquivOfSurjective hp).symm.toLinearMap
    have hps : p.comp s = LinearMap.id := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := hp y
      change p (Submodule.liftQ (LinearMap.ker p) e hle
        ((p.quotKerEquivOfSurjective hp).symm (p x))) = p x
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
      exact LinearMap.congr_fun hpe x
    have hret : Retract (ModuleCat.of R Q) (ModuleCat.of R (Fin m₁ → R)) :=
      { i := ModuleCat.ofHom s
        r := ModuleCat.ofHom p
        retract := ModuleCat.hom_ext hps }
    have : Projective (ModuleCat.of R (Fin m₁ → R)) := projective_fin_fun R m₁
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mpr (hret.hasProjectiveDimensionLT 1)

private lemma dim_shift_chain {R : Type} [Ring R] (m : ℕ → ℕ)
    (f : ∀ k, (Fin (m (k + 1)) → R) →ₗ[R] (Fin (m k) → R))
    (hex : ∀ k, LinearMap.range (f (k + 1)) = LinearMap.ker (f k)) :
    ∀ (b a c : ℕ), a + b = c →
      (HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f a))) b ↔
        HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f c))) 0)
  | 0, a, c, h => by
    have hac : a = c := by omega
    subst hac
    exact Iff.rfl
  | b + 1, a, c, h => by
    let p := (f a).rangeRestrict
    have hp : Function.Surjective p := LinearMap.surjective_rangeRestrict (f a)
    have hP : Projective (ModuleCat.of R (Fin (m (a + 1)) → R)) := projective_fin_fun R (m (a + 1))
    have hshift := (LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₃_iff b hP
    have hkerEq : LinearMap.ker p = LinearMap.range (f (a + 1)) := by
      rw [LinearMap.ker_rangeRestrict, hex a]
    let eqv : (LinearMap.ker p) ≃ₗ[R] (LinearMap.range (f (a + 1))) :=
      LinearEquiv.ofEq _ _ hkerEq
    have hiso : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) b ↔
        HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f (a + 1)))) b :=
      ⟨fun _ => hasProjectiveDimensionLT_of_iso eqv.toModuleIso (b + 1),
       fun _ => hasProjectiveDimensionLT_of_iso eqv.symm.toModuleIso (b + 1)⟩
    have hIH := dim_shift_chain m f hex b (a + 1) c (by omega)
    exact (hshift.trans hiso).trans hIH

private def quotMap (R : Type) [Ring R] (I : Submodule R R) :
    (Fin 1 → R) →ₗ[R] (R ⧸ I) :=
  (Submodule.mkQ I).comp (LinearMap.proj (0 : Fin 1))

private lemma quotMap_surjective (R : Type) [Ring R] (I : Submodule R R) :
    Function.Surjective (quotMap R I) := by
  intro y
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I y
  exact ⟨fun _ => r, rfl⟩

private lemma mem_ker_quotMap (R : Type) [Ring R] (I : Submodule R R) (v : Fin 1 → R) :
    v ∈ LinearMap.ker (quotMap R I) ↔ v 0 ∈ I := by
  change Submodule.Quotient.mk (v 0) = (0 : R ⧸ I) ↔ v 0 ∈ I
  exact Submodule.Quotient.mk_eq_zero I

private lemma hasProjectiveDimensionLE_quot_succ_iff {R : Type} [Ring R] (I : Submodule R R)
    (m : ℕ → ℕ) (hm0 : m 0 = 1)
    (f : ∀ k, (Fin (m (k + 1)) → R) →ₗ[R] (Fin (m k) → R))
    (h0 : LinearMap.range (f 0) = LinearMap.ker ((quotMap R I).comp
      (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).toLinearMap))
    (hex : ∀ k, LinearMap.range (f (k + 1)) = LinearMap.ker (f k)) (b : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (b + 1) ↔
      ∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
        e.comp (f (b + 1)) = 0 ∧ (f b).comp e = f b := by
  let q : (Fin (m 0) → R) →ₗ[R] (R ⧸ I) :=
    (quotMap R I).comp (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).toLinearMap
  have hq : Function.Surjective q :=
    (quotMap_surjective R I).comp (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).surjective
  have hP0 : Projective (ModuleCat.of R (Fin (m 0) → R)) := projective_fin_fun R (m 0)
  have hshift := (LinearMap.shortExact_shortComplexKer hq).hasProjectiveDimensionLT_X₃_iff b hP0
  let eqv0 : (LinearMap.ker q) ≃ₗ[R] (LinearMap.range (f 0)) :=
    LinearEquiv.ofEq _ _ h0.symm
  have hiso0 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker q)) b ↔
      HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f 0))) b :=
    ⟨fun _ => hasProjectiveDimensionLT_of_iso eqv0.toModuleIso (b + 1),
     fun _ => hasProjectiveDimensionLT_of_iso eqv0.symm.toModuleIso (b + 1)⟩
  have hchain := dim_shift_chain m f hex b 0 b (Nat.zero_add b)
  have hsplit := projective_iff_exists_endo (f b).rangeRestrict
    (LinearMap.surjective_rangeRestrict (f b)) (f (b + 1))
    (by rw [LinearMap.ker_rangeRestrict, hex b])
  have hcond : (∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
      e.comp (f (b + 1)) = 0 ∧ (f b).rangeRestrict.comp e = (f b).rangeRestrict) ↔
      (∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
      e.comp (f (b + 1)) = 0 ∧ (f b).comp e = f b) := by
    constructor
    · rintro ⟨e, h1, h2⟩
      refine ⟨e, h1, ?_⟩
      apply LinearMap.ext
      intro v
      funext c
      exact congrArg (fun y : LinearMap.range (f b) => y.1 c) (LinearMap.congr_fun h2 v)
    · rintro ⟨e, h1, h2⟩
      refine ⟨e, h1, ?_⟩
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact LinearMap.congr_fun h2 v
  exact ((hshift.trans hiso0).trans hchain).trans
    ((projective_iff_hasProjectiveDimensionLE_zero _).symm.trans (hsplit.trans hcond))

end SplittingAndShift

section MatrixExtraction

open PowerSeries

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def extractMat {m : ℕ} (d : Fin m → ℕ) (E : Fin m → Fin m → completion G) :
    Fin m → Fin m → S :=
  fun a b => if d b ≤ d a then coeff (d a - d b) (E a b : PowerSeries S) else 0

private lemma mul_extractMat {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M)
    (E : Fin m₂ → Fin m₂ → completion G)
    (hzero : ∀ c b, (∑ a, includeRing G (M c a) * E a b) = 0) :
    ∀ c b, (∑ a, M c a * extractMat G d₂ E a b) = 0 := by
  intro c b
  by_cases hcb : d₂ b ≤ d₁ c
  · have hc0 : coeff (d₁ c - d₂ b)
        (((∑ a, includeRing G (M c a) * E a b) : completion G) : PowerSeries S) = 0 := by
      rw [hzero c b]
      simp
    rw [← Subring.coe_subtype, map_sum, map_sum] at hc0
    rw [← hc0]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul, extractMat]
    by_cases hca : d₂ a ≤ d₁ c
    · have hmem : M c a ∈ G (d₁ c - d₂ a) := (hM c a).1 hca
      rw [includeRing_of_mem G hmem, coeff_monomial_mul]
      by_cases hab : d₂ b ≤ d₂ a
      · rw [if_pos hab, if_pos (by omega : d₁ c - d₂ a ≤ d₁ c - d₂ b)]
        have hsub : d₁ c - d₂ b - (d₁ c - d₂ a) = d₂ a - d₂ b := by omega
        rw [hsub]
      · rw [if_neg hab, if_neg (by omega : ¬ (d₁ c - d₂ a ≤ d₁ c - d₂ b)), mul_zero]
    · have h0 : M c a = 0 := (hM c a).2 (Nat.lt_of_not_ge hca)
      simp [h0]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hca : d₂ a ≤ d₁ c
    · have hab : ¬ (d₂ b ≤ d₂ a) := by omega
      simp [extractMat, hab]
    · have h0 : M c a = 0 := (hM c a).2 (Nat.lt_of_not_ge hca)
      simp [h0]

private lemma extractMat_mul {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M)
    (E : Fin m₁ → Fin m₁ → completion G)
    (heq : ∀ a c, (∑ b, E a b * includeRing G (M b c)) = includeRing G (M a c)) :
    ∀ a c, (∑ b, extractMat G d₁ E a b * M b c) = M a c := by
  intro a c
  by_cases hac : d₂ c ≤ d₁ a
  · have hmemA : M a c ∈ G (d₁ a - d₂ c) := (hM a c).1 hac
    have hce : coeff (d₁ a - d₂ c)
        (((∑ b, E a b * includeRing G (M b c)) : completion G) : PowerSeries S) = M a c := by
      rw [heq a c, includeRing_of_mem G hmemA, coeff_monomial_same]
    rw [← Subring.coe_subtype, map_sum, map_sum] at hce
    rw [← hce]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul, extractMat]
    by_cases hbc : d₂ c ≤ d₁ b
    · have hmemB : M b c ∈ G (d₁ b - d₂ c) := (hM b c).1 hbc
      rw [includeRing_of_mem G hmemB, coeff_mul_monomial]
      by_cases hab : d₁ b ≤ d₁ a
      · rw [if_pos hab, if_pos (by omega : d₁ b - d₂ c ≤ d₁ a - d₂ c)]
        have hsub : d₁ a - d₂ c - (d₁ b - d₂ c) = d₁ a - d₁ b := by omega
        rw [hsub]
      · rw [if_neg hab, if_neg (by omega : ¬ (d₁ b - d₂ c ≤ d₁ a - d₂ c)), zero_mul]
    · have h0 : M b c = 0 := (hM b c).2 (Nat.lt_of_not_ge hbc)
      simp [h0]
  · have h0A : M a c = 0 := (hM a c).2 (Nat.lt_of_not_ge hac)
    rw [h0A]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : d₁ b ≤ d₁ a
    · have h0B : M b c = 0 := (hM b c).2 (by omega)
      simp [h0B]
    · simp [extractMat, hab]

end MatrixExtraction

section LeftDescent

open PowerSeries

private structure GradedStep (S : Type) [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G] where
  m : ℕ
  d : Fin m → ℕ
  N : Submodule S (Fin m → S)
  hN : ∀ v ∈ N, ∀ t : ℕ, projVec G d t v ∈ N

private lemma left_descent (S : Type) [Ring S] [IsNoetherianRing S]
    (G : ℕ → AddSubgroup S) [GradedRing G] (n : ℕ)
    (hC : ∀ K : Submodule (completion G) (completion G),
      HasProjectiveDimensionLE (ModuleCat.of (completion G) (completion G ⧸ K)) n)
    (J : Submodule S S) (hJ : ∀ x ∈ J, ∀ i : ℕ, GradedRing.proj G i x ∈ J) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ J)) n := by
  let step0 : GradedStep S G :=
    { m := 1
      d := fun _ => 0
      N := LinearMap.ker (quotMap S J)
      hN := fun v hv t => by
        rw [mem_ker_quotMap] at hv ⊢
        simpa [projVec] using hJ (v 0) hv t }
  have hnext : ∀ st : GradedStep S G,
      ∃ (m' : ℕ) (d' : Fin m' → ℕ) (M : Fin m' → Fin st.m → S),
        IsGradedMat G d' st.d M ∧ LinearMap.range (matMap M) = st.N :=
    fun st => exists_graded_cover G st.d st.N st.hN
  let nextM (st : GradedStep S G) : ℕ := (hnext st).choose
  let nextD (st : GradedStep S G) : Fin (nextM st) → ℕ := (hnext st).choose_spec.choose
  let nextMat (st : GradedStep S G) : Fin (nextM st) → Fin st.m → S :=
    (hnext st).choose_spec.choose_spec.choose
  have hnextGraded (st : GradedStep S G) : IsGradedMat G (nextD st) st.d (nextMat st) :=
    (hnext st).choose_spec.choose_spec.choose_spec.1
  have hnextRange (st : GradedStep S G) : LinearMap.range (matMap (nextMat st)) = st.N :=
    (hnext st).choose_spec.choose_spec.choose_spec.2
  let advance (st : GradedStep S G) : GradedStep S G :=
    { m := nextM st
      d := nextD st
      N := LinearMap.ker (matMap (nextMat st))
      hN := fun v hv t => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← projVec_matMap G (hnextGraded st), hv]
        funext b
        simp [projVec] }
  let step : ℕ → GradedStep S G := fun k => Nat.rec step0 (fun _ st => advance st) k
  let m : ℕ → ℕ := fun k => (step k).m
  let d : ∀ k, Fin (m k) → ℕ := fun k => (step k).d
  let M : ∀ k, Fin (m (k + 1)) → Fin (m k) → S := fun k => nextMat (step k)
  have hM_graded : ∀ k, IsGradedMat G (d (k + 1)) (d k) (M k) := fun k => hnextGraded (step k)
  have hM_range0 : LinearMap.range (matMap (M 0)) = LinearMap.ker (quotMap S J) := hnextRange step0
  have hM_exact : ∀ k, LinearMap.range (matMap (M (k + 1))) = LinearMap.ker (matMap (M k)) :=
    fun k => hnextRange (advance (step k))
  let C := completion G
  let Mhat : ∀ k, Fin (m (k + 1)) → Fin (m k) → C :=
    fun k a b => includeRing G (M k a b)
  let K : Submodule C C :=
    LinearMap.range ((LinearMap.proj (0 : Fin 1)).comp (matMap (Mhat 0)))
  have hK_ker : LinearMap.range (matMap (Mhat 0)) = LinearMap.ker (quotMap C K) := by
    ext v
    rw [mem_ker_quotMap]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrFun hw 0⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      funext i
      fin_cases i
      exact hw
  have hMhat_exact : ∀ k, LinearMap.range (matMap (Mhat (k + 1))) =
      LinearMap.ker (matMap (Mhat k)) :=
    fun k => completed_exact G (hM_graded (k + 1)) (hM_graded k) (hM_exact k)
  cases n with
  | zero =>
    have hPhat : Projective (ModuleCat.of C (C ⧸ K)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr (hC K)
    obtain ⟨ehat, hehat0, hehatq⟩ :=
      (projective_iff_exists_endo (quotMap C K) (quotMap_surjective C K)
        (matMap (Mhat 0)) hK_ker).mp hPhat
    let uhat : C := ehat (Pi.single 0 1) 0
    let u : S := coeff 0 (uhat : PowerSeries S)
    have hu_ann : ∀ a : Fin (m 1), M 0 a 0 * u = 0 := by
      intro a
      have heq : ehat = matMap (fun i j => ehat (Pi.single i 1) j) := linearMap_eq_matMap ehat
      have h0 : matMap (fun a' c => ∑ b : Fin 1, Mhat 0 a' b * ehat (Pi.single b 1) c) = 0 := by
        rw [← matMap_comp, ← heq]
        exact hehat0
      have h1 : includeRing G (M 0 a 0) * uhat = 0 := by
        have := (matMap_eq_zero_iff _).mp h0 a 0
        simpa [Mhat, uhat] using this
      have hmem : M 0 a 0 ∈ G (d 1 a) := by
        simpa [d, step, step0] using (hM_graded 0 a 0).1 (Nat.zero_le _)
      have hcoeff : coeff (d 1 a)
          (((includeRing G (M 0 a 0) * uhat) : C) : PowerSeries S) = 0 := by
        rw [h1]; simp
      rw [Subring.coe_mul, includeRing_of_mem G hmem, coeff_monomial_mul,
        if_pos le_rfl, Nat.sub_self] at hcoeff
      exact hcoeff
    have hu_one : 1 - u ∈ J := by
      have hq1 : Submodule.Quotient.mk (p := K) uhat = Submodule.Quotient.mk (p := K) (1 : C) := by
        simpa [quotMap, uhat] using LinearMap.congr_fun hehatq (Pi.single (0 : Fin 1) (1 : C))
      have hsub : 1 - uhat ∈ K := (Submodule.Quotient.eq K).mp hq1.symm
      obtain ⟨w, hw⟩ := hsub
      have hsl := congrFun (slice_matMap G (hM_graded 0) 0 w) 0
      have h0d : d 0 0 = 0 := rfl
      have hval : slice G (d 0) 0 (matMap (Mhat 0) w) 0 = 1 - u := by
        simp only [slice, h0d, if_pos le_rfl, Nat.sub_zero]
        have hw' : matMap (Mhat 0) w 0 = 1 - uhat := hw
        rw [hw']
        change coeff 0 ((1 : PowerSeries S) - (uhat : PowerSeries S)) = 1 - u
        rw [map_sub, coeff_zero_one]
      rw [hval] at hsl
      have hmem : matMap (M 0) (slice G (d (0 + 1)) 0 w) ∈ LinearMap.ker (quotMap S J) := by
        rw [← hM_range0]
        exact ⟨slice G (d (0 + 1)) 0 w, rfl⟩
      rw [mem_ker_quotMap, ← hsl] at hmem
      exact hmem
    let e : (Fin 1 → S) →ₗ[S] (Fin 1 → S) := matMap (fun _ _ => u)
    have hP : Projective (ModuleCat.of S (S ⧸ J)) := by
      refine (projective_iff_exists_endo (quotMap S J) (quotMap_surjective S J)
        (matMap (M 0)) hM_range0).mpr ⟨e, ?_, ?_⟩
      · rw [matMap_comp, matMap_eq_zero_iff]
        intro a b
        fin_cases b
        simpa using hu_ann a
      · apply LinearMap.ext
        intro v
        change Submodule.Quotient.mk (p := J) (∑ a : Fin 1, v a * u) =
          Submodule.Quotient.mk (p := J) (v 0)
        simp only [Fin.sum_univ_one]
        rw [Submodule.Quotient.eq]
        have hsub : v 0 * u - v 0 = -(v 0 * (1 - u)) := by
          rw [mul_sub, mul_one, neg_sub]
        rw [hsub]
        exact J.neg_mem (J.smul_mem (v 0) hu_one)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hP
  | succ b =>
    have h0C : LinearMap.range (matMap (Mhat 0)) = LinearMap.ker ((quotMap C K).comp
        (LinearEquiv.funCongrLeft C C (finCongr (rfl : m 0 = 1).symm)).toLinearMap) := by
      simpa using hK_ker
    have h0S : LinearMap.range (matMap (M 0)) = LinearMap.ker ((quotMap S J).comp
        (LinearEquiv.funCongrLeft S S (finCongr (rfl : m 0 = 1).symm)).toLinearMap) := by
      simpa using hM_range0
    obtain ⟨ehat, hehat1, hehat2⟩ :=
      (hasProjectiveDimensionLE_quot_succ_iff K m rfl (fun k => matMap (Mhat k))
        h0C hMhat_exact b).mp (hC K)
    let Ehat : Fin (m (b + 1)) → Fin (m (b + 1)) → C := fun a c => ehat (Pi.single a 1) c
    have hehat_eq : ehat = matMap Ehat := linearMap_eq_matMap ehat
    rw [hehat_eq, matMap_comp, matMap_eq_zero_iff] at hehat1
    rw [hehat_eq, matMap_comp, matMap_eq_iff] at hehat2
    have hzero : ∀ c a', (∑ a, includeRing G (M (b + 1) c a) * Ehat a a') = 0 := hehat1
    have hfix : ∀ a c, (∑ a', Ehat a a' * includeRing G (M b a' c)) = includeRing G (M b a c) :=
      fun a c => congrFun (congrFun hehat2 a) c
    let E : Fin (m (b + 1)) → Fin (m (b + 1)) → S := extractMat G (d (b + 1)) Ehat
    have hE1 : (matMap E).comp (matMap (M (b + 1))) = 0 := by
      rw [matMap_comp, matMap_eq_zero_iff]
      exact mul_extractMat G (hM_graded (b + 1)) Ehat hzero
    have hE2 : (matMap (M b)).comp (matMap E) = matMap (M b) := by
      rw [matMap_comp, matMap_eq_iff]
      funext a c
      exact extractMat_mul G (hM_graded b) Ehat hfix a c
    exact (hasProjectiveDimensionLE_quot_succ_iff J m rfl (fun k => matMap (M k))
      h0S hM_exact b).mpr ⟨matMap E, hE1, hE2⟩

end LeftDescent

end

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro R _ _ A _ n B hB hK J hJ
  have hBeq : B = completion A := Subring.ext hB
  subst hBeq
  let e : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ := oppositeCompletionEquiv A
  have hC : ∀ K : Submodule (completion (oppositeGrade A)) (completion (oppositeGrade A)),
      CategoryTheory.HasProjectiveDimensionLE
        (ModuleCat.of (completion (oppositeGrade A)) (completion (oppositeGrade A) ⧸ K)) n :=
    fun K => hasProjectiveDimensionLE_quotient_of_ringEquiv e n
      (fun K' => (projDim_le_iff _ _ n).mp (hK K')) K
  have hJ' : ∀ x ∈ J, ∀ i : ℕ, GradedRing.proj (oppositeGrade A) i x ∈ J := by
    intro x hx i
    have hx' := hJ x hx i
    have hproj := proj_oppositeGrade A i x.unop
    rw [MulOpposite.op_unop] at hproj
    rw [hproj]
    exact hx'
  exact (projDim_le_iff Rᵐᵒᵖ _ n).mpr (left_descent Rᵐᵒᵖ (oppositeGrade A) n hC J hJ')
