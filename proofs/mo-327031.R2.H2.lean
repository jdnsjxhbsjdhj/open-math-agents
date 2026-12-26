import OMAReductions.R_mo_327031_R2

section MO327031H2

open CategoryTheory

private abbrev GlobalDimLE (R : Type) [CommRing R] (d : ℕ) : Prop :=
  ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M d

private lemma globalDimLE_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) {d : ℕ} (h : GlobalDimLE R d) : GlobalDimLE S d := by
  intro M
  let _ : Module R M := Module.compHom M e.toRingHom
  have _ : HasProjectiveDimensionLE (ModuleCat.of R M) d := h (ModuleCat.of R M)
  have _ : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    ⟨by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩
  have _ : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    ⟨by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩
  let f : ModuleCat.of R M ≃ₛₗ[RingHomClass.toRingHom e] M :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e f d

private lemma baer_quotient_of_pid {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {Q : Type} [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) (N : Submodule R Q) :
    Module.Baer R (Q ⧸ N) := by
  intro I g
  have hI : I.IsPrincipal := IsPrincipalIdealRing.principal I
  obtain ⟨a, ha⟩ := hI.principal
  by_cases ha0 : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [ha, ha0] at hx
      simpa using hx
    subst hx0
    change (0 : Q ⧸ N) = g 0
    exact (map_zero g).symm
  · obtain ⟨q, hq⟩ := Submodule.mkQ_surjective N
      (g ⟨a, by rw [ha]; exact Submodule.subset_span (Set.mem_singleton a)⟩)
    have hdiv : ∀ x ∈ I, ∃ r : R, r * a = x := by
      intro x hx
      rw [ha] at hx
      exact Ideal.mem_span_singleton'.mp hx
    let hfun : I → Q := fun x => (hdiv x.1 x.2).choose • q
    have hspec : ∀ (x : I) (r : R), r * a = x.1 → hfun x = r • q := by
      intro x r hr
      have hc : (hdiv x.1 x.2).choose * a = x.1 := (hdiv x.1 x.2).choose_spec
      have : (hdiv x.1 x.2).choose = r := mul_right_cancel₀ ha0 (hc.trans hr.symm)
      simp [hfun, this]
    let hlin : I →ₗ[R] Q :=
      { toFun := hfun
        map_add' := by
          intro x y
          obtain ⟨r1, hr1⟩ := hdiv x.1 x.2
          obtain ⟨r2, hr2⟩ := hdiv y.1 y.2
          rw [hspec x r1 hr1, hspec y r2 hr2, hspec (x + y) (r1 + r2) (by
            change (r1 + r2) * a = x.1 + y.1; rw [add_mul, hr1, hr2]), add_smul]
        map_smul' := by
          intro c x
          obtain ⟨r, hr⟩ := hdiv x.1 x.2
          rw [hspec x r hr, hspec (c • x) (c * r) (by
            change (c * r) * a = c * x.1; rw [mul_assoc, hr]), mul_smul]
          rfl }
    obtain ⟨h', hh'⟩ := hQ I hlin
    refine ⟨N.mkQ.comp h', fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := hdiv x hx
    change N.mkQ (h' x) = g ⟨x, hx⟩
    rw [hh' x hx]
    change N.mkQ (hfun ⟨x, hx⟩) = g ⟨x, hx⟩
    rw [hspec ⟨x, hx⟩ r hr, map_smul, hq]
    have hxeq : (⟨x, hx⟩ : I) =
        r • ⟨a, by rw [ha]; exact Submodule.subset_span (Set.mem_singleton a)⟩ := by
      apply Subtype.ext
      change x = r * a
      exact hr.symm
    rw [hxeq, map_smul]

private lemma globalDimLE_int : GlobalDimLE ℤ 1 := by
  intro X
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro i hi Y e
  have hY : HasInjectiveDimensionLT Y 2 := by
    let ⟨p⟩ := EnoughInjectives.presentation Y
    let S : ShortComplex (ModuleCat.{0} ℤ) :=
      ShortComplex.mk p.f (Limits.cokernel.π p.f) (Limits.cokernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
    let eQ := ModuleCat.cokernelIsoRangeQuotient p.f
    have hI2 : Module.Injective ℤ p.J :=
      (Module.injective_iff_injective_object ℤ p.J).mpr p.injective
    have hB2 : Module.Baer ℤ p.J := Module.Baer.of_injective hI2
    have hB3' : @Module.Baer ℤ _ (p.J ⧸ p.f.hom.range) _ (Submodule.Quotient.module _) :=
      baer_quotient_of_pid hB2 p.f.hom.range
    have hI3' : @Module.Injective ℤ _ (p.J ⧸ p.f.hom.range) _ (Submodule.Quotient.module _) :=
      @Module.Baer.injective ℤ _ (p.J ⧸ p.f.hom.range) _ (Submodule.Quotient.module _) hB3'
    have hIQ : Injective (@ModuleCat.of ℤ _ (p.J ⧸ p.f.hom.range) _ (Submodule.Quotient.module _)) :=
      @Module.injective_object_of_injective_module ℤ (p.J ⧸ p.f.hom.range) _ _
        (Submodule.Quotient.module _) hI3'
    have hltQ : HasInjectiveDimensionLT
        (@ModuleCat.of ℤ _ (p.J ⧸ p.f.hom.range) _ (Submodule.Quotient.module _)) 1 :=
      injective_iff_hasInjectiveDimensionLT_one.mp hIQ
    have hlt3 : HasInjectiveDimensionLT S.X₃ 1 :=
      @hasInjectiveDimensionLT_of_iso _ _ _ _ _ eQ.symm 1 hltQ
    have : Injective S.X₂ := p.injective
    have hlt2 : HasInjectiveDimensionLT S.X₂ 2 :=
      hasInjectiveDimensionLT_of_ge S.X₂ 1 2 (by omega)
    exact hS.hasInjectiveDimensionLT_X₁ 1 hlt3 hlt2
  exact Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT e 2 hi

private lemma projective_tensor_poly {R : Type} [CommRing R] {P : Type}
    [AddCommGroup P] [Module R P] [Module.Projective R P] :
    Module.Projective (Polynomial R) (TensorProduct R (Polynomial R) P) := by
  refine Module.Projective.of_lifting_property' ?_
  intro N₁ N₂ _ _ _ _ g h hg
  let _ : Module R N₁ := Module.compHom N₁ (Polynomial.C : R →+* Polynomial R)
  let _ : Module R N₂ := Module.compHom N₂ (Polynomial.C : R →+* Polynomial R)
  have _ : IsScalarTower R (Polynomial R) N₁ :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower R (Polynomial R) N₂ :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let h₀ : P →ₗ[R] N₂ :=
    { toFun := fun p => h ((1 : Polynomial R) ⊗ₜ[R] p)
      map_add' := fun p q => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r p => by
        change h ((1 : Polynomial R) ⊗ₜ[R] (r • p)) = Polynomial.C r • h ((1 : Polynomial R) ⊗ₜ[R] p)
        rw [← TensorProduct.smul_tmul,
          show r • (1 : Polynomial R) = Polynomial.C r * 1 by
            rw [Algebra.smul_def, Polynomial.algebraMap_eq],
          ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul] }
  have hgR : Function.Surjective (g.restrictScalars R) := hg
  obtain ⟨l₀, hl₀⟩ := Module.projective_lifting_property (g.restrictScalars R) h₀ hgR
  let bil : Polynomial R →ₗ[Polynomial R] (P →ₗ[R] N₁) :=
    { toFun := fun f =>
        { toFun := fun p => f • l₀ p
          map_add' := fun p q => by rw [map_add, smul_add]
          map_smul' := fun r p => by
            change f • l₀ (r • p) = Polynomial.C r • (f • l₀ p)
            rw [map_smul]
            change f • (Polynomial.C r • l₀ p) = Polynomial.C r • (f • l₀ p)
            rw [smul_comm] }
      map_add' := fun f₁ f₂ => by ext p; exact add_smul f₁ f₂ (l₀ p)
      map_smul' := fun q f => by ext p; exact mul_smul q f (l₀ p) }
  let l : TensorProduct R (Polynomial R) P →ₗ[Polynomial R] N₁ :=
    TensorProduct.AlgebraTensorModule.lift bil
  refine ⟨l, ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro f p
  change g (f • l₀ p) = h (f ⊗ₜ[R] p)
  rw [map_smul]
  have hgl : g (l₀ p) = h ((1 : Polynomial R) ⊗ₜ[R] p) :=
    LinearMap.congr_fun hl₀ p
  rw [hgl, ← map_smul]
  congr 1
  change (f * 1) ⊗ₜ[R] p = f ⊗ₜ[R] p
  rw [mul_one]

private lemma lTensor_poly_shortExact {R : Type} [CommRing R]
    {K F M : Type} [AddCommGroup K] [Module R K]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (a : K →ₗ[R] F) (b : F →ₗ[R] M)
    (ha : Function.Injective a) (hb : Function.Surjective b) (hex : Function.Exact a b) :
    let a' : TensorProduct R (Polynomial R) K →ₗ[Polynomial R] TensorProduct R (Polynomial R) F :=
      a.baseChange (Polynomial R)
    let b' : TensorProduct R (Polynomial R) F →ₗ[Polynomial R] TensorProduct R (Polynomial R) M :=
      b.baseChange (Polynomial R)
    (ModuleCat.shortComplexOfCompEqZero a' b' (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro f k
      change f ⊗ₜ[R] b (a k) = 0
      rw [hex.apply_apply_eq_zero, TensorProduct.tmul_zero])).ShortExact := by
  intro a' b'
  have ha' : Function.Injective a' :=
    Module.Flat.lTensor_preserves_injective_linearMap a ha
  have hb' : Function.Surjective b' :=
    LinearMap.lTensor_surjective (Polynomial R) hb
  have hex' : Function.Exact a' b' :=
    Module.Flat.lTensor_exact (Polynomial R) hex
  exact ModuleCat.shortComplex_shortExact _ hex' ha' hb'

private lemma hasProjDimLE_baseChange_poly {R : Type} [CommRing R] :
    ∀ (d : ℕ) (M : ModuleCat.{0} R),
      HasProjectiveDimensionLE M d →
      HasProjectiveDimensionLE (ModuleCat.of (Polynomial R) (TensorProduct R (Polynomial R) M)) d := by
  intro d
  induction d with
  | zero =>
    intro M hM
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective] at hM ⊢
    exact @projective_tensor_poly R _ M _ _ hM
  | succ d ih =>
    intro M hM
    let f : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hf : Function.Surjective f := Finsupp.linearCombination_surjective R Function.surjective_id
    have hK : HasProjectiveDimensionLE (ModuleCat.of R ↥f.ker) d :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff d
        (by infer_instance)).mp hM
    have hK' := ih (ModuleCat.of R ↥f.ker) hK
    let a : ↥f.ker →ₗ[R] (M →₀ R) := f.ker.subtype
    have hSE := @lTensor_poly_shortExact R _ ↥f.ker (M →₀ R) ↑M _ _ _ _ _ _ a f
      f.ker.injective_subtype hf
      (by rw [LinearMap.exact_iff]; exact (Submodule.range_subtype f.ker).symm)
    have : Module.Projective (Polynomial R) (TensorProduct R (Polynomial R) (M →₀ R)) :=
      projective_tensor_poly
    have hP : Projective (ModuleCat.of (Polynomial R) (TensorProduct R (Polynomial R) (M →₀ R))) :=
      (IsProjective.iff_projective _).mp inferInstance
    exact (hSE.hasProjectiveDimensionLT_X₃_iff d hP).mpr hK'

private lemma finsetSum_single_apply {M : Type} [AddCommMonoid M]
    (s : Finset ℕ) (f : ℕ → M) (i : ℕ) :
    (∑ j ∈ s, Finsupp.single j (f j)) i = if i ∈ s then f i else 0 := by
  rw [Finsupp.finsetSum_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact (h hi).elim
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro j hj
    exact by simp [Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj) : i ≠ j)]

private lemma polyFinsuppSum_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (p : Polynomial R) (m : M) (i : ℕ) :
    (∑ j ∈ p.support, Finsupp.single j (p.coeff j • m)) i = p.coeff i • m := by
  rw [finsetSum_single_apply]
  by_cases hi : i ∈ p.support
  · rw [if_pos hi]
  · rw [if_neg hi, Polynomial.notMem_support_iff.mp hi, zero_smul]

private lemma ite_mem_support_coeff_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (p : Polynomial R) (m : M) (i : ℕ) :
    (if i ∈ p.support then p.coeff i • m else 0) = p.coeff i • m := by
  by_cases hi : i ∈ p.support
  · rw [if_pos hi]
  · rw [if_neg hi, Polynomial.notMem_support_iff.mp hi, zero_smul]

private noncomputable def tensorPolyEquiv (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    TensorProduct R (Polynomial R) M ≃ₗ[R] (ℕ →₀ M) := by
  let toF : TensorProduct R (Polynomial R) M →ₗ[R] (ℕ →₀ M) :=
    TensorProduct.lift
      { toFun := fun p =>
          { toFun := fun m => ∑ j ∈ p.support, Finsupp.single j (p.coeff j • m)
            map_add' := fun m₁ m₂ => by
              ext i
              simp only [Finsupp.add_apply, finsetSum_single_apply, ite_mem_support_coeff_smul]
              rw [← smul_add]
            map_smul' := fun c m => by
              ext i
              simp only [RingHom.id_apply, Finsupp.smul_apply, finsetSum_single_apply,
                ite_mem_support_coeff_smul]
              exact smul_comm (p.coeff i) c m }
        map_add' := fun p₁ p₂ => by
          apply LinearMap.ext; intro m; ext i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Finsupp.add_apply,
            finsetSum_single_apply, ite_mem_support_coeff_smul, Polynomial.coeff_add]
          rw [← add_smul, ← Polynomial.coeff_add, ite_mem_support_coeff_smul,
            Polynomial.coeff_add, add_smul]
        map_smul' := fun c p => by
          apply LinearMap.ext; intro m; ext i
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Finsupp.smul_apply, finsetSum_single_apply, ite_mem_support_coeff_smul,
            Polynomial.coeff_smul, smul_eq_mul]
          rw [← mul_smul, ← smul_eq_mul, ← Polynomial.coeff_smul, ite_mem_support_coeff_smul,
            Polynomial.coeff_smul, smul_eq_mul, mul_smul] }
  let invF : (ℕ →₀ M) →ₗ[R] TensorProduct R (Polynomial R) M :=
    Finsupp.lsum R fun i =>
      { toFun := fun m => (Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m
        map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
        map_smul' := fun r m => TensorProduct.tmul_smul _ _ _ }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply Finsupp.lhom_ext
    intro i m
    ext j
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      show invF (Finsupp.single i m) = (Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m by
        simp [invF]]
    change (∑ c ∈ (Polynomial.X ^ i : Polynomial R).support,
      Finsupp.single c ((Polynomial.X ^ i : Polynomial R).coeff c • m)) j = Finsupp.single i m j
    rw [polyFinsuppSum_apply, Polynomial.coeff_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Finsupp.single_eq_of_ne hji]
  · apply TensorProduct.ext'
    intro p m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum, invF, Finsupp.lsum_single]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma globalDimLE_poly {R : Type} [CommRing R] {d : ℕ}
    (hR : GlobalDimLE R d) : GlobalDimLE (Polynomial R) (d + 1) := by
  intro M
  let _ : Module R M := Module.compHom M (Polynomial.C : R →+* Polynomial R)
  have _ : IsScalarTower R (Polynomial R) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E : Type := TensorProduct R (Polynomial R) M
  let ε : E →ₗ[Polynomial R] M :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun f =>
          { toFun := fun m => f • m
            map_add' := fun m₁ m₂ => smul_add f m₁ m₂
            map_smul' := fun r m => by
              change f • (Polynomial.C r • m) = Polynomial.C r • (f • m)
              rw [smul_comm] }
        map_add' := fun f₁ f₂ => by ext m; exact add_smul f₁ f₂ m
        map_smul' := fun q f => by ext m; exact mul_smul q f m }
  let φ : E →ₗ[Polynomial R] E :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun f =>
          { toFun := fun m => (Polynomial.X * f) ⊗ₜ[R] m - f ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m)
            map_add' := fun m₁ m₂ => by
              simp only [smul_add, TensorProduct.tmul_add]
              abel
            map_smul' := fun r m => by
              simp only [RingHom.id_apply]
              have hcomm : (Polynomial.X : Polynomial R) • (r • m) =
                  r • ((Polynomial.X : Polynomial R) • m) := by
                change (Polynomial.X : Polynomial R) • (Polynomial.C r • m) =
                  Polynomial.C r • ((Polynomial.X : Polynomial R) • m)
                rw [smul_comm]
              rw [hcomm, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
              have hsm : ∀ (z : E), r • z = Polynomial.C r • z := fun z => by
                induction z using TensorProduct.induction_on with
                | zero => simp
                | tmul a b =>
                  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def]
                  rfl
                | add a b ha hb => rw [smul_add, smul_add, ha, hb]
              rw [hsm, hsm, hsm]
              exact (smul_sub (Polynomial.C r)
                ((Polynomial.X * f) ⊗ₜ[R] m : E)
                (f ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m) : E)).symm }
        map_add' := fun f₁ f₂ => by
          ext m
          change (Polynomial.X * (f₁ + f₂)) ⊗ₜ[R] m - (f₁ + f₂) ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m) =
            ((Polynomial.X * f₁) ⊗ₜ[R] m - f₁ ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m)) +
            ((Polynomial.X * f₂) ⊗ₜ[R] m - f₂ ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m))
          rw [mul_add, TensorProduct.add_tmul, TensorProduct.add_tmul]
          abel
        map_smul' := fun q f => by
          ext m
          change (Polynomial.X * (q * f)) ⊗ₜ[R] m - (q * f) ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m) =
            q • ((Polynomial.X * f) ⊗ₜ[R] m - f ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m))
          rw [show Polynomial.X * (q * f) = q * (Polynomial.X * f) by ring, smul_sub]
          rfl }
  have hcomp : ε.comp φ = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro f m
    change ε ((Polynomial.X * f) ⊗ₜ[R] m - f ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m)) = 0
    rw [map_sub]
    change (Polynomial.X * f) • m - f • ((Polynomial.X : Polynomial R) • m) = 0
    rw [← mul_smul, mul_comm (Polynomial.X : Polynomial R) f, sub_self]
  let e : E ≃ₗ[R] (ℕ →₀ M) := tensorPolyEquiv R M
  have hcoeff_tmul : ∀ (p : Polynomial R) (m : M) (i : ℕ), e (p ⊗ₜ[R] m) i = p.coeff i • m :=
    fun p m i => polyFinsuppSum_apply p m i
  have hφ_coeff : ∀ (x : E) (i : ℕ), e (φ x) (i + 1) =
      e x i - (Polynomial.X : Polynomial R) • e x (i + 1) := by
    intro x i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p m =>
      change e ((Polynomial.X * p) ⊗ₜ[R] m - p ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m)) (i + 1) =
        e (p ⊗ₜ[R] m) i - (Polynomial.X : Polynomial R) • e (p ⊗ₜ[R] m) (i + 1)
      rw [map_sub, Finsupp.sub_apply, hcoeff_tmul, hcoeff_tmul, hcoeff_tmul, hcoeff_tmul,
        Polynomial.coeff_X_mul]
      have hcomm : p.coeff (i + 1) • ((Polynomial.X : Polynomial R) • m) =
          (Polynomial.X : Polynomial R) • (p.coeff (i + 1) • m) := by
        change Polynomial.C (p.coeff (i + 1)) • ((Polynomial.X : Polynomial R) • m) =
          (Polynomial.X : Polynomial R) • (Polynomial.C (p.coeff (i + 1)) • m)
        rw [smul_comm]
      rw [hcomm]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, smul_add, hx, hy]
      abel
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hex0 : e x ≠ 0 := fun h => hx0 (e.injective (by simpa using h))
    have hne : (e x).support.Nonempty := Finsupp.support_nonempty_iff.mpr hex0
    let k := (e x).support.max' hne
    have hk_mem : k ∈ (e x).support := Finset.max'_mem _ hne
    have hk1 : k + 1 ∉ (e x).support := fun h =>
      Nat.not_succ_le_self k (Finset.le_max' _ _ h)
    have hzero : e (φ x) (k + 1) = 0 := by rw [hx, map_zero, Finsupp.zero_apply]
    rw [hφ_coeff, Finsupp.notMem_support_iff.mp hk1, smul_zero, sub_zero] at hzero
    exact (Finsupp.mem_support_iff.mp hk_mem) hzero
  have hε_surj : Function.Surjective ε := fun m =>
    ⟨(1 : Polynomial R) ⊗ₜ[R] m, by change (1 : Polynomial R) • m = m; exact one_smul _ _⟩
  let t : ℕ → M →ₗ[R] E := fun i =>
    Nat.rec 0 (fun n tn =>
      { toFun := fun m => (Polynomial.X ^ n : Polynomial R) ⊗ₜ[R] m +
          tn ((Polynomial.X : Polynomial R) • m)
        map_add' := fun m₁ m₂ => by simp only [TensorProduct.tmul_add, smul_add, map_add]; abel
        map_smul' := fun r m => by
          change (Polynomial.X ^ n : Polynomial R) ⊗ₜ[R] (r • m) +
            tn ((Polynomial.X : Polynomial R) • (Polynomial.C r • m)) =
            r • ((Polynomial.X ^ n : Polynomial R) ⊗ₜ[R] m +
              tn ((Polynomial.X : Polynomial R) • m))
          rw [smul_comm (Polynomial.X : Polynomial R) (Polynomial.C r) m]
          change _ + tn (r • ((Polynomial.X : Polynomial R) • m)) = _
          rw [map_smul, TensorProduct.tmul_smul, smul_add] }) i
  have ht : ∀ (i : ℕ) (m : M), φ (t i m) =
      (Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m -
        (1 : Polynomial R) ⊗ₜ[R] ((Polynomial.X ^ i : Polynomial R) • m) := by
    intro i
    induction i with
    | zero =>
      intro m
      simp [t]
    | succ i ih =>
      intro m
      change φ ((Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m +
        t i ((Polynomial.X : Polynomial R) • m)) = _
      rw [map_add, ih]
      change ((Polynomial.X * Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m -
          (Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m)) +
        ((Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] ((Polynomial.X : Polynomial R) • m) -
          (1 : Polynomial R) ⊗ₜ[R] ((Polynomial.X ^ i : Polynomial R) •
            ((Polynomial.X : Polynomial R) • m))) = _
      rw [← mul_smul, show Polynomial.X * Polynomial.X ^ i = Polynomial.X ^ (i + 1) by ring,
        show Polynomial.X ^ i * Polynomial.X = Polynomial.X ^ (i + 1) by ring]
      abel
  let sec : E →ₗ[R] E := (Finsupp.lsum R t).comp e.toLinearMap
  have hsec : ∀ x : E, φ (sec x) = x - (1 : Polynomial R) ⊗ₜ[R] ε x := by
    intro x
    have hx_eq : x = e.symm (e x) := (e.symm_apply_apply x).symm
    conv_rhs => rw [hx_eq]
    change φ (Finsupp.lsum R t (e x)) = e.symm (e x) - (1 : Polynomial R) ⊗ₜ[R] ε (e.symm (e x))
    generalize e x = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      abel
    | single i m =>
      have hsymm : e.symm (Finsupp.single i m) = (Polynomial.X ^ i : Polynomial R) ⊗ₜ[R] m := by
        apply e.injective
        ext j
        simp only [LinearEquiv.apply_symm_apply, hcoeff_tmul, Polynomial.coeff_X_pow]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Finsupp.single_eq_of_ne hji]
      rw [Finsupp.lsum_single, hsymm, ht]
      rfl
  have hex : Function.Exact φ ε := by
    rw [LinearMap.exact_iff]
    ext x
    constructor
    · intro hx
      exact ⟨sec x, by rw [hsec, show ε x = 0 from hx, TensorProduct.tmul_zero, sub_zero]⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hcomp y
  let S := ModuleCat.shortComplexOfCompEqZero φ ε hcomp
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hφ_inj hε_surj
  have hE : HasProjectiveDimensionLE (ModuleCat.of (Polynomial R) E) d :=
    hasProjDimLE_baseChange_poly d (ModuleCat.of R M) (hR (ModuleCat.of R M))
  have hE' : HasProjectiveDimensionLT (ModuleCat.of (Polynomial R) E) (d + 2) :=
    hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 2) (Nat.le_succ _)
  exact hS.hasProjectiveDimensionLT_X₃ (d + 1) hE hE'

private lemma globalDimLE_mvPoly_fin :
    ∀ n : ℕ, GlobalDimLE (MvPolynomial (Fin n) ℤ) (1 + n) := by
  intro n
  induction n with
  | zero =>
    exact globalDimLE_of_ringEquiv (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).symm globalDimLE_int
  | succ n ih =>
    have hstep := globalDimLE_poly ih
    exact globalDimLE_of_ringEquiv (MvPolynomial.finSuccEquiv ℤ n).symm.toRingEquiv hstep

end MO327031H2

theorem OMA.solution : OMA.R_mo_327031_R2.H2 := by
  intro m r I _
  let e : MvPolynomial (Fin (m * r)) ℤ ≃+* MvPolynomial (Fin m × Fin r) ℤ :=
    (MvPolynomial.renameEquiv ℤ finProdFinEquiv.symm).toRingEquiv
  have hgl : GlobalDimLE (MvPolynomial (Fin m × Fin r) ℤ) (1 + m * r) :=
    globalDimLE_of_ringEquiv e (globalDimLE_mvPoly_fin (m * r))
  exact lt_top_iff_ne_top.mpr ((CategoryTheory.projectiveDimension_ne_top_iff _).mpr
    ⟨1 + m * r, hgl (ModuleCat.of _ ↥I)⟩)

