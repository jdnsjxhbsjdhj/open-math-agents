import OMAStatements.S_mo_100397

/-!
# Zariski cotangent space obstruction to local surjections R ->> T

Source: https://mathoverflow.net/questions/100397
Credit: @Kay0k1

Proof that any surjective local homomorphism induces a surjection on Zariski cotangent spaces,
an injection on Zariski tangent spaces, and a finrank bound, yielding a dimension obstruction to
local surjections R ->> T.
-/

private lemma surj_maps_maxIdeal {R T : Type} [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] (φ : R →+* T) (hsurj : Function.Surjective φ) :
    ∀ y ∈ IsLocalRing.maximalIdeal T, ∃ x ∈ IsLocalRing.maximalIdeal R, φ x = y := by
  intro y hy
  rcases hsurj y with ⟨x, rfl⟩
  refine ⟨x, ?_, rfl⟩
  by_contra hx
  have hunit : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hx
  have hunitT : IsUnit (φ x) := hunit.map φ
  exact IsLocalRing.mem_maximalIdeal (φ x) |>.mp hy hunitT

private lemma surj_maps_maxIdeal_fwd {R T : Type} [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] (φ : R →+* T) (hsurj : Function.Surjective φ) :
    ∀ x ∈ IsLocalRing.maximalIdeal R, φ x ∈ IsLocalRing.maximalIdeal T := by
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal]
  intro hunitT
  rcases hsurj (hunitT.unit⁻¹ : Tˣ) with ⟨z, hz⟩
  have h1 : φ (x * z) = 1 := by
    rw [map_mul, hz]; exact hunitT.mul_val_inv
  have hker : ∀ a : R, φ a = 0 → a ∈ IsLocalRing.maximalIdeal R := by
    intro a ha
    rw [IsLocalRing.mem_maximalIdeal]
    intro hua
    have : IsUnit (φ a) := hua.map φ
    rw [ha] at this
    exact not_isUnit_zero this
  have hdiff : x * z - 1 ∈ IsLocalRing.maximalIdeal R :=
    hker (x * z - 1) (by rw [map_sub, h1, map_one, sub_self])
  have hxz : x * z ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mul_mem_right z hx
  have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have : (1 : R) = x * z - (x * z - 1) := by ring
    rw [this]
    exact (IsLocalRing.maximalIdeal R).sub_mem hxz hdiff
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

private lemma surj_maps_sq {R T : Type} [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] (φ : R →+* T) (hsurj : Function.Surjective φ) :
    ∀ x ∈ IsLocalRing.maximalIdeal R ^ 2, φ x ∈ IsLocalRing.maximalIdeal T ^ 2 := by
  intro x hx
  rw [pow_two] at hx ⊢
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [map_mul]
    exact Ideal.mul_mem_mul (surj_maps_maxIdeal_fwd φ hsurj a ha)
      (surj_maps_maxIdeal_fwd φ hsurj b hb)
  · intro a b ha hb
    rw [map_add]
    exact Ideal.add_mem _ ha hb

theorem OMA.solution : type_of% @OMA.S_mo_100397.main := by
  have hlin : ∀ (k R T : Type) [Field k]
      [CommRing R] [IsLocalRing R] [Algebra k R]
      [CommRing T] [IsLocalRing T] [Algebra k T]
      (φ : R →ₐ[k] T),
      Function.Surjective φ →
      let mR := (IsLocalRing.maximalIdeal R).restrictScalars k
      let mT := (IsLocalRing.maximalIdeal T).restrictScalars k
      let mR2 := ((IsLocalRing.maximalIdeal R ^ 2).restrictScalars k).comap mR.subtype
      let mT2 := ((IsLocalRing.maximalIdeal T ^ 2).restrictScalars k).comap mT.subtype
      let cotR := mR ⧸ mR2
      let cotT := mT ⧸ mT2
      ∃ (dφ : cotR →ₗ[k] cotT),
        Function.Surjective dφ ∧
        Function.Injective (dφ.dualMap : (cotT →ₗ[k] k) →ₗ[k] (cotR →ₗ[k] k)) ∧
        (Module.Finite k cotR → Module.finrank k cotT ≤ Module.finrank k cotR) := by
    intro k R T _ _ _ _ _ _ _ φ hsurj
    dsimp only
    let mR := (IsLocalRing.maximalIdeal R).restrictScalars k
    let mT := (IsLocalRing.maximalIdeal T).restrictScalars k
    let mR2 := ((IsLocalRing.maximalIdeal R ^ 2).restrictScalars k).comap mR.subtype
    let mT2 := ((IsLocalRing.maximalIdeal T ^ 2).restrictScalars k).comap mT.subtype
    let f_m : mR →ₗ[k] mT :=
      { toFun := fun x => ⟨φ x.1, surj_maps_maxIdeal_fwd φ.toRingHom hsurj x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul φ c x.1) }
    let comp : mR →ₗ[k] (mT ⧸ mT2) := mT2.mkQ.comp f_m
    have hker : mR2 ≤ LinearMap.ker comp := by
      intro x hx
      change Submodule.Quotient.mk (f_m x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact surj_maps_sq φ.toRingHom hsurj x.1 hx
    let dφ : (mR ⧸ mR2) →ₗ[k] (mT ⧸ mT2) := Submodule.liftQ mR2 comp hker
    have hd_surj : Function.Surjective dφ := by
      intro q
      refine Submodule.Quotient.induction_on _ q fun y => ?_
      rcases surj_maps_maxIdeal φ.toRingHom hsurj y.1 y.2 with ⟨x, hx, hxy⟩
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      change Submodule.Quotient.mk (f_m ⟨x, hx⟩) = Submodule.Quotient.mk y
      congr 1
      exact Subtype.ext hxy
    have hdual_inj : Function.Injective (dφ.dualMap :
        ((mT ⧸ mT2) →ₗ[k] k) →ₗ[k] ((mR ⧸ mR2) →ₗ[k] k)) := by
      intro α β hαβ
      apply LinearMap.ext
      intro q
      rcases hd_surj q with ⟨p, rfl⟩
      exact LinearMap.congr_fun hαβ p
    have hdim : Module.Finite k (mR ⧸ mR2) →
        Module.finrank k (mT ⧸ mT2) ≤ Module.finrank k (mR ⧸ mR2) := by
      intro hfin
      exact LinearMap.finrank_le_finrank_of_surjective hd_surj
    exact ⟨dφ, hd_surj, hdual_inj, hdim⟩
  refine ⟨?_, hlin, ?_⟩
  · intro R T _ _ _ _ φ hsurj
    dsimp only
    let mR := IsLocalRing.maximalIdeal R
    let mT := IsLocalRing.maximalIdeal T
    let sR := (mR ^ 2).toAddSubgroup.addSubgroupOf mR.toAddSubgroup
    let sT := (mT ^ 2).toAddSubgroup.addSubgroupOf mT.toAddSubgroup
    refine ⟨surj_maps_maxIdeal φ hsurj, ?_⟩
    let f_m : mR.toAddSubgroup →+ mT.toAddSubgroup :=
      { toFun := fun x => ⟨φ x.1, surj_maps_maxIdeal_fwd φ hsurj x.1 x.2⟩
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1) }
    let comp : mR.toAddSubgroup →+ (mT.toAddSubgroup ⧸ sT) :=
      (QuotientAddGroup.mk' sT).comp f_m
    have hker : sR ≤ comp.ker := by
      intro x hx
      change QuotientAddGroup.mk (f_m x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact surj_maps_sq φ hsurj x.1 hx
    let dφ : (mR.toAddSubgroup ⧸ sR) →+ (mT.toAddSubgroup ⧸ sT) :=
      QuotientAddGroup.lift sR comp hker
    refine ⟨dφ, ?_⟩
    intro q
    refine QuotientAddGroup.induction_on q fun y => ?_
    rcases surj_maps_maxIdeal φ hsurj y.1 y.2 with ⟨x, hx, hxy⟩
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, ?_⟩
    change QuotientAddGroup.mk (f_m ⟨x, hx⟩) = QuotientAddGroup.mk y
    congr 1
    exact Subtype.ext hxy
  · intro k R T _ _ _ _ _ _ _
    dsimp only
    intro hfin hlt ⟨φ, hsurj⟩
    rcases hlin k R T φ hsurj with ⟨_, _, _, hdim⟩
    exact absurd (hdim hfin) (not_le_of_gt hlt)
