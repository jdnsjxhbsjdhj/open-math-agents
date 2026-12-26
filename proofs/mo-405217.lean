import OMAStatements.S_mo_405217

open OMA.S_mo_405217 Set Function Topology

namespace OMA.P_mo_405217

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

def mk (x : F × ℝ) : MappingTorus F φ := @Quotient.mk' _ (mappingTorusSetoid F φ) x

theorem mk_eq (x y : F × ℝ) : mk φ x = mk φ y ↔
    ∃ n : ℤ, y.1 = (φ.toEquiv ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ) :=
  Quotient.eq'

theorem open_mk : IsOpenMap (mk φ) := by
  let a : (F ≃ₜ F) →* Equiv.Perm F := ⟨⟨Homeomorph.toEquiv, rfl⟩, fun _ _ => rfl⟩
  let h (n : ℤ) := (φ ^ n).prodCongr (Homeomorph.addRight (n : ℝ))
  have he (n : ℤ) (x : F × ℝ) : h n x = ((φ.toEquiv ^ n) x.1, x.2 + (n : ℝ)) := by
    have hp := map_zpow a φ n
    change (φ ^ n).toEquiv = φ.toEquiv ^ n at hp
    exact Prod.ext (congrArg (fun e : Equiv.Perm F => e x.1) hp) rfl
  intro s hs
  change IsOpen (mk φ '' s)
  rw [(show IsQuotientMap (mk φ) from isQuotientMap_quotient_mk').isOpen_preimage.symm]
  have eq : mk φ ⁻¹' (mk φ '' s) = ⋃ n : ℤ, h n '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨n, h₁, h₂⟩ := (mk_eq φ x y).mp e
      exact mem_iUnion.mpr ⟨n, x, hx, (he n x).trans (Prod.ext h₁.symm h₂.symm)⟩
    · intro hy
      obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, hx, (mk_eq φ _ _).mpr ⟨n, by rw [he], by rw [he]⟩⟩
  rw [eq]
  exact isOpen_iUnion fun n => (h n).isOpenMap s hs

theorem charts (z : AddCircle (1 : ℝ)) :
    ∃ (U : Set (AddCircle (1 : ℝ))), IsOpen U ∧ z ∈ U ∧
      ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} ≃ₜ U × F,
        ∀ q, (e q).1.1 = mappingTorusProj F φ q.1 := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  let c := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1 / 2)
  have ht : t ∈ c.source := by change t - 1 / 2 < t ∧ t < t - 1 / 2 + 1; constructor <;> linarith
  let k := c.toHomeomorphSourceTarget
  let b : c.target × F ≃ₜ F × c.source :=
    (Homeomorph.prodCongr k.symm (Homeomorph.refl F)).trans (Homeomorph.prodComm _ _)
  let j : F × c.source → F × ℝ := Prod.map id Subtype.val
  have hp (u : c.target × F) : mappingTorusProj F φ (mk φ (j (b u))) = u.1.1 :=
    congrArg Subtype.val (k.apply_symm_apply u.1)
  let f (u : c.target × F) : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ c.target} :=
    ⟨mk φ (j (b u)), hp u ▸ u.1.2⟩
  have hi : Injective f := by
    intro u v e
    obtain ⟨n, h₁, h₂⟩ := (mk_eq φ _ _).mp (congrArg Subtype.val e)
    have huv : u.1 = v.1 := Subtype.ext ((hp u).symm.trans ((congrArg (fun q => mappingTorusProj F φ q.1) e).trans (hp v)))
    have hzero : n = 0 := by
      change (k.symm v.1).1 = (k.symm u.1).1 + (n : ℝ) at h₂
      rw [huv] at h₂
      exact_mod_cast (show (n : ℝ) = 0 by linarith)
    exact Prod.ext huv (by simpa [j, b, hzero] using h₁.symm)
  have hs : Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨x,t⟩, rfl⟩ := @Quotient.mk'_surjective _ (mappingTorusSetoid F φ) q
    let u : c.target := ⟨(t : AddCircle (1 : ℝ)), hq⟩
    have he : (t : AddCircle (1 : ℝ)) = ((k.symm u).1 : AddCircle (1 : ℝ)) :=
      (congrArg Subtype.val (k.apply_symm_apply u)).symm
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
    obtain ⟨n, hn⟩ := he
    have ht' : (k.symm u).1 = t + ((-n : ℤ) : ℝ) := by rw [zsmul_eq_mul, mul_one] at hn; push_cast; linarith
    refine ⟨(u, (φ.toEquiv ^ (-n)) x), Subtype.ext ((mk_eq φ _ _).mpr ?_).symm⟩
    exact ⟨-n, rfl, ht'⟩
  let e := (Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousOpen
    (((continuous_quotient_mk'.comp (continuous_id.prodMap continuous_subtype_val)).comp b.continuous).subtype_mk _)
    ((((open_mk φ).comp (IsOpenMap.id.prodMap c.open_source.isOpenMap_subtype_val)).comp b.isOpenMap).subtype_mk _)
  refine ⟨c.target, c.open_target, c.map_source ht, e.symm, fun q => ?_⟩
  exact (hp (e.symm q)).symm.trans (congrArg (fun s => mappingTorusProj F φ s.1) (e.apply_symm_apply q))

theorem fiber (z : AddCircle (1 : ℝ)) :
    Nonempty ({q : MappingTorus F φ // mappingTorusProj F φ q = z} ≃ₜ F) := by
  obtain ⟨U, _, hz, e, he⟩ := charts φ z
  let a (q : {q : MappingTorus F φ // mappingTorusProj F φ q = z}) :
      {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} := ⟨q.1, q.2.symm ▸ hz⟩
  have h (x : F) : mappingTorusProj F φ (e.symm (⟨z, hz⟩, x)).1 = z := by
    rw [← he, e.apply_symm_apply]
  refine ⟨{ toFun := fun q => (e (a q)).2
            invFun := fun x => ⟨(e.symm (⟨z, hz⟩, x)).1, h x⟩
            left_inv := fun q => ?_
            right_inv := fun x => ?_
            continuous_toFun := continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
            continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
              (continuous_const.prodMk continuous_id))).subtype_mk _ }⟩
  · have hq : (⟨z, hz⟩, (e (a q)).2) = e (a q) :=
      Prod.ext (Subtype.ext ((he (a q)).trans q.2).symm) rfl
    apply Subtype.ext
    change (e.symm (⟨z, hz⟩, (e (a q)).2)).1 = q.1
    rw [hq, e.symm_apply_apply]
  · change (e (e.symm (⟨z, hz⟩, x))).2 = x
    rw [e.apply_symm_apply]

def shift : Multiplicative ℤ →* MulAut (ℤ → Multiplicative (ZMod 2)) where
  toFun n :=
    { toFun := fun f k => f (k - n.toAdd)
      invFun := fun f k => f (k + n.toAdd)
      left_inv := fun f => funext fun k => by simp
      right_inv := fun f => funext fun k => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f k; change f (k - 0) = f k; simp
  map_mul' m n := by ext f k; change f (k - (m.toAdd + n.toAdd)) = f (k - m.toAdd - n.toAdd); rw [sub_sub]

theorem freeKernel : ¬ Group.FG freeGroupProj.ker := by
  classical
  let d (k : ℤ) : Multiplicative (ZMod 2) := if k = 0 then Multiplicative.ofAdd 1 else 1
  let L : FreeGroup (Fin 2) →* SemidirectProduct _ _ shift :=
    FreeGroup.lift fun j => if j = 0 then SemidirectProduct.inr (Multiplicative.ofAdd 1)
      else SemidirectProduct.inl d
  have hL : SemidirectProduct.rightHom.comp L = freeGroupProj := by
    apply FreeGroup.ext_hom
    intro j
    by_cases hj : j = 0 <;> simp [L, freeGroupProj, hj]
  have hr (x : freeGroupProj.ker) : (L x.1).right = 1 :=
    (DFunLike.congr_fun hL x.1).trans x.2
  let v (k : ℤ) : freeGroupProj.ker →* Multiplicative (ZMod 2) :=
    { toFun := fun x => (L x.1).left k
      map_one' := by change (L 1).left k = 1; simp
      map_mul' := fun x y => by change (L (x.1 * y.1)).left k = _; rw [map_mul]; simp [hr] }
  intro fg
  obtain ⟨m, hm, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  letI : Finite m := hm
  let w (k : ℤ) (j : m) := v k (p (FreeGroup.of j))
  apply Infinite.not_finite (α := ℤ)
  refine Finite.of_injective w (fun k l hkl => ?_)
  have hv : v k = v l := by
    have hc : (v k).comp p = (v l).comp p := FreeGroup.ext_hom _ _ (congrFun hkl)
    ext x
    obtain ⟨y, rfl⟩ := hp x
    exact DFunLike.congr_fun hc y
  let a := FreeGroup.of (0 : Fin 2) ^ k
  let x : freeGroupProj.ker := ⟨a * FreeGroup.of 1 * a⁻¹, by
    simp [MonoidHom.mem_ker, freeGroupProj]⟩
  have hx := DFunLike.congr_fun hv x
  change (L (a * FreeGroup.of 1 * a⁻¹)).left k = (L (a * FreeGroup.of 1 * a⁻¹)).left l at hx
  have hLa : L a = SemidirectProduct.inr (Multiplicative.ofAdd k) := by
    change L (FreeGroup.of 0 ^ k) = _
    rw [map_zpow, show L (FreeGroup.of 0) = SemidirectProduct.inr (Multiplicative.ofAdd 1) by simp [L],
      ← map_zpow]
    congr 1
    change Multiplicative.ofAdd (k • (1 : ℤ)) = _
    simp
  rw [map_mul, map_mul, map_inv, hLa, show L (FreeGroup.of 1) = SemidirectProduct.inl d by simp [L],
    ← map_inv, ← SemidirectProduct.inl_aut] at hx
  by_contra h
  change d (k - k) = d (l - k) at hx
  simp [d, sub_ne_zero.mpr (Ne.symm h)] at hx

end OMA.P_mo_405217

open OMA.P_mo_405217

theorem OMA.solution : type_of% @OMA.S_mo_405217.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ φ
    refine ⟨(isQuotientMap_quotient_mk'.continuous_iff).mpr
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd), ?_, charts φ, fiber φ⟩
    intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨mk φ (Classical.choice inferInstance, t), rfl⟩
  · intro G E _ _ i p hi hp hker
    let S : GroupExtension G E (Multiplicative ℤ) := ⟨i, p, hi, hker.symm, hp⟩
    obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
    let s : S.Splitting := ⟨zpowersHom E t, fun z => by
      change p (t ^ z.toAdd) = z
      rw [map_zpow, ht]
      change Multiplicative.ofAdd (z.toAdd • (1 : ℤ)) = z
      simp⟩
    let e := s.semidirectProductToGroupExtensionEquiv.symm
    refine ⟨⟨s.conjAct, e.toMulEquiv, e.map_inl, e.rightHom_map⟩, ?_, ?_⟩
    · intro t₁ t₂ ht₁ ht₂
      have h : t₂ * t₁⁻¹ ∈ i.range := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, ht₁, ht₂, mul_inv_cancel]
      obtain ⟨g, hg⟩ := h
      exact ⟨g, fun x => by rw [hg]; group⟩
    · intro fg
      have htop : i.range ⊔ s.toMonoidHom.range = ⊤ := by
        apply top_unique
        intro x _
        have h : x * (s (p x))⁻¹ ∈ i.range := by
          rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
          change p x * (S.rightHom (s (p x)))⁻¹ = 1
          rw [s.rightHom_splitting, mul_inv_cancel]
        have hl : i.range ≤ i.range ⊔ s.toMonoidHom.range := le_sup_left
        have hr : s.toMonoidHom.range ≤ i.range ⊔ s.toMonoidHom.range := le_sup_right
        have h' := Subgroup.mul_mem _ (hl h) (hr (show s (p x) ∈ s.toMonoidHom.range from ⟨_, rfl⟩))
        rwa [inv_mul_cancel_right] at h'
      exact ⟨htop ▸ ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range i)).sup
        ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range s.toMonoidHom))⟩
  · refine ⟨?_, freeKernel⟩
    intro z
    refine ⟨FreeGroup.of (0 : Fin 2) ^ z.toAdd, ?_⟩
    rw [map_zpow]
    simp only [freeGroupProj, FreeGroup.lift_apply_of, if_pos rfl]
    change Multiplicative.ofAdd (z.toAdd • (1 : ℤ)) = z
    simp
