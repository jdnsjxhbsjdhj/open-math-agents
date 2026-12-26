import OMAStatements.S_mo_132160

open OMA.S_mo_132160

namespace O270M132160

variable {K Ψ Φ : Type} [Field K] [AddCommGroup Ψ] [Module K Ψ] [AddCommGroup Φ] [Module K Φ]

/-- var identifies im(can) with im(T - 1) when im(can) and ker(var) are disjoint. -/
noncomputable def gmap (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ)
    (h : Disjoint (LinearMap.range c) (LinearMap.ker v)) :
    LinearMap.range c ≃ₗ[K] LinearMap.range (v ∘ₗ c) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.range (v ∘ₗ c)) (v ∘ₗ (LinearMap.range c).subtype)
      (fun y => by
        obtain ⟨x, hx⟩ := y.2
        exact ⟨x, by simp [hx]⟩))
    ⟨by
      intro y z hyz
      have h1 : v ((y : Φ) - z) = 0 := by
        have := congrArg Subtype.val hyz
        simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]
          at this
        rw [map_sub, this, sub_self]
      have h2 : (y : Φ) - z = 0 :=
        (Submodule.disjoint_def.1 h) _ (Submodule.sub_mem _ y.2 z.2) h1
      exact Subtype.ext (sub_eq_zero.1 h2),
    by
      rintro ⟨_, x, rfl⟩
      exact ⟨⟨c x, x, rfl⟩, rfl⟩⟩

lemma gmap_apply (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ)
    (h : Disjoint (LinearMap.range c) (LinearMap.ker v)) (y : LinearMap.range c) :
    ((gmap c v h y : LinearMap.range (v ∘ₗ c)) : Ψ) = v y := rfl

lemma forward (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ) (m : ℕ)
    (hiso : IsoQuad c v (icCan c v m) (icVar c v m)) :
    IsCompl (LinearMap.range c) (LinearMap.ker v) := by
  obtain ⟨e, f, hc, hv⟩ := hiso
  have hc' : ∀ x, f (c x) = ((v ∘ₗ c).rangeRestrict (e x), 0) := fun x => hc x
  have hv' : ∀ y, e (v y) = ((f y).1 : Ψ) := fun y => hv y
  constructor
  · rw [Submodule.disjoint_def]
    rintro z ⟨x, rfl⟩ hz
    rw [LinearMap.mem_ker] at hz
    have h1 : ((f (c x)).1 : Ψ) = 0 := by rw [← hv', hz, map_zero]
    have h2 : f (c x) = 0 := by
      rw [hc'] at h1 ⊢
      ext
      · exact h1
      · rfl
    exact f.map_eq_zero_iff.1 h2
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro z
    obtain ⟨ψ, hψ⟩ := (f z).1.2
    refine ⟨c (e.symm ψ), z - c (e.symm ψ), ⟨_, rfl⟩, ?_, by abel⟩
    rw [LinearMap.mem_ker]
    apply e.injective
    rw [hv', map_zero, map_sub, Prod.fst_sub, hc', LinearEquiv.apply_symm_apply]
    simp only [Submodule.coe_sub]
    show ((f z).1 : Ψ) - (v ∘ₗ c) ψ = 0
    rw [hψ, sub_self]

lemma backward [FiniteDimensional K Φ] (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ)
    (h : IsCompl (LinearMap.range c) (LinearMap.ker v)) :
    IsoQuad c v (icCan c v (Module.finrank K (LinearMap.ker v)))
      (icVar c v (Module.finrank K (LinearMap.ker v))) := by
  set P := Submodule.prodEquivOfIsCompl (LinearMap.range c) (LinearMap.ker v) h
  set g := gmap c v h.disjoint
  set bE := (Module.finBasis K (LinearMap.ker v)).equivFun
  refine ⟨LinearEquiv.refl K Ψ, P.symm.trans (g.prodCongr bE), fun x => ?_, fun y => ?_⟩
  · have hP : P.symm (c x) = (⟨c x, x, rfl⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left _ _ h (⟨c x, x, rfl⟩ : LinearMap.range c)
    simp only [LinearEquiv.trans_apply, hP, LinearEquiv.prodCongr_apply, map_zero,
      LinearEquiv.refl_apply]
    rfl
  · simp only [LinearEquiv.refl_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
    show v y = v ((P.symm y).1 : Φ)
    have hy : y = ((P.symm y).1 : Φ) + ((P.symm y).2 : Φ) := by
      conv_lhs => rw [← P.apply_symm_apply y]
      rfl
    conv_lhs => rw [hy]
    rw [map_add, LinearMap.mem_ker.1 (P.symm y).2.2, add_zero]

lemma mult [FiniteDimensional K Φ] (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ) (m : ℕ)
    (hiso : IsoQuad c v (icCan c v m) (icVar c v m)) :
    m = Module.finrank K (LinearMap.ker v) := by
  have h := forward c v m hiso
  obtain ⟨e, f, _, _⟩ := hiso
  have g := gmap c v h.disjoint
  have : FiniteDimensional K (LinearMap.range (v ∘ₗ c)) := LinearEquiv.finiteDimensional g
  have h1 := Submodule.finrank_add_eq_of_isCompl h
  have h2 := f.finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
  have h3 := g.finrank_eq
  omega

end O270M132160

open O270M132160 in
theorem OMA.solution : type_of% @OMA.S_mo_132160.main := by
  intro K Ψ Φ _ _ _ _ _ _ c v
  have P1 : ∀ (Ψ Φ : Type) [AddCommGroup Ψ] [Module K Ψ] [AddCommGroup Φ] [Module K Φ]
      [FiniteDimensional K Φ] (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ),
      (∃ m : ℕ, IsoQuad c v (icCan c v m) (icVar c v m)) ↔
        IsCompl (LinearMap.range c) (LinearMap.ker v) := by
    intro Ψ Φ _ _ _ _ _ c v
    exact ⟨fun ⟨m, hm⟩ => forward c v m hm, fun h => ⟨_, backward c v h⟩⟩
  refine ⟨P1 Ψ Φ c v, fun m hm => mult c v m hm, fun H _ _ B δ => ?_⟩
  intro cL vL
  have hcL : ∀ x, cL x = B x δ := fun x => rfl
  have hvL : ∀ t, vL t = t • δ := fun t => rfl
  have hA : δ ≠ 0 → (∃ x, B x δ ≠ 0) → IsoQuad cL vL (icCan cL vL 0) (icVar cL vL 0) := by
    rintro hδ ⟨x0, hx0⟩
    have hr : LinearMap.range cL = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro t
      refine ⟨(t / B x0 δ) • x0, ?_⟩
      rw [map_smul, hcL, smul_eq_mul, div_mul_cancel₀ _ hx0]
    have hk : LinearMap.ker vL = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro t ht
      rw [hvL] at ht
      exact (smul_eq_zero.1 ht).resolve_right hδ
    have hc : IsCompl (LinearMap.range cL) (LinearMap.ker vL) := by
      rw [hr, hk]; exact isCompl_top_bot
    obtain ⟨m, hm⟩ := (P1 H K cL vL).2 hc
    have h0 : m = 0 := by rw [mult cL vL m hm, hk, finrank_bot]
    subst h0
    exact hm
  have hB : δ = 0 → IsoQuad cL vL (icCan cL vL 1) (icVar cL vL 1) := by
    intro hδ
    have hr : LinearMap.range cL = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext x
      simp [hcL, hδ]
    have hk : LinearMap.ker vL = ⊤ := by
      rw [LinearMap.ker_eq_top]
      ext
      simp [hvL, hδ]
    have hc : IsCompl (LinearMap.range cL) (LinearMap.ker vL) := by
      rw [hr, hk]; exact isCompl_bot_top
    obtain ⟨m, hm⟩ := (P1 H K cL vL).2 hc
    have h1 : m = 1 := by rw [mult cL vL m hm, hk, finrank_top, Module.finrank_self]
    subst h1
    exact hm
  have hC : δ ≠ 0 → (∀ x, B x δ = 0) →
      ¬ ∃ m : ℕ, IsoQuad cL vL (icCan cL vL m) (icVar cL vL m) := by
    intro hδ hz hex
    have hc := (P1 H K cL vL).1 hex
    have hr : LinearMap.range cL = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext x
      simp [hcL, hz x]
    have hk : LinearMap.ker vL = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro t ht
      rw [hvL] at ht
      exact (smul_eq_zero.1 ht).resolve_right hδ
    rw [hr, hk] at hc
    have htop : (⊥ : Submodule K K) = ⊤ := by
      have := hc.sup_eq_top
      rwa [bot_sup_eq] at this
    have h1 : (1 : K) ∈ (⊥ : Submodule K K) := by rw [htop]; trivial
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero h1
  refine ⟨fun x => by rw [hvL, hcL], hA, hB, hC, fun hnd => ?_⟩
  by_cases hδ : δ = 0
  · exact ⟨1, hB hδ⟩
  · refine ⟨0, hA hδ ?_⟩
    by_contra hne
    exact hδ (hnd δ (fun x => by_contra fun h => hne ⟨x, h⟩))
