import OMAStatements.S_mo_249486

open OMA.S_mo_249486
open scoped Manifold ContDiff unitInterval Topology

/-! ## The 4-sphere is simply connected -/

lemma homotopic_of_map {X : Type*} [TopologicalSpace X] {x y : X} (p q : Path x y) (H : I × I → X)
    (hc : Continuous H) (h0 : ∀ t, H (0, t) = p t) (h1 : ∀ t, H (1, t) = q t)
    (ha : ∀ s, H (s, 0) = x) (hb : ∀ s, H (s, 1) = y) : p.Homotopic q :=
  ⟨{ toFun := H
     continuous_toFun := hc
     map_zero_left := h0
     map_one_left := h1
     prop' := by
      intro s t ht
      rcases ht with rfl | ht
      · simp [ha]
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        simp [hb] }⟩

/-- Radial projection of a nonzero vector to the unit sphere. -/
noncomputable def nrm (v : EuclideanSpace ℝ (Fin 5)) (hv : v ≠ 0) : S4 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

lemma nrm_coe (y : S4) (h : (y : EuclideanSpace ℝ (Fin 5)) ≠ 0) : nrm y h = y := by
  apply Subtype.ext
  have : ‖(y : EuclideanSpace ℝ (Fin 5))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  simp [nrm, this]

lemma continuous_nrm {A : Type*} [TopologicalSpace A] {F : A → EuclideanSpace ℝ (Fin 5)}
    (hF : Continuous F) (h : ∀ a, F a ≠ 0) : Continuous fun a => nrm (F a) (h a) := by
  apply Continuous.subtype_mk
  exact (hF.norm.inv₀ fun a => norm_ne_zero_iff.2 (h a)).smul hF

/-- A loop which misses a point is contractible. -/
lemma loop_missing {x : S4} (γ : Path x x) (q : S4) (hq : ∀ t, γ t ≠ q) :
    γ.Homotopic (Path.refl x) := by
  have hv : ‖(q : EuclideanSpace ℝ (Fin 5))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  let st := stereographic hv
  have hsrc : ∀ y : S4, y ≠ q → y ∈ st.source := fun y hy => by
    rw [stereographic_source]; exact fun h => hy (by simpa using h)
  have hx : x ≠ q := by simpa using hq 0
  have hst : Continuous fun t : I => st (γ t) :=
    st.continuousOn.comp_continuous γ.continuous fun t => hsrc _ (hq t)
  have hsymm : Continuous st.symm := by
    rw [← continuousOn_univ, ← stereographic_target hv]
    exact st.symm.continuousOn
  refine homotopic_of_map _ _
    (fun a => st.symm ((1 - (a.1 : ℝ)) • st (γ a.2) + (a.1 : ℝ) • st x)) ?_ ?_ ?_ ?_ ?_
  · apply hsymm.comp
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hst.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  · intro t; simp [st.left_inv (hsrc _ (hq t))]
  · intro t; simp [st.left_inv (hsrc _ hx)]
  · intro s
    have : (1 - (s : ℝ)) • st x + (s : ℝ) • st x = st x := by module
    simp [this, st.left_inv (hsrc _ hx)]
  · intro s
    have : (1 - (s : ℝ)) • st x + (s : ℝ) • st x = st x := by module
    simp [this, st.left_inv (hsrc _ hx)]

/-- A smooth curve does not fill the 4-sphere, even after radial projection. -/
lemma exists_missed (h : ℝ → EuclideanSpace ℝ (Fin 5)) (hh : ContDiff ℝ 1 h) (h0 : ∀ t : I, h t ≠ 0) :
    ∃ q : S4, ∀ t : I, nrm (h t) (h0 t) ≠ q := by
  let c : ℝ × ℝ → EuclideanSpace ℝ (Fin 5) := fun a => a.1 • h a.2
  have hc : ContDiff ℝ 1 c := contDiff_fst.smul (hh.comp contDiff_snd)
  have hd : Dense (Set.range c)ᶜ := hc.dense_compl_range_of_finrank_lt_finrank (by simp)
  obtain ⟨y, hy⟩ := hd.nonempty
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy ⟨(0, 0), by simp [c]⟩
  refine ⟨nrm y hy0, fun t ht => hy ⟨(‖y‖ * ‖h t‖⁻¹, t), ?_⟩⟩
  have h1 : ‖h t‖⁻¹ • h t = ‖y‖⁻¹ • y := congrArg Subtype.val ht
  change (‖y‖ * ‖h t‖⁻¹) • h t = y
  rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul]

lemma loop_null {x : S4} (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  let f : ℝ → EuclideanSpace ℝ (Fin 5) := fun t => (γ.extend t : S4)
  have hf : Continuous f := continuous_subtype_val.comp γ.continuous_extend
  have hfI : ∀ t : I, f t = (γ t : S4) := fun t => by simp [f]
  have hf0 : f 0 = x := by simp [f]
  have hf1 : f 1 = x := by simp [f]
  obtain ⟨g, hg, hgf, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => 1 / 8) continuous_const
    (fun _ => by norm_num)
  let h : ℝ → EuclideanSpace ℝ (Fin 5) := fun t => g t + ((1 - t) • (f 0 - g 0) + t • (f 1 - g 1))
  have hh : ContDiff ℝ 1 h := by
    have hg' : ContDiff ℝ 1 g := by exact_mod_cast hg
    exact hg'.add (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const))
  have h0x : h 0 = x := by simp [h, hf0]
  have h1x : h 1 = x := by simp [h, hf1]
  have hclose : ∀ t : I, ‖h t - f t‖ ≤ 1 / 2 := by
    intro t
    have e1 : ‖g t - f t‖ ≤ 1 / 8 := by rw [← dist_eq_norm]; exact (hgf t).le
    have e2 : ‖f 0 - g 0‖ ≤ 1 / 8 := by rw [← dist_eq_norm, dist_comm]; exact (hgf 0).le
    have e3 : ‖f 1 - g 1‖ ≤ 1 / 8 := by rw [← dist_eq_norm, dist_comm]; exact (hgf 1).le
    have ht0 := t.2.1
    have ht1 := t.2.2
    have e4 : ‖(1 - (t : ℝ)) • (f 0 - g 0)‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (f 0 - g 0)]
    have e5 : ‖(t : ℝ) • (f 1 - g 1)‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg (f 1 - g 1)]
    have e6 : h t - f t = (g t - f t) + ((1 - (t : ℝ)) • (f 0 - g 0) + (t : ℝ) • (f 1 - g 1)) := by
      simp only [h]; abel
    rw [e6]
    calc _ ≤ ‖g t - f t‖ + ‖(1 - (t : ℝ)) • (f 0 - g 0) + (t : ℝ) • (f 1 - g 1)‖ := norm_add_le _ _
      _ ≤ ‖g t - f t‖ + (‖(1 - (t : ℝ)) • (f 0 - g 0)‖ + ‖(t : ℝ) • (f 1 - g 1)‖) := by
        gcongr; exact norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hfn : ∀ t : I, ‖f t‖ = 1 := fun t => by
    rw [hfI]; exact mem_sphere_zero_iff_norm.1 (γ t).2
  have hne : ∀ (s t : I), (1 - (s : ℝ)) • f t + (s : ℝ) • h t ≠ 0 := by
    intro s t h0
    have e1 : (s : ℝ) • (h t - f t) = -f t := by
      have : (s : ℝ) • (h t - f t) = ((1 - (s : ℝ)) • f t + (s : ℝ) • h t) - f t := by module
      rw [this, h0, zero_sub]
    have e2 := congrArg norm e1
    rw [norm_neg, hfn, norm_smul, Real.norm_of_nonneg s.2.1] at e2
    nlinarith [hclose t, s.2.1, s.2.2, norm_nonneg (h t - f t)]
  have hne1 : ∀ t : I, h t ≠ 0 := fun t => by simpa using hne 1 t
  have hxn : (x : EuclideanSpace ℝ (Fin 5)) ≠ 0 := by
    rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 x.2]; exact one_ne_zero
  have nrm_congr : ∀ (v : EuclideanSpace ℝ (Fin 5)) (hv : v ≠ 0) (y : S4), v = y → nrm v hv = y := by
    rintro v hv y rfl; exact nrm_coe y hv
  let δ : Path x x :=
    { toFun := fun t => nrm (h t) (hne1 t)
      continuous_toFun := continuous_nrm (hh.continuous.comp continuous_subtype_val) hne1
      source' := nrm_congr _ _ _ (by simpa using h0x)
      target' := nrm_congr _ _ _ (by simpa using h1x) }
  have h1 : γ.Homotopic δ := by
    refine homotopic_of_map _ _ (fun a => nrm _ (hne a.1 a.2)) ?_ ?_ ?_ ?_ ?_
    · refine continuous_nrm (F := fun a : I × I =>
        (1 - (a.1 : ℝ)) • f a.2 + (a.1 : ℝ) • h a.2) ?_ _
      have c1 : Continuous fun a : I × I => (a.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      have c2 : Continuous fun a : I × I => (a.2 : ℝ) := continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub c1).smul (hf.comp c2)).add (c1.smul (hh.continuous.comp c2))
    · intro t; exact nrm_congr _ _ _ (by simp [hfI])
    · intro t
      change nrm _ (hne 1 t) = nrm _ (hne1 t)
      congr 1
      simp
    · intro s
      refine nrm_congr _ _ _ ?_
      simp only [Set.Icc.coe_zero, h0x, hf0]; module
    · intro s
      refine nrm_congr _ _ _ ?_
      simp only [Set.Icc.coe_one, h1x, hf1]; module
  obtain ⟨q, hq⟩ := exists_missed h hh hne1
  exact h1.trans (loop_missing δ q hq)

instance simplyConnected_S4 : SimplyConnectedSpace S4 := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one),
    fun x γ => loop_null γ⟩
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
/-! ## Quotients which are coverings outside a fixed set -/

section Lift

variable {G X : Type} [Group G] [Finite G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- The quotient map. -/
def qm (G X : Type) [Group G] [MulAction G X] (y : X) : Quotient (MulAction.orbitRel G X) :=
  Quotient.mk _ y

omit [Finite G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul G X] in
lemma qm_eq {y z : X} : qm G X y = qm G X z ↔ ∃ g : G, g • z = y := by
  rw [qm, qm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

omit [Finite G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul G X] in
lemma qm_smul (g : G) (y : X) : qm G X (g • y) = qm G X y := qm_eq.2 ⟨g, rfl⟩

omit [Finite G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul G X] in
lemma qm_surj : Function.Surjective (qm G X) := Quotient.mk_surjective

omit [Finite G] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul G X] in
lemma qm_cont : Continuous (qm G X) := continuous_quotient_mk'

omit [Finite G] [T2Space X] [LocallyCompactSpace X] in
lemma qm_open : IsOpenMap (qm G X) := isOpenMap_quotient_mk'_mul

lemma qm_covering {K : Set X} (hK : ∀ g : G, g ≠ 1 → MulAction.fixedBy X g = K) :
    IsCoveringMapOn (qm G X) (qm G X '' Kᶜ) := by
  refine IsCoveringMapOn.mono
    (isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  rw [Set.mem_ofPred_eq, eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra h1
  apply hy
  rw [← hK g h1]
  exact MulAction.mem_stabilizer_iff.1 hg

/-- Paths in the quotient lift. -/
lemma exists_lift {K : Set X} (hKc : IsClosed K) (hfix : ∀ g : G, ∀ y ∈ K, g • y = y)
    (hcov : IsCoveringMapOn (qm G X) (qm G X '' Kᶜ))
    (γ : ℝ → Quotient (MulAction.orbitRel G X)) (hγ : Continuous γ) :
    ∃ Γ : ℝ → X, Continuous Γ ∧ ∀ t, qm G X (Γ t) = γ t := by
  classical
  let U : Set ℝ := γ ⁻¹' (qm G X '' Kᶜ)
  have hU : IsOpen U := (qm_open _ hKc.isOpen_compl).preimage hγ
  have key : ∀ C : Set ℝ, ∃ F : ℝ → X, IsOpen C → Convex ℝ C → C.Nonempty → C ⊆ U →
      ContinuousOn F C ∧ ∀ t ∈ C, qm G X (F t) = γ t := by
    intro C
    by_cases h : IsOpen C ∧ Convex ℝ C ∧ C.Nonempty ∧ C ⊆ U
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have := h2.contractibleSpace h3
      have := h1.locallyPathConnectedSpace
      obtain ⟨t0, ht0⟩ := h3
      obtain ⟨e0, he0⟩ := qm_surj (G := G) (γ t0)
      obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (A := C)
        ⟨fun t => γ t, hγ.comp continuous_subtype_val⟩ (a₀ := ⟨t0, ht0⟩) (e₀ := e0) he0
        (fun a => h4 a.2)
      refine ⟨fun t => if ht : t ∈ C then F ⟨t, ht⟩ else e0, fun _ _ _ _ => ⟨?_, ?_⟩⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        convert F.continuous using 1
        ext t
        simp [Set.domRestrict]
      · intro t ht
        simp only [ht, dif_pos]
        exact congrFun hF ⟨t, ht⟩
    · obtain ⟨e0, -⟩ := qm_surj (G := G) (γ 0)
      exact ⟨fun _ => e0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose F hF using key
  choose r hr using fun t => qm_surj (G := G) (γ t)
  have hC : ∀ t ∈ U, IsOpen (connectedComponentIn U t) ∧ Convex ℝ (connectedComponentIn U t) ∧
      (connectedComponentIn U t).Nonempty ∧ connectedComponentIn U t ⊆ U := fun t ht =>
    ⟨hU.connectedComponentIn, Real.convex_iff_isPreconnected.2 isPreconnected_connectedComponentIn,
      ⟨t, mem_connectedComponentIn ht⟩, connectedComponentIn_subset U t⟩
  let Γ : ℝ → X := fun t => if t ∈ U then F (connectedComponentIn U t) t else r t
  have hΓ : ∀ t, qm G X (Γ t) = γ t := by
    intro t
    by_cases ht : t ∈ U
    · simp only [Γ, ht, if_true]
      obtain ⟨h1, h2, h3, h4⟩ := hC t ht
      exact (hF _ h1 h2 h3 h4).2 t (mem_connectedComponentIn ht)
    · simp only [Γ, ht, if_false, hr]
  refine ⟨Γ, continuous_iff_continuousAt.2 fun t => ?_, hΓ⟩
  by_cases ht : t ∈ U
  · obtain ⟨h1, h2, h3, h4⟩ := hC t ht
    have hn : connectedComponentIn U t ∈ 𝓝 t := h1.mem_nhds (mem_connectedComponentIn ht)
    refine ((hF _ h1 h2 h3 h4).1.continuousAt hn).congr ?_
    filter_upwards [hn] with s hs
    simp only [Γ, h4 hs, if_true, connectedComponentIn_eq hs]
  · have hmem : Γ t ∈ K := by
      by_contra h
      exact ht ⟨Γ t, h, hΓ t⟩
    rw [ContinuousAt, tendsto_nhds]
    intro W hW htW
    let W' : Set X := ⋂ g : G, (fun y => g • y) ⁻¹' W
    have hW' : IsOpen W' := isOpen_iInter_of_finite fun g => hW.preimage (continuous_const_smul g)
    have htW' : Γ t ∈ W' := by
      simp only [W', Set.mem_iInter, Set.mem_preimage]
      intro g; rw [hfix g _ hmem]; exact htW
    have h1 : γ ⁻¹' (qm G X '' W') ∈ 𝓝 t :=
      ((qm_open _ hW').preimage hγ).mem_nhds ⟨Γ t, htW', hΓ t⟩
    filter_upwards [h1] with s hs
    obtain ⟨y, hy, hys⟩ := hs
    rw [← hΓ s] at hys
    obtain ⟨g, hg⟩ := qm_eq.1 hys.symm
    rw [Set.mem_preimage, ← hg]
    exact Set.mem_iInter.1 hy g

lemma quotient_simplyConnected [SimplyConnectedSpace X] {K : Set X} (hKc : IsClosed K)
    (hKn : K.Nonempty) (hfix : ∀ g : G, ∀ y ∈ K, g • y = y)
    (hcov : IsCoveringMapOn (qm G X) (qm G X '' Kᶜ)) :
    SimplyConnectedSpace (Quotient (MulAction.orbitRel G X)) := by
  obtain ⟨x0, hx0⟩ := hKn
  have hloop : ∀ γ : Path (qm G X x0) (qm G X x0), γ.Homotopic (Path.refl _) := by
    intro γ
    obtain ⟨Γ, hΓc, hΓ⟩ := exists_lift hKc hfix hcov γ.extend γ.continuous_extend
    have hend : ∀ t : ℝ, γ.extend t = qm G X x0 → Γ t = x0 := by
      intro t ht
      rw [← hΓ t] at ht
      obtain ⟨g, hg⟩ := qm_eq.1 ht
      rw [← hg, hfix g _ hx0]
    let P : Path x0 x0 :=
      { toFun := fun t => Γ t
        continuous_toFun := hΓc.comp continuous_subtype_val
        source' := hend _ (by simp)
        target' := hend _ (by simp) }
    have h1 : P.Homotopic (Path.refl x0) := SimplyConnectedSpace.paths_homotopic _ _
    have h2 := h1.map ⟨qm G X, qm_cont⟩
    have h3 : P.map (ContinuousMap.mk (qm G X) qm_cont).continuous = γ := by
      ext t
      change qm G X (Γ t) = γ t
      rw [hΓ]; simp
    have h4 : (Path.refl x0).map (ContinuousMap.mk (qm G X) qm_cont).continuous =
        Path.refl (qm G X x0) := by
      ext t; rfl
    rw [h3, h4] at h2
    exact h2
  have hpc : PathConnectedSpace (Quotient (MulAction.orbitRel G X)) :=
    qm_surj.pathConnectedSpace qm_cont
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun y γ => ?_⟩
  let δ : Path (qm G X x0) y := PathConnectedSpace.somePath _ _
  have h1 := hloop ((δ.trans γ).trans δ.symm)
  rw [← Path.Homotopic.Quotient.eq] at h1 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h1 ⊢
  generalize Path.Homotopic.Quotient.mk δ = d at h1
  generalize Path.Homotopic.Quotient.mk γ = c at h1 ⊢
  have h2 : d.trans c = d := by
    calc d.trans c = ((d.trans c).trans d.symm).trans d := by simp
      _ = d := by rw [h1]; simp
  calc c = (d.symm.trans d).trans c := by simp
    _ = d.symm.trans (d.trans c) := by rw [Path.Homotopic.Quotient.trans_assoc]
    _ = Path.Homotopic.Quotient.refl y := by rw [h2]; simp

end Lift
/-! ## Linearization at a fixed point -/

/-- The model of the 4-sphere. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The model of the 2-sphere. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma linearize {G : Type} [Group G] [Fintype G] [MulAction G S4]
    (hs : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : S4 => g • y)) (x : S4)
    (hx : ∀ g : G, g • x = x) :
    ∃ (A : G → E4 →L[ℝ] E4) (Ψ : S4 → E4), A 1 = ContinuousLinearMap.id ℝ E4 ∧
      (∀ g h, A (g * h) = (A g).comp (A h)) ∧ (∀ g y, Ψ (g • y) = A g (Ψ y)) ∧ Ψ x = 0 ∧
      ContDiffAt ℝ ∞ (fun v => Ψ ((chartAt E4 x).symm v)) (chartAt E4 x x) ∧
      HasFDerivAt (fun v => Ψ ((chartAt E4 x).symm v)) (ContinuousLinearMap.id ℝ E4)
        (chartAt E4 x x) := by
  set φ := chartAt E4 x with hφ
  set a : E4 := φ x with ha
  have hxs : x ∈ φ.source := mem_chart_source E4 x
  have hat : a ∈ φ.target := φ.map_source hxs
  have hsa : φ.symm a = x := φ.left_inv hxs
  let T : G → E4 → E4 := fun g v => φ (g • φ.symm v)
  have hc1' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ.symm φ.target := contMDiffOn_chart_symm
  have hc1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ.symm a := hc1'.contMDiffAt (φ.open_target.mem_nhds hat)
  have hc2' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ φ.source := contMDiffOn_chart
  have hc2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ x := hc2'.contMDiffAt (φ.open_source.mem_nhds hxs)
  have hgs : ∀ g : G, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun v => g • φ.symm v) a := fun g =>
    (hs g).contMDiffAt.comp a hc1
  have hgx : ∀ g : G, g • φ.symm a = x := fun g => by rw [hsa, hx]
  have hT : ∀ g, ContDiffAt ℝ ∞ (T g) a := fun g => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact hc2.comp_of_eq (hgs g) (hgx g)
  have hTa : ∀ g, T g a = a := fun g => by
    change φ (g • φ.symm a) = a
    rw [hgx]
  have hev : ∀ g : G, ∀ᶠ v in 𝓝 a, g • φ.symm v ∈ φ.source := fun g =>
    (hgs g).continuousAt.eventually_mem (φ.open_source.mem_nhds (by rw [hgx]; exact hxs))
  have hcomp : ∀ g h, T (g * h) =ᶠ[𝓝 a] T g ∘ T h := fun g h => by
    filter_upwards [hev h] with v hv
    simp only [T, Function.comp, φ.left_inv hv, mul_smul]
  let A : G → E4 →L[ℝ] E4 := fun g => fderiv ℝ (T g) a
  have hA : ∀ g, HasFDerivAt (T g) (A g) a := fun g =>
    ((hT g).differentiableAt (by simp)).hasFDerivAt
  have hAmul : ∀ g h, A (g * h) = (A g).comp (A h) := fun g h => by
    have h1 : HasFDerivAt (T g) (A g) (T h a) := by rw [hTa]; exact hA g
    exact (hA (g * h)).unique ((h1.comp a (hA h)).congr_of_eventuallyEq (hcomp g h))
  have hA1 : A 1 = ContinuousLinearMap.id ℝ E4 := by
    refine (hA 1).unique ((hasFDerivAt_id a).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_target.mem_nhds hat] with v hv
    simp only [T, one_smul, φ.right_inv hv, id]
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let Ψ : S4 → E4 := fun y => (Fintype.card G : ℝ)⁻¹ • ∑ g : G, A g⁻¹ (φ (g • y) - a)
  refine ⟨A, Ψ, hA1, hAmul, ?_, ?_, ?_, ?_⟩
  · intro h y
    simp only [Ψ, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, mul_smul]
    rw [← ContinuousLinearMap.comp_apply, ← hAmul, mul_inv_cancel_left]
  · simp only [Ψ, hx, ← ha, sub_self, map_zero, Finset.sum_const_zero, smul_zero]
  · refine ContDiffAt.const_smul _ (ContDiffAt.sum fun g _ => ?_)
    exact (A g⁻¹).contDiff.contDiffAt.comp a ((hT g).sub contDiffAt_const)
  · have h1 : ∀ g : G, HasFDerivAt (fun v => A g⁻¹ (T g v - a)) ((A g⁻¹).comp (A g)) a :=
      fun g => (A g⁻¹).hasFDerivAt.comp a ((hA g).sub_const a)
    have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun g _ => h1 g).const_smul
      (Fintype.card G : ℝ)⁻¹
    have h3 : (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (A g⁻¹).comp (A g) = ContinuousLinearMap.id ℝ E4 := by
      rw [Finset.sum_congr rfl fun g _ => by rw [← hAmul, inv_mul_cancel, hA1], Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [h3] at h2
    exact h2

/-- The inverse function theorem on the sphere. -/
lemma exists_coord (x : S4) (Ψ : S4 → E4)
    (h1 : ContDiffAt ℝ ∞ (fun v => Ψ ((chartAt E4 x).symm v)) (chartAt E4 x x))
    (h2 : HasFDerivAt (fun v => Ψ ((chartAt E4 x).symm v)) (ContinuousLinearMap.id ℝ E4)
      (chartAt E4 x x)) :
    ∃ e : OpenPartialHomeomorph S4 E4, x ∈ e.source ∧ ∀ y ∈ e.source, e y = Ψ y := by
  have h2' : HasFDerivAt (fun v => Ψ ((chartAt E4 x).symm v))
    ((ContinuousLinearEquiv.refl ℝ E4 : E4 ≃L[ℝ] E4) : E4 →L[ℝ] E4) (chartAt E4 x x) := h2
  let e1 := h1.toOpenPartialHomeomorph _ h2' (by simp)
  have he1 : ∀ v, e1 v = Ψ ((chartAt E4 x).symm v) := fun v => rfl
  refine ⟨(chartAt E4 x).trans e1, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E4 x, h1.mem_toOpenPartialHomeomorph_source h2' (by simp)⟩
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    rw [OpenPartialHomeomorph.coe_trans, Function.comp, he1, (chartAt E4 x).left_inv hy.1]

/-- A linear subspace which is locally parametrized by a plane has dimension 2. -/
lemma finrank_of_param (V : Submodule ℝ E4) (k : E2 → E4) (b : E2) (hk : ContDiffAt ℝ 1 k b)
    (hinj : Function.Injective (fderiv ℝ k b)) (hV : ∀ v, k v ∈ V)
    (hsurj : ∀ B ∈ 𝓝 b, ∃ O ∈ 𝓝 (0 : E4), (V : Set E4) ∩ O ⊆ k '' B) :
    Module.finrank ℝ V = 2 := by
  apply le_antisymm
  · obtain ⟨u, hu, hku⟩ := hk.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨O, hO, hOk⟩ := hsurj _ (Metric.ball_mem_nhds b hr)
    have h1 : dimH (k '' Metric.ball b r) ≤ dimH (Metric.ball b r) :=
      (hku.mono hru).dimH_image_le (convex_ball b r) subset_rfl
    have h2 : dimH (Metric.ball b r) = (2 : ℕ) := by
      rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds b hr), finrank_euclideanSpace_fin]
    have h3 : dimH ((V.subtypeₗᵢ : V → E4) ⁻¹' O) = Module.finrank ℝ V :=
      Real.dimH_of_mem_nhds (x := (0 : V))
        (V.subtypeₗᵢ.continuous.continuousAt.preimage_mem_nhds (by simpa using hO))
    have h4 : (V.subtypeₗᵢ : V → E4) '' ((V.subtypeₗᵢ : V → E4) ⁻¹' O) ⊆ k '' Metric.ball b r := by
      rintro _ ⟨v, hv, rfl⟩
      exact hOk ⟨v.2, hv⟩
    have h5 := dimH_mono h4
    rw [V.subtypeₗᵢ.isometry.dimH_image, h3] at h5
    have h6 := h5.trans (h1.trans h2.le)
    exact_mod_cast h6
  · have hd : HasFDerivAt k (fderiv ℝ k b) b := (hk.differentiableAt (by simp)).hasFDerivAt
    have hmem : ∀ u, fderiv ℝ k b u ∈ V := by
      intro u
      rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro w hw
      have h1 : HasFDerivAt (fun v => innerSL ℝ w (k v)) ((innerSL ℝ w).comp (fderiv ℝ k b)) b :=
        (innerSL ℝ w).hasFDerivAt.comp b hd
      have h2 : (fun v => innerSL ℝ w (k v)) = fun _ => (0 : ℝ) := by
        ext v
        rw [innerSL_apply_apply, real_inner_comm]
        exact (Submodule.mem_orthogonal V w).1 hw _ (hV v)
      rw [h2] at h1
      have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) b)
      have h4 := congrArg (fun L : E2 →L[ℝ] ℝ => L u) h3
      simpa using h4
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := ((fderiv ℝ k b : E2 →ₗ[ℝ] E4).codRestrict V hmem)) (fun u v huv => hinj (by
        simpa using congrArg Subtype.val huv))
    rwa [finrank_euclideanSpace_fin] at h
/-! ## The linear model -/

section Linear

variable {G : Type} [Group G] [Fintype G]

lemma normal_form (A : G → E4 →L[ℝ] E4) (h1 : A 1 = ContinuousLinearMap.id ℝ E4)
    (hmul : ∀ g h, A (g * h) = (A g).comp (A h)) (V : Submodule ℝ E4)
    (hV : ∀ v, v ∈ V ↔ ∀ g, A g v = v) (hVs : ∀ g, g ≠ 1 → ∀ v, A g v = v → v ∈ V)
    (hVd : Module.finrank ℝ V = 2) :
    ∃ (L : E4 ≃L[ℝ] ℂ × ℂ) (c : G → ℂ), (∀ g v, L (A g v) = ((L v).1, c g * (L v).2)) ∧
      Function.Injective c ∧ c 1 = 1 ∧ ∀ g, c g ^ Fintype.card G = 1 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : ∀ g h v, A g (A h v) = A (g * h) v := fun g h v => by rw [hmul]; rfl
  have h1' : ∀ v, A 1 v = v := fun v => by rw [h1]; rfl
  let P : E4 →ₗ[ℝ] E4 := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (A g : E4 →ₗ[ℝ] E4)
  have hP : ∀ v, P v = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, A g v := fun v => by
    simp [P, LinearMap.sum_apply]
  have hPA : ∀ h v, P (A h v) = P v := fun h v => by
    rw [hP, hP]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by rw [hm]; rfl
  have hAP : ∀ h v, A h (P v) = P v := fun h v => by
    rw [hP, map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by rw [hm]; rfl
  have hproj : LinearMap.IsProj V P := by
    refine ⟨fun v => (hV _).2 fun g => hAP g v, fun v hv => ?_⟩
    rw [hP, Finset.sum_congr rfl fun g _ => (hV v).1 hv g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hc : IsCompl V (LinearMap.ker P) := hproj.isCompl
  set W := LinearMap.ker P with hW
  have hWd : Module.finrank ℝ W = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [hVd, finrank_euclideanSpace_fin] at this
    omega
  have hWA : ∀ g, ∀ w ∈ W, A g w ∈ W := fun g w hw => by
    rw [hW, LinearMap.mem_ker, hPA]; exact hw
  -- the action on the complement
  let B : G → W ≃ₗ[ℝ] W := fun g =>
    { toFun := fun w => ⟨A g w, hWA g w w.2⟩
      map_add' := fun u v => Subtype.ext (by simp)
      map_smul' := fun r v => Subtype.ext (by simp)
      invFun := fun w => ⟨A g⁻¹ w, hWA g⁻¹ w w.2⟩
      left_inv := fun w => Subtype.ext (by simp [hm, h1'])
      right_inv := fun w => Subtype.ext (by simp [hm, h1']) }
  have hB : ∀ g w, ((B g w : W) : E4) = A g w := fun g w => rfl
  have hfixB : ∀ g, g ≠ 1 → ∀ w : W, B g w = w → w = 0 := fun g hg w hw => by
    have h2 : (w : E4) ∈ V := hVs g hg _ (by rw [← hB, hw])
    exact Subtype.ext ((Submodule.disjoint_def.1 hc.disjoint) _ h2 w.2)
  -- an invariant norm on the complement
  let S : W →ₗ[ℝ] PiLp 2 (fun _ : G => E4) :=
    { toFun := fun w => WithLp.toLp 2 fun g => A g w
      map_add' := fun u v => by ext g; simp
      map_smul' := fun r v => by ext g; simp }
  have hSa : ∀ w g, S w g = A g w := fun w g => rfl
  have hSi : Function.Injective S := fun u v huv => by
    have h2 : S u 1 = S v 1 := by rw [huv]
    rw [hSa, hSa, h1', h1'] at h2
    exact Subtype.ext h2
  have hSB : ∀ h w, ‖S (B h w)‖ = ‖S w‖ := fun h w => by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => by
      rw [hSa, hSa, hB, hm]; rfl
  have hRd : Module.finrank ℝ (LinearMap.range S) = 2 := by
    rw [LinearMap.finrank_range_of_inj hSi, hWd]
  let U0 : LinearMap.range S ≃ₗᵢ[ℝ] ℂ :=
    (stdOrthonormalBasis ℝ (LinearMap.range S)).equiv Complex.orthonormalBasisOneI (finCongr hRd)
  let U : W ≃ₗ[ℝ] ℂ := (LinearEquiv.ofInjective S hSi).trans U0.toLinearEquiv
  have hUn : ∀ w, ‖U w‖ = ‖S w‖ := fun w => U0.norm_map (LinearEquiv.ofInjective S hSi w)
  let M : G → ℂ ≃ₗᵢ[ℝ] ℂ := fun g =>
    { toLinearEquiv := (U.symm.trans (B g)).trans U
      norm_map' := fun z => by
        change ‖U (B g (U.symm z))‖ = ‖z‖
        rw [hUn, hSB, ← hUn, LinearEquiv.apply_symm_apply] }
  have hM : ∀ g w, M g (U w) = U (B g w) := fun g w => by
    change U (B g (U.symm (U w))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hrot : ∀ g, ∃ c : ℂ, ∀ w, U (B g w) = c * U w := by
    intro g
    by_cases hg : g = 1
    · refine ⟨1, fun w => ?_⟩
      have : B g w = w := Subtype.ext (by rw [hB, hg, h1'])
      rw [this, one_mul]
    · obtain ⟨a, ha | ha⟩ := linear_isometry_complex (M g)
      · refine ⟨a, fun w => ?_⟩
        rw [← hM, ha, rotation_apply]
      · exfalso
        have hMz : ∀ z, M g z = a * (starRingEnd ℂ) z := fun z => by
          rw [ha]; simp [rotation_apply]
        have haa : (a : ℂ) * (starRingEnd ℂ) (a : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        obtain ⟨z, hz0, hz⟩ : ∃ z : ℂ, z ≠ 0 ∧ (a : ℂ) * (starRingEnd ℂ) z = z := by
          by_cases h2 : (1 : ℂ) + a = 0
          · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
            rw [eq_neg_of_add_eq_zero_right h2, Complex.conj_I]; ring
          · refine ⟨1 + a, h2, ?_⟩
            rw [map_add, map_one, mul_add, haa]; ring
        have h3 := hM g (U.symm z)
        rw [LinearEquiv.apply_symm_apply, hMz, hz] at h3
        have h4 := hfixB g hg (U.symm z) (U.injective (by
          rw [← h3, LinearEquiv.apply_symm_apply]))
        exact hz0 (by simpa using h4)
  choose c hcU using hrot
  let w1 : W := U.symm 1
  have hw1 : U w1 = 1 := U.apply_symm_apply 1
  have hc1 : ∀ g, U (B g w1) = c g := fun g => by rw [hcU, hw1, mul_one]
  have hcm : ∀ g h, c (g * h) = c g * c h := fun g h => by
    rw [← hc1 (g * h), ← hc1 h, ← hcU]
    congr 1
    exact Subtype.ext (by rw [hB, hB, hB, hm])
  have hcone : c 1 = 1 := by
    rw [← hc1, ← hw1]
    congr 1
    exact Subtype.ext (by rw [hB, h1'])
  let C : G →* ℂ := { toFun := c, map_one' := hcone, map_mul' := hcm }
  have hCinj : Function.Injective c := by
    intro g h hgh
    by_contra hne
    have h2 : c (h⁻¹ * g) = 1 := by rw [hcm, hgh, ← hcm, inv_mul_cancel, hcone]
    have h3 : B (h⁻¹ * g) w1 = w1 := U.injective (by rw [hc1, h2, hw1])
    have h4 := hfixB _ (fun h5 => hne (inv_mul_eq_one.1 h5).symm) w1 h3
    rw [h4, map_zero] at hw1
    exact zero_ne_one hw1
  let UV : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [hVd, Complex.finrank_real_complex])
  let Q := Submodule.prodEquivOfIsCompl V W hc
  let L0 : E4 ≃ₗ[ℝ] ℂ × ℂ := Q.symm.trans (UV.prodCongr U)
  have hL0 : ∀ (v : V) (w : W), L0 ((v : E4) + w) = (UV v, U w) := fun v w => by
    have h2 : (v : E4) + w = Q (v, w) := by simp [Q]
    rw [h2]
    change (UV.prodCongr U) (Q.symm (Q (v, w))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  refine ⟨L0.toContinuousLinearEquiv, c, fun g x => ?_, hCinj, hcone, fun g => ?_⟩
  · obtain ⟨⟨v, w⟩, rfl⟩ := Q.surjective x
    have h2 : Q (v, w) = (v : E4) + w := by simp [Q]
    have h3 : A g ((v : E4) + w) = (v : E4) + (B g w : W) := by
      rw [map_add, (hV _).1 v.2 g, hB]
    rw [h2]
    change L0 (A g ((v : E4) + w)) = ((L0 ((v : E4) + w)).1, c g * (L0 ((v : E4) + w)).2)
    rw [h3, hL0, hL0, hcU]
  · change C g ^ Fintype.card G = 1
    rw [← map_pow, pow_card_eq_one, map_one]

end Linear
/-! ## Local model of the quotient near the fixed sphere -/

lemma isOpenMap_pow_complex {n : ℕ} (hn : n ≠ 0) : IsOpenMap fun z : ℂ => z ^ n := by
  have h : AnalyticOnNhd ℂ (fun z : ℂ => z ^ n) Set.univ := fun z _ => analyticAt_id.pow n
  rcases h.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
  · exfalso
    have h0 := hw 0
    have h1 := hw 1
    simp only [zero_pow hn, one_pow] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  · exact h

/-- `|G|` distinct roots of unity of order `|G|` are all of them. -/
lemma exists_root {G : Type} [Group G] [Fintype G] (c : G → ℂ) (hc : Function.Injective c)
    (hcp : ∀ g, c g ^ Fintype.card G = 1) (hc1 : c 1 = 1) (z w : ℂ)
    (h : z ^ Fintype.card G = w ^ Fintype.card G) : ∃ g, c g * z = w := by
  classical
  have hn : 0 < Fintype.card G := Fintype.card_pos
  by_cases hz : z = 0
  · subst hz
    rw [zero_pow hn.ne'] at h
    exact ⟨1, by rw [mul_zero, eq_comm]; exact (pow_eq_zero_iff hn.ne').1 h.symm⟩
  · have h1 : Finset.univ.image c ⊆ Polynomial.nthRootsFinset (Fintype.card G) (1 : ℂ) := by
      intro y hy
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact (Polynomial.mem_nthRootsFinset hn _).2 (hcp g)
    have h2 : (Polynomial.nthRootsFinset (Fintype.card G) (1 : ℂ)).card ≤
        (Finset.univ.image c).card := by
      rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Polynomial.nthRootsFinset]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    have h3 : w / z ∈ Finset.univ.image c := by
      rw [Finset.eq_of_subset_of_card_le h1 h2]
      refine (Polynomial.mem_nthRootsFinset hn _).2 ?_
      rw [div_pow, ← h, div_self (pow_ne_zero _ hz)]
    obtain ⟨g, -, hg⟩ := Finset.mem_image.1 h3
    exact ⟨g, by rw [hg, div_mul_cancel₀ _ hz]⟩

/-- Linear coordinates near a point of the fixed sphere. -/
lemma exists_model {G : Type} [Group G] [Fintype G] [Nontrivial G] [MulAction G S4]
    (hs : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : S4 => g • y)) {K : Set S4}
    (hKs : IsSmoothTwoSphere K) (hK : ∀ g : G, g ≠ 1 → MulAction.fixedBy S4 g = K)
    (hfix : ∀ g : G, ∀ y ∈ K, g • y = y) (x : S4) (hx : x ∈ K) :
    ∃ (T : S4 → ℂ × ℂ) (c : G → ℂ) (e : OpenPartialHomeomorph S4 (ℂ × ℂ)),
      (∀ g y, T (g • y) = ((T y).1, c g * (T y).2)) ∧ Function.Injective c ∧
      c 1 = 1 ∧ (∀ g, c g ^ Fintype.card G = 1) ∧ x ∈ e.source ∧ (∀ y ∈ e.source, e y = T y) ∧
      ∀ g : G, ∀ y ∈ e.source, g • y ∈ e.source := by
  obtain ⟨f, hf, hfi, hfd, hfr⟩ := hKs
  rw [← hfr] at hx
  obtain ⟨s0, rfl⟩ := hx
  have hfK : ∀ s, f s ∈ K := fun s => hfr ▸ Set.mem_range_self s
  obtain ⟨A, Ψ, hA1, hAmul, hAΨ, hΨ0, hΨc, hΨd⟩ := linearize hs (f s0) (fun g => hfix g _ (hfK s0))
  obtain ⟨e0, he0, he0Ψ⟩ := exists_coord (f s0) Ψ hΨc hΨd
  let N : Set S4 := ⋂ g : G, (fun y => g • y) ⁻¹' e0.source
  have hNo : IsOpen N := isOpen_iInter_of_finite fun g => e0.open_source.preimage (hs g).continuous
  have hNmem : ∀ y, y ∈ N ↔ ∀ g : G, g • y ∈ e0.source := fun y => by simp [N]
  have hNs : N ⊆ e0.source := fun y hy => by simpa using (hNmem y).1 hy 1
  have hNx : f s0 ∈ N := (hNmem _).2 fun g => by rw [hfix g _ (hfK s0)]; exact he0
  have hNi : ∀ g : G, ∀ y ∈ N, g • y ∈ N := fun g y hy => (hNmem _).2 fun h => by
    rw [← mul_smul]; exact (hNmem y).1 hy _
  have hinj : ∀ y ∈ N, ∀ z ∈ N, Ψ y = Ψ z → y = z := fun y hy z hz h =>
    e0.injOn (hNs hy) (hNs hz) (by rw [he0Ψ y (hNs hy), he0Ψ z (hNs hz), h])
  have hfixed : ∀ g : G, ∀ y ∈ N, A g (Ψ y) = Ψ y → g • y = y := fun g y hy h =>
    hinj _ (hNi g y hy) _ hy (by rw [hAΨ, h])
  have himg : ∀ N1 : Set S4, IsOpen N1 → f s0 ∈ N1 → e0 '' (N ∩ N1) ∈ 𝓝 (0 : E4) := by
    intro N1 hN1 hx1
    refine (e0.isOpen_image_of_subset_source (hNo.inter hN1)
      (Set.inter_subset_left.trans hNs)).mem_nhds ⟨f s0, ⟨hNx, hx1⟩, ?_⟩
    rw [he0Ψ _ he0, hΨ0]
  let V : Submodule ℝ E4 :=
    { carrier := {v | ∀ g, A g v = v}
      add_mem' := fun {u v} hu hv g => by rw [map_add, hu g, hv g]
      zero_mem' := fun g => map_zero _
      smul_mem' := fun r v hv g => by rw [map_smul, hv g] }
  have hV : ∀ v, v ∈ V ↔ ∀ g, A g v = v := fun v => Iff.rfl
  have hVs : ∀ g, g ≠ 1 → ∀ v, A g v = v → v ∈ V := by
    intro g hg v hv
    have ht : Filter.Tendsto (fun r : ℝ => r • v) (𝓝[≠] 0) (𝓝 (0 : E4)) := by
      have : Continuous fun r : ℝ => r • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((ht.eventually_mem (himg _ isOpen_univ trivial)).and
      self_mem_nhdsWithin).exists
    obtain ⟨y, ⟨hy, -⟩, hyr⟩ := hr
    rw [he0Ψ y (hNs hy)] at hyr
    have h1 : g • y = y := hfixed g y hy (by rw [hyr, map_smul, hv])
    have h2 : y ∈ K := by rw [← hK g hg]; exact h1
    intro h
    have h3 := hAΨ h y
    rw [hfix h y h2, hyr, map_smul] at h3
    exact (smul_right_injective E4 hr0 h3).symm
  have hVd : Module.finrank ℝ V = 2 := by
    let φ := chartAt E4 (f s0)
    let τ := chartAt E2 s0
    have hτs : s0 ∈ τ.source := mem_chart_source E2 s0
    have hτt : τ s0 ∈ τ.target := τ.map_source hτs
    have hτi : τ.symm (τ s0) = s0 := τ.left_inv hτs
    have hc1' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ τ.symm τ.target := contMDiffOn_chart_symm
    have hc1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ τ.symm (τ s0) :=
      hc1'.contMDiffAt (τ.open_target.mem_nhds hτt)
    have hc2' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ φ.source := contMDiffOn_chart
    have hc2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ (f s0) :=
      hc2'.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source E4 _))
    have hc3 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun v => f (τ.symm v)) (τ s0) :=
      hf.contMDiffAt.comp _ hc1
    let w : E2 → E4 := fun v => φ (f (τ.symm v))
    have hwb : w (τ s0) = φ (f s0) := by simp only [w, hτi]
    have hw : ContDiffAt ℝ ∞ w (τ s0) := by
      rw [← contMDiffAt_iff_contDiffAt]
      exact hc2.comp_of_eq hc3 (by rw [hτi])
    have hwd : HasFDerivAt w (fderiv ℝ w (τ s0)) (τ s0) :=
      (hw.differentiableAt (by simp)).hasFDerivAt
    have hwi : Function.Injective (fderiv ℝ w (τ s0)) := by
      have h1 : HasFDerivWithinAt w (mfderiv (𝓡 2) (𝓡 4) f s0 : E2 →L[ℝ] E4)
          (Set.range (𝓡 2)) (τ s0) := (hf.mdifferentiable (by simp) s0).hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ] at h1
      have h2 : ∀ D : E2 →L[ℝ] E4, HasFDerivWithinAt w D Set.univ (τ s0) →
          fderiv ℝ w (τ s0) = D := fun D hD => (hasFDerivWithinAt_univ.1 hD).fderiv
      rw [h2 _ h1]
      exact hfd s0
    let k : E2 → E4 := fun v => Ψ (f (τ.symm v))
    have hkw : k =ᶠ[𝓝 (τ s0)] (fun v => Ψ (φ.symm v)) ∘ w := by
      have h1 : ∀ᶠ v in 𝓝 (τ s0), f (τ.symm v) ∈ φ.source :=
        hc3.continuousAt.eventually_mem (φ.open_source.mem_nhds (by
          rw [hτi]; exact mem_chart_source E4 _))
      filter_upwards [h1] with v hv
      simp only [k, w, Function.comp, φ.left_inv hv]
    have hkd : HasFDerivAt k (fderiv ℝ w (τ s0)) (τ s0) := by
      have h1 : HasFDerivAt (fun v => Ψ (φ.symm v)) (ContinuousLinearMap.id ℝ E4) (w (τ s0)) := by
        rw [hwb]; exact hΨd
      have h2 := (h1.comp _ hwd).congr_of_eventuallyEq hkw
      rwa [ContinuousLinearMap.id_comp] at h2
    have hkc : ContDiffAt ℝ ∞ k (τ s0) := by
      have h1 : ContDiffAt ℝ ∞ (fun v => Ψ (φ.symm v)) (w (τ s0)) := by rw [hwb]; exact hΨc
      exact (h1.comp _ hw).congr_of_eventuallyEq hkw
    refine finrank_of_param V k (τ s0) (hkc.of_le (by simp)) (by rw [hkd.fderiv]; exact hwi)
      (fun v g => by rw [← hAΨ, hfix g _ (hfK _)]) ?_
    intro B hB
    have h1 : τ.source ∩ τ ⁻¹' B ∈ 𝓝 s0 :=
      Filter.inter_mem (τ.open_source.mem_nhds hτs) ((τ.continuousAt hτs).preimage_mem_nhds hB)
    rw [(hf.continuous.isClosedEmbedding hfi).isInducing.nhds_eq_comap] at h1
    obtain ⟨N1, hN1, hN1s⟩ := h1
    refine ⟨_, himg (interior N1) isOpen_interior (mem_interior_iff_mem_nhds.2 hN1), ?_⟩
    rintro v ⟨hv, y, ⟨hyN, hy1⟩, hyv⟩
    rw [he0Ψ y (hNs hyN)] at hyv
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h2 : y ∈ K := by
      rw [← hK g hg]
      exact hfixed g y hyN (by rw [hyv]; exact hv g)
    rw [← hfr] at h2
    obtain ⟨s, rfl⟩ := h2
    obtain ⟨h3, h4⟩ := hN1s (show f s ∈ N1 from interior_subset hy1)
    exact ⟨τ s, h4, by simp only [k, τ.left_inv h3, hyv]⟩
  obtain ⟨L, c, hL, hci, hc1, hcp⟩ := normal_form A hA1 hAmul V hV hVs hVd
  refine ⟨fun y => L (Ψ y), c, (e0.restrOpen N hNo).transHomeomorph L.toHomeomorph, ?_, hci, hc1, hcp,
    ⟨he0, hNx⟩, ?_, ?_⟩
  · intro g y
    simp only [hAΨ, hL]
  · intro y hy
    change L (e0 y) = L (Ψ y)
    rw [he0Ψ y hy.1]
  · intro g y hy
    exact ⟨hNs (hNi g y hy.2), hNi g y hy.2⟩

/-- The branched chart. -/
lemma branch_chart {G : Type} [Group G] [Fintype G] [Nontrivial G] [MulAction G S4]
    [ContinuousConstSMul G S4]
    (hs : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : S4 => g • y)) {K : Set S4}
    (hKs : IsSmoothTwoSphere K) (hK : ∀ g : G, g ≠ 1 → MulAction.fixedBy S4 g = K)
    (hfix : ∀ g : G, ∀ y ∈ K, g • y = y) (x : S4) (hx : x ∈ K) :
    ∃ (e : OpenPartialHomeomorph S4 (ℂ × ℂ)) (e' : OpenPartialHomeomorph (OrbitSpace G) (ℂ × ℂ)),
      x ∈ e.source ∧ e'.source = qm G S4 '' e.source ∧
      (∀ y ∈ e.source, y ∈ K ↔ (e y).2 = 0) ∧
      ∀ y ∈ e.source, e' (qm G S4 y) = ((e y).1, (e y).2 ^ Fintype.card G) := by
  obtain ⟨T, c, e, hT, hci, hc1, hcp, hxe, heT, hinv⟩ := exists_model hs hKs hK hfix x hx
  have hn : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hinj : ∀ y ∈ e.source, ∀ z ∈ e.source, T y = T z → y = z := fun y hy z hz h =>
    e.injOn hy hz (by rw [heT y hy, heT z hz, h])
  let m : ℂ × ℂ → ℂ × ℂ := fun a => (a.1, a.2 ^ Fintype.card G)
  have hmc : Continuous m := by fun_prop
  have hmo : IsOpenMap m := IsOpenMap.id.prodMap (isOpenMap_pow_complex hn)
  let H : OrbitSpace G → ℂ × ℂ := Quotient.lift (fun y => m (T y)) (by
    intro y z hyz
    obtain ⟨g, hg⟩ := qm_eq.1 (Quotient.sound hyz : qm G S4 y = qm G S4 z)
    rw [← hg]
    simp only [m, hT, mul_pow, hcp, one_mul])
  have hH : ∀ y, H (qm G S4 y) = m (T y) := fun y => rfl
  have hmaps : IsOpen (qm G S4 '' e.source) := qm_open _ e.open_source
  have hHinj : Set.InjOn H (qm G S4 '' e.source) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    rw [hH, hH] at h
    have h1 : (T y).1 = (T z).1 := by
      have h0 := congrArg Prod.fst h
      exact h0
    have h2 : (T y).2 ^ Fintype.card G = (T z).2 ^ Fintype.card G := by
      have h0 := congrArg Prod.snd h
      exact h0
    obtain ⟨g, hg⟩ := exists_root c hci hcp hc1 _ _ h2
    have h3 : g • y = z := hinj _ (hinv g y hy) _ hz (by rw [hT, h1, hg])
    rw [← h3, qm_smul]
  have hHc : ContinuousOn H (qm G S4 '' e.source) := by
    rintro _ ⟨y, hy, rfl⟩
    apply ContinuousAt.continuousWithinAt
    have hq : IsOpenQuotientMap (qm G S4) := ⟨qm_surj, qm_cont, qm_open⟩
    rw [← hq.continuousAt_comp_iff]
    have h1 : ContinuousAt (fun y => m (e y)) y := hmc.continuousAt.comp (e.continuousAt hy)
    refine h1.congr ?_
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    rw [heT z hz]; rfl
  have hHo : ∀ O ⊆ qm G S4 '' e.source, IsOpen O → IsOpen (H '' O) := by
    intro O hO hOo
    have h1 : H '' O = m '' (e '' (e.source ∩ qm G S4 ⁻¹' O)) := by
      ext a
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hO hq
        exact ⟨e y, ⟨y, ⟨hy, hq⟩, rfl⟩, by rw [heT y hy, hH]⟩
      · rintro ⟨_, ⟨y, ⟨hy, hq⟩, rfl⟩, rfl⟩
        exact ⟨qm G S4 y, hq, by rw [heT y hy, hH]⟩
    rw [h1]
    exact hmo _ (e.isOpen_image_of_subset_source (e.open_source.inter (hOo.preimage qm_cont))
      Set.inter_subset_left)
  have : Nonempty (OrbitSpace G) := ⟨qm G S4 x⟩
  let p : PartialEquiv (OrbitSpace G) (ℂ × ℂ) :=
    Set.InjOn.toPartialEquiv H (qm G S4 '' e.source) hHinj
  have hpo : IsOpenMap (p.source.domRestrict p) := by
    intro O hO
    have h1 : p.source.domRestrict p '' O = H '' (Subtype.val '' O) := by
      rw [Set.image_image]; rfl
    rw [h1]
    refine hHo _ ?_ (hmaps.isOpenMap_subtype_val O hO)
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  refine ⟨e, OpenPartialHomeomorph.ofContinuousOpenRestrict p hHc hpo hmaps, hxe, rfl, ?_, ?_⟩
  · intro y hy
    rw [heT y hy]
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    constructor
    · intro hyK
      have h1 := hT g y
      rw [hfix g y hyK] at h1
      have h2 : (T y).2 = c g * (T y).2 := congrArg Prod.snd h1
      have h3 : (c g - 1) * (T y).2 = 0 := by linear_combination -h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (hci ((sub_eq_zero.1 h4).trans hc1.symm)) hg
      · exact h4
    · intro h0
      rw [← hK g hg]
      refine hinj _ (hinv g y hy) _ hy ?_
      rw [hT]
      exact Prod.ext rfl (by rw [h0, mul_zero])
  · intro y hy
    change H (qm G S4 y) = _
    rw [hH, heT y hy]

/-! ## The main theorem -/

lemma solution_aux {G : Type} [Group G] [Fintype G] [Nontrivial G] [MulAction G S4] {K : Set S4}
    (hs : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : S4 => g • y))
    (hKs : IsSmoothTwoSphere K) (hK : ∀ g : G, g ≠ 1 → MulAction.fixedBy S4 g = K) :
    CompactSpace (OrbitSpace G) ∧ SimplyConnectedSpace (OrbitSpace G) ∧
      IsTopologicalFourManifold (OrbitSpace G) ∧ IsBranchedAlong G K := by
  have hcs : ContinuousConstSMul G S4 := ⟨fun g => (hs g).continuous⟩
  have hfix : ∀ g : G, ∀ y ∈ K, g • y = y := by
    intro g y hy
    by_cases hg : g = 1
    · rw [hg, one_smul]
    · rw [← hK g hg] at hy; exact hy
  have hKc : IsClosed K := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    rw [← hK g hg]
    exact isClosed_eq (hs g).continuous continuous_id
  have hKn : K.Nonempty := by
    obtain ⟨f, -, -, -, hfr⟩ := hKs
    have : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    rw [← hfr]; exact Set.range_nonempty f
  have hcov := qm_covering hK
  have hchart := branch_chart hs hKs hK hfix
  refine ⟨Quotient.compactSpace, quotient_simplyConnected hKc hKn hfix hcov,
    ⟨inferInstance, ContinuousConstSMul.secondCountableTopology, ?_⟩, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨y, rfl⟩ := qm_surj q
    by_cases hy : y ∈ K
    · obtain ⟨e, e', hye, he', -, -⟩ := hchart y hy
      let L : (ℂ × ℂ) ≃L[ℝ] E4 := ContinuousLinearEquiv.ofFinrankEq (by simp)
      refine ⟨e'.transHomeomorph L.toHomeomorph, ?_⟩
      change qm G S4 y ∈ e'.source
      rw [he']; exact ⟨y, hye, rfl⟩
    · obtain ⟨ε, hyε, hε⟩ := hcov.isLocalHomeomorphOn y ⟨y, hy, rfl⟩
      refine ⟨ε.symm.trans (chartAt E4 y), ?_⟩
      rw [OpenPartialHomeomorph.trans_source, hε]
      refine ⟨ε.map_source hyε, ?_⟩
      rw [Set.mem_preimage, ε.left_inv hyε]
      exact mem_chart_source E4 y
  · refine IsCoveringMapOn.mono hcov ?_
    intro q hq
    obtain ⟨y, rfl⟩ := qm_surj q
    exact ⟨y, fun hy => hq ⟨y, hy, rfl⟩, rfl⟩
  · intro y hy
    refine (Nat.card_congr (Equiv.ofBijective
      (fun g : G => (⟨g • y, qm_smul g y⟩ : proj G ⁻¹' {proj G y})) ⟨?_, ?_⟩)).symm
    · intro g h hgh
      have h1 : g • y = h • y := congrArg Subtype.val hgh
      by_contra hne
      apply hy
      rw [← hK (h⁻¹ * g) fun h5 => hne (inv_mul_eq_one.1 h5).symm]
      change (h⁻¹ * g) • y = y
      rw [mul_smul, h1, inv_smul_smul]
    · rintro ⟨z, hz⟩
      obtain ⟨g, hg⟩ := qm_eq.1 (show qm G S4 z = qm G S4 y from hz)
      exact ⟨g, Subtype.ext hg⟩
  · intro x hx
    rw [Nat.card_eq_fintype_card]
    exact hchart x hx

theorem OMA.solution : type_of% @OMA.S_mo_249486.main := by
  intro G _ _ _ K hs hKs h
  have := Fintype.ofFinite G
  rcases h with ⟨hp, hK⟩ | ⟨hG, hK⟩
  · have : Fact (Nat.card G).Prime := ⟨hp⟩
    have hG : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hp.one_lt
    refine solution_aux hs hKs fun g hg => ?_
    rw [← hK]
    ext y
    constructor
    · intro hy h
      have h1 : g ∈ MulAction.stabilizer G y := hy
      have h2 : Subgroup.zpowers g ≤ MulAction.stabilizer G y := by
        rw [Subgroup.zpowers_le]; exact h1
      rw [zpowers_eq_top_of_prime_card rfl hg] at h2
      exact h2 (Subgroup.mem_top h)
    · intro hy
      exact hy g
  · exact solution_aux hs hKs hK
