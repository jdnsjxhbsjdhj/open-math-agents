import OMAStatements.S_mo_117978

open OMA.S_mo_117978 CategoryTheory Filter Topology

namespace OMA.P117978

/-! ### The squaring map -/

theorem coc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
  rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

theorem sq_cont : Continuous sqMap := by
  refine OnePoint.continuous_map (continuous_pow 2) ?_
  rw [coc]
  exact tendsto_pow_cobounded_cobounded (by norm_num)

theorem neg_cont : Continuous negMap := by
  refine OnePoint.continuous_map continuous_neg ?_
  rw [coc]
  exact tendsto_neg_cobounded

theorem sq_surj : Function.Surjective sqMap := by
  intro b
  induction b using OnePoint.rec with
  | infty => exact ⟨OnePoint.infty, rfl⟩
  | coe z =>
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
    exact ⟨(w : OnePoint ℂ), by simp [sqMap, hw]⟩

theorem neg_neg' (a : OnePoint ℂ) : negMap (negMap a) = a := by
  induction a using OnePoint.rec with
  | infty => rfl
  | coe z => simp [negMap]

theorem fib (a b : OnePoint ℂ) : sqMap a = sqMap b ↔ b = a ∨ b = negMap a := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => simp [sqMap, negMap]
    | coe w => simp [sqMap, negMap]
  | coe z =>
    induction b using OnePoint.rec with
    | infty => simp [sqMap, negMap]
    | coe w =>
      simp only [sqMap, negMap, OnePoint.map_some, OnePoint.coe_eq_coe]
      rw [eq_comm]
      exact sq_eq_sq_iff_eq_or_eq_neg

theorem neg_fix (a : OnePoint ℂ) : negMap a = a ↔ a = ((0 : ℂ) : OnePoint ℂ) ∨ a = OnePoint.infty := by
  induction a using OnePoint.rec with
  | infty => simp [negMap]
  | coe z => simp [negMap, neg_eq_self]

theorem comp : CompactSpace FibreProduct := by
  have h : IsClosed {p : OnePoint ℂ × OnePoint ℂ | sqMap p.1 = sqMap p.2} :=
    isClosed_eq (sq_cont.comp continuous_fst) (sq_cont.comp continuous_snd)
  exact isCompact_iff_compactSpace.1 h.isCompact

/-! ### A map from the fibre product to the circle -/

/-- The height function, from `0` at `0` to `1` at infinity. -/
noncomputable def ht (a : OnePoint ℂ) : ℝ := a.elim 1 (fun z => 1 - (1 + ‖z‖)⁻¹)

theorem ht_cont : Continuous ht := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [coc]
    have h1 : Tendsto (fun z : ℂ => (1 + ‖z‖)) (Bornology.cobounded ℂ) atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_norm_cobounded_atTop
    have h2 := (tendsto_inv_atTop_zero.comp h1).const_sub (1 : ℝ)
    simpa [ht] using h2
  · have : Continuous fun z : ℂ => 1 - (1 + ‖z‖)⁻¹ := by
      refine continuous_const.sub (Continuous.inv₀ (by fun_prop) fun z => ?_)
      positivity
    exact this

/-- The map to the circle: half the height on the diagonal, minus half the height on the antidiagonal. -/
noncomputable def hm (p : FibreProduct) : AddCircle (1 : ℝ) := by
  classical
  exact if p.1.2 = p.1.1 then ((ht p.1.1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ((-(ht p.1.1 / 2) : ℝ) : AddCircle (1 : ℝ))

theorem hm_diag (p : FibreProduct) (h : p.1.2 = p.1.1) : hm p = ((ht p.1.1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  simp [hm, h]

theorem hm_anti (p : FibreProduct) (h : p.1.2 = negMap p.1.1) :
    hm p = ((-(ht p.1.1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
  by_cases h' : p.1.2 = p.1.1
  · rw [hm_diag p h']
    rcases (neg_fix p.1.1).1 (h.symm.trans h') with h0 | h0
    · rw [h0]; simp [ht]
    · rw [h0]
      have e : ht OnePoint.infty = 1 := rfl
      rw [e, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by norm_num⟩
  · simp [hm, h']

theorem hm_cont : Continuous hm := by
  have c1 : IsClosed {p : FibreProduct | p.1.2 = p.1.1} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) (continuous_fst.comp continuous_subtype_val)
  have c2 : IsClosed {p : FibreProduct | p.1.2 = negMap p.1.1} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val)
      (neg_cont.comp (continuous_fst.comp continuous_subtype_val))
  have hu : {p : FibreProduct | p.1.2 = p.1.1} ∪ {p : FibreProduct | p.1.2 = negMap p.1.1} = Set.univ := by
    ext p
    simpa using (fib p.1.1 p.1.2).1 p.2
  have hh : Continuous fun p : FibreProduct => ht p.1.1 / 2 :=
    (ht_cont.comp (continuous_fst.comp continuous_subtype_val)).div_const 2
  have q : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' 1
  rw [← continuousOn_univ, ← hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ c1 c2
  · exact (q.comp hh).continuousOn.congr fun p hp => hm_diag p hp
  · exact (q.comp hh.neg).continuousOn.congr fun p hp => hm_anti p hp

/-! ### The winding cochain -/

theorem lift_ex (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ x, ((F x : ℝ) : AddCircle (1 : ℝ)) = f x := by
  have hc : Convex ℝ (stdSimplex ℝ (Fin (n + 1))) := convex_stdSimplex ℝ _
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := hc.locallyPathConnectedSpace
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) := hc.contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
  obtain ⟨F, hF, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f
    (stdSimplex.vertex 0) e he
  exact ⟨F, fun x => congrFun hF.2 x⟩

theorem lift_uniq (n : ℕ) (F G : C(stdSimplex ℝ (Fin (n + 1)), ℝ))
    (h : ∀ x, ((F x : ℝ) : AddCircle (1 : ℝ)) = (G x : AddCircle (1 : ℝ))) (x y : stdSimplex ℝ (Fin (n + 1))) :
    F x - F y = G x - G y := by
  have e : (fun z => F z) = fun z => G z + (F y - G y) := by
    refine (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ y (by ring)
    funext z
    have h1 : ((F y - G y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h y, sub_self]
    change ((F z : ℝ) : AddCircle (1 : ℝ)) = ((G z + (F y - G y) : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, h1, add_zero, h z]
  have h2 : F x = G x + (F y - G y) := congrFun e x
  linarith

/-- The increment of a lift along a path. -/
noncomputable def wd (f : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ))) : ℝ :=
  (lift_ex 1 f).choose (stdSimplex.vertex 1) - (lift_ex 1 f).choose (stdSimplex.vertex 0)

theorem wd_eq (f : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ))) (F : C(stdSimplex ℝ (Fin 2), ℝ))
    (h : ∀ x, ((F x : ℝ) : AddCircle (1 : ℝ)) = f x) :
    wd f = F (stdSimplex.vertex 1) - F (stdSimplex.vertex 0) :=
  lift_uniq 1 _ _ (fun x => ((lift_ex 1 f).choose_spec x).trans (h x).symm) _ _

open Simplicial

/-- The singular simplicial set of the fibre product. -/
noncomputable abbrev T : SSet.{0} := TopCat.toSSet.obj (TopCat.of FibreProduct)

/-- The continuous map underlying a singular simplex. -/
noncomputable def un {n : ℕ} (x : T _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), FibreProduct) :=
  TopCat.toSSetObjEquiv (TopCat.of FibreProduct) (.op ⦋n⦌) x

/-- The singular simplex given by a continuous map. -/
noncomputable def mk {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), FibreProduct)) : T _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of FibreProduct) (.op ⦋n⦌)).symm f

theorem un_mk {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), FibreProduct)) : un (mk f) = f :=
  (TopCat.toSSetObjEquiv (TopCat.of FibreProduct) (.op ⦋n⦌)).apply_symm_apply f

theorem un_inj {n : ℕ} {x y : T _⦋n⦌} (h : un x = un y) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of FibreProduct) (.op ⦋n⦌)).injective h

theorem un_δ {n : ℕ} (i : Fin (n + 2)) (x : T _⦋n + 1⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    un (T.δ i x) t = un x (stdSimplex.map i.succAbove t) := rfl

/-- The winding cochain on singular paths of the fibre product. -/
noncomputable def w (x : T _⦋1⦌) : ℂ := (wd ((ContinuousMap.mk hm hm_cont).comp (un x)) : ℂ)

theorem w_cocycle (x : T _⦋2⦌) : w (T.δ 0 x) - w (T.δ 1 x) + w (T.δ 2 x) = 0 := by
  obtain ⟨F, hF⟩ := lift_ex 2 ((ContinuousMap.mk hm hm_cont).comp (un x))
  have key : ∀ i : Fin 3, w (T.δ i x) =
      ((F (stdSimplex.vertex (i.succAbove 1)) - F (stdSimplex.vertex (i.succAbove 0)) : ℝ) : ℂ) := by
    intro i
    unfold w
    rw [wd_eq _ (F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) (fun t => hF _)]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  rw [key 0, key 1, key 2]
  have a0 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have a1 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have a2 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have a3 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have a4 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have a5 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [a0, a1, a2, a3, a4, a5]
  push_cast
  ring

/-! ### The cycle -/

/-- A path from infinity to `0` in the Riemann sphere. -/
noncomputable def ray (s : ℝ) : OnePoint ℂ := by
  classical
  exact if s = 0 then OnePoint.infty else (((s : ℂ)⁻¹ - 1 : ℂ) : OnePoint ℂ)

theorem ray_cont : Continuous ray := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    have e : ray 0 = OnePoint.infty := by simp [ray]
    rw [ContinuousAt, e, ← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨?_, by rw [tendsto_pure_left]; intro u hu; rw [e]; exact mem_of_mem_nhds hu⟩
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
      tendsto_inv₀_nhdsNE_zero.comp h1
    have h3 : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ - 1) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded] at h2 ⊢
      refine tendsto_atTop_mono (f := fun t : ℝ => ‖(t : ℂ)⁻¹‖ - 1) (fun t => ?_)
        (tendsto_atTop_add_const_right _ _ h2)
      have := norm_sub_norm_le ((t : ℂ)⁻¹) 1
      simpa using this
    have h4 : Tendsto ((↑) : ℂ → OnePoint ℂ) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [OnePoint.nhds_infty_eq, coc]
      exact tendsto_map.mono_right le_sup_left
    refine (h4.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [ray, ht']
  · have h1 : ContinuousAt (fun t : ℝ => (((t : ℂ)⁻¹ - 1 : ℂ) : OnePoint ℂ)) s := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      refine ContinuousAt.sub (ContinuousAt.inv₀ Complex.continuous_ofReal.continuousAt ?_) continuousAt_const
      simpa using hs
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    have ht' : t ≠ 0 := ht
    simp [ray, ht']

theorem ray0 : ray 0 = OnePoint.infty := by simp [ray]
theorem ray1 : ray 1 = ((0 : ℂ) : OnePoint ℂ) := by simp [ray]

theorem coord_cont : Continuous fun t : stdSimplex ℝ (Fin 2) => ray (t 1) :=
  ray_cont.comp ((continuous_apply 1).comp continuous_subtype_val)

/-- The path on the diagonal. -/
noncomputable def p1 : C(stdSimplex ℝ (Fin 2), FibreProduct) :=
  ⟨fun t => ⟨(ray (t 1), ray (t 1)), rfl⟩, (coord_cont.prodMk coord_cont).subtype_mk _⟩

/-- The path on the antidiagonal. -/
noncomputable def p2 : C(stdSimplex ℝ (Fin 2), FibreProduct) :=
  ⟨fun t => ⟨(ray (t 1), negMap (ray (t 1))), (fib _ _).2 (Or.inr rfl)⟩,
    (coord_cont.prodMk (neg_cont.comp coord_cont)).subtype_mk _⟩

theorem v0 : (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1 = 0 := by simp
theorem v1 : (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 1 = 1 := by simp

theorem p_v (i : Fin 2) : p1 (stdSimplex.vertex i) = p2 (stdSimplex.vertex i) := by
  apply Subtype.ext
  have : negMap (ray ((stdSimplex.vertex (S := ℝ) i) 1)) = ray ((stdSimplex.vertex (S := ℝ) i) 1) := by
    rw [neg_fix]
    fin_cases i
    · right; exact (congrArg ray v0).trans ray0
    · left; exact (congrArg ray v1).trans ray1
  exact Prod.ext rfl this.symm

theorem face_eq (i : Fin 2) : T.δ i (mk p1 : T _⦋1⦌) = T.δ i (mk p2 : T _⦋1⦌) := by
  apply un_inj
  ext1 t
  rw [un_δ, un_δ, un_mk, un_mk]
  have ht : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [ht, stdSimplex.map_vertex]
  exact p_v _

theorem ht0 : ht ((0 : ℂ) : OnePoint ℂ) = 0 := by simp [ht]
theorem ht1 : ht OnePoint.infty = 1 := rfl

theorem w1 : w (mk p1) = -(1 / 2) := by
  unfold w
  rw [un_mk, wd_eq ((ContinuousMap.mk hm hm_cont).comp p1) ⟨fun t => ht (ray (t 1)) / 2, (ht_cont.comp coord_cont).div_const 2⟩
    (fun t => (hm_diag (p1 t) rfl).symm)]
  change ((ht (ray ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 1)) / 2
    - ht (ray ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1)) / 2 : ℝ) : ℂ) = _
  rw [v0, v1, ray0, ray1, ht0, ht1]
  norm_num

theorem w2 : w (mk p2) = 1 / 2 := by
  unfold w
  rw [un_mk, wd_eq ((ContinuousMap.mk hm hm_cont).comp p2) ⟨fun t => -(ht (ray (t 1)) / 2), ((ht_cont.comp coord_cont).div_const 2).neg⟩
    (fun t => (hm_anti (p2 t) rfl).symm)]
  change ((-(ht (ray ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 1)) / 2)
    - -(ht (ray ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1)) / 2) : ℝ) : ℂ) = _
  rw [v0, v1, ray0, ray1, ht0, ht1]
  norm_num

/-! ### Homology -/

/-- The coefficient module. -/
noncomputable abbrev R : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ

/-- The winding cochain as a map out of the singular 1-chains. -/
noncomputable def φ : (T.chainComplex R).X 1 ⟶ R :=
  (T.isColimitChainComplexXCofan R 1).desc (Limits.Cofan.mk R (fun x : T _⦋1⦌ => w x • 𝟙 R))

theorem ι_φ (x : T _⦋1⦌) : T.ιChainComplex x ≫ φ = w x • 𝟙 R :=
  (T.isColimitChainComplexXCofan R 1).fac _ ⟨x⟩

theorem d_φ : (T.chainComplex R).d 2 1 ≫ φ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, Limits.comp_zero, Preadditive.sum_comp, Fin.sum_univ_three]
  simp only [Preadditive.zsmul_comp, ι_φ]
  have h := w_cocycle x
  have e : w (T.δ 0 x) • 𝟙 R - w (T.δ 1 x) • 𝟙 R + w (T.δ 2 x) • 𝟙 R = 0 := by
    rw [← sub_smul, ← add_smul, h, zero_smul]
  simpa [sub_eq_add_neg] using e

/-- The cycle. -/
noncomputable def z : R ⟶ (T.chainComplex R).X 1 := T.ιChainComplex (mk p1) - T.ιChainComplex (mk p2)

theorem z_d : z ≫ (T.chainComplex R).d 1 0 = 0 := by
  unfold z
  rw [Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [face_eq i]

theorem z_φ : z ≫ φ = -𝟙 R := by
  unfold z
  rw [Preadditive.sub_comp, ι_φ, ι_φ, w1, w2, ← sub_smul]
  norm_num

theorem not_exact : ¬ (T.chainComplex R).ExactAt 1 := by
  intro h
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨y, hy⟩ := h (z.hom (1 : ℂ)) (congrArg (fun f => f.hom (1 : ℂ)) z_d)
  have h1 : φ.hom (((T.chainComplex R).d 2 1).hom y) = 0 := congrArg (fun f => f.hom y) d_φ
  have h2 : φ.hom (z.hom (1 : ℂ)) = -(1 : ℂ) := congrArg (fun f => f.hom (1 : ℂ)) z_φ
  have hy' : ((T.chainComplex R).d 2 1).hom y = z.hom (1 : ℂ) := hy
  rw [hy', h2] at h1
  norm_num at h1

theorem ex_ne : ∃ c : H 1 FibreProduct, c ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply not_exact
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have : Subsingleton (H 1 FibreProduct) := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
  exact ModuleCat.isZero_of_subsingleton (H 1 FibreProduct)

/-! ### Graded algebras generated in even degree -/

theorem gen (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (S : Set A) (hS : ∀ a ∈ S, ∃ i, a ∈ 𝒜 (2 * i)) (a : A) (ha : a ∈ Algebra.adjoin ℂ S) :
    a ∈ ⨆ i, 𝒜 (2 * i) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi⟩ := hS x hx
    exact Submodule.mem_iSup_of_mem i hi
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    have : algebraMap ℂ A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
    simpa using this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    clear hx' hy'
    induction hx using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem j y hy =>
        refine Submodule.mem_iSup_of_mem (i + j) ?_
        rw [mul_add]
        exact SetLike.mul_mem_graded hx hy
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'

theorem odd_zero (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (a : A) (ha : a ∈ ⨆ i, 𝒜 (2 * i)) : (DirectSum.decompose 𝒜 a 1 : A) = 0 := by
  induction ha using Submodule.iSup_induction' with
  | mem i x hx => exact DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)
  | zero => simp
  | add x y _ _ hx hy => simp [DirectSum.decompose_add, hx, hy]

end OMA.P117978

open OMA.P117978 in
theorem OMA.solution : type_of% @OMA.S_mo_117978.main := by
  refine ⟨⟨sq_cont, sq_surj, neg_cont, neg_neg', fib, neg_fix, comp⟩, ex_ne, ?_⟩
  rintro A _ _ 𝒜 _ ⟨e⟩ S hS htop
  obtain ⟨c, hc⟩ := ex_ne
  apply hc
  have h1 : ((e.symm c : 𝒜 1) : A) ∈ Algebra.adjoin ℂ S := by rw [htop]; trivial
  have h2 := odd_zero A 𝒜 _ (gen A 𝒜 S hS _ h1)
  rw [DirectSum.decompose_of_mem_same 𝒜 (e.symm c).2] at h2
  have h3 : e.symm c = 0 := Subtype.ext h2
  simpa using h3
