import OMAStatements.S_mo_251719

namespace OMA.P_mo_251719

open OMA.S_mo_251719 TopologicalSpace
open scoped Manifold ContDiff

/-- The map to the point. -/
noncomputable def toPt (M : Mfd) : SMap M pt := ⟨fun _ => (0 : EuclideanSpace ℝ (Fin 0)), contMDiff_const⟩

lemma pt_sub (a b : pt.carrier) : a = b := by
  have h : ∀ a b : EuclideanSpace ℝ (Fin 0), a = b := fun a b => by ext i; exact i.elim0
  exact h a b

lemma toPt_point (M : Mfd) (x : M.carrier) : (toPt M).comp (point M x) = SMap.id pt :=
  Subtype.ext (funext fun _ => pt_sub _ _)

lemma incl_point (M : Mfd) (U : Opens M.carrier) (x : M.carrier) (hx : x ∈ U) :
    (incl M U).comp (point (M.sub U) ⟨x, hx⟩) = point M x := Subtype.ext (funext fun _ => rfl)

/-- The straight contraction in a chart. -/
lemma contraction (M : Mfd) (x : M.carrier) (W : Set M.carrier) (hW : IsOpen W) (hx : x ∈ W) :
    ∃ U : Opens M.carrier, x ∈ U ∧ (∀ y ∈ U, y ∈ W) ∧ ∀ y : U, ∃ H : U × ℝ → U,
      ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (𝓡 M.dim) ∞ H ∧ (∀ z, H (z, 0) = z) ∧ ∀ z, H (z, 1) = y := by
  let φ := chartAt (EuclideanSpace ℝ (Fin M.dim)) x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' W) := φ.isOpen_inter_preimage_symm hW
  have hmem : φ x ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨φ.map_source hxs, by rw [Set.mem_preimage, φ.left_inv hxs]; exact hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  let U : Opens M.carrier := ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε, φ.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hUs : ∀ z : U, (z : M.carrier) ∈ φ.source := fun z => z.2.1
  have hUb : ∀ z : U, φ z ∈ Metric.ball (φ x) ε := fun z => z.2.2
  refine ⟨U, ⟨hxs, Metric.mem_ball_self hε⟩, fun y hy => ?_, fun y => ?_⟩
  · have := (hball hy.2).2
    rwa [Set.mem_preimage, φ.left_inv hy.1] at this
  let G : U × ℝ → EuclideanSpace ℝ (Fin M.dim) := fun p => φ p.1 + Real.smoothTransition p.2 • (φ y - φ p.1)
  have hGb : ∀ p, G p ∈ Metric.ball (φ x) ε := by
    intro p
    have h := (convex_ball (φ x) ε).add_smul_sub_mem (hUb p.1) (hUb y)
      ⟨Real.smoothTransition.nonneg p.2, Real.smoothTransition.le_one p.2⟩
    exact h
  have hGt : ∀ p, G p ∈ φ.target := fun p => (hball (hGb p)).1
  have hφ : ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (𝓡 M.dim) ∞ fun p : U × ℝ => φ p.1 :=
    (contMDiffOn_chart (I := 𝓡 M.dim) (n := ∞) (x := x)).comp_contMDiff
      (contMDiff_subtype_val.comp contMDiff_fst) fun p => hUs p.1
  have hl : ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : U × ℝ => Real.smoothTransition p.2 :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_snd
  have hG : ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (𝓡 M.dim) ∞ G :=
    hφ.add (hl.smul (contMDiff_const.sub hφ))
  let H : U × ℝ → U := fun p => ⟨φ.symm (G p), φ.map_target (hGt p), by
    rw [Set.mem_preimage, φ.right_inv (hGt p)]; exact hGb p⟩
  refine ⟨H, ?_, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contMDiffOn_chart_symm (I := 𝓡 M.dim) (n := ∞) (x := x)).comp_contMDiff hG hGt
  · change φ.symm (φ z + Real.smoothTransition 0 • (φ y - φ z)) = z
    rw [Real.smoothTransition.zero, zero_smul, add_zero, φ.left_inv (hUs z)]
  · change φ.symm (φ z + Real.smoothTransition 1 • (φ y - φ z)) = y
    rw [Real.smoothTransition.one, one_smul, add_sub_cancel, φ.left_inv (hUs y)]

section Sheaf

variable {F : Presheaf}

lemma map_point_toPt (M : Mfd) (x : M.carrier) (a : F.obj pt) : F.map (point M x) (F.map (toPt M) a) = a := by
  rw [← F.map_comp, toPt_point, F.map_id]

lemma value_res {M : Mfd} (U : Opens M.carrier) (x : M.carrier) (hx : x ∈ U) (s : F.obj M) :
    F.map (point (M.sub U) ⟨x, hx⟩) (F.map (incl M U) s) = value F s x := by
  rw [← F.map_comp, incl_point]; rfl

lemma ball (hF : HomotopyInvariant F) (M : Mfd) (x : M.carrier) (W : Set M.carrier) (hW : IsOpen W) (hx : x ∈ W) :
    ∃ U : Opens M.carrier, x ∈ U ∧ (∀ y ∈ U, y ∈ W) ∧
      ∀ (y : (M.sub U).carrier) (s : F.obj (M.sub U)), s = F.map (toPt _) (F.map (point _ y) s) := by
  obtain ⟨U, h1, h2, h3⟩ := contraction M x W hW hx
  refine ⟨U, h1, h2, fun y s => ?_⟩
  obtain ⟨H, hH, h4, h5⟩ := h3 y
  have := hF (M.sub U) (M.sub U) (SMap.id _) ((point _ y).comp (toPt _)) H hH h4 h5 s
  rwa [F.map_id, F.map_comp] at this

lemma locConst (hF : HomotopyInvariant F) {M : Mfd} (s : F.obj M) : IsLocallyConstant (value F s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨U, h1, -, h3⟩ := ball hF M x Set.univ isOpen_univ trivial
  have key : ∀ y (hy : y ∈ U), value F s y = F.map (point (M.sub U) ⟨x, h1⟩) (F.map (incl M U) s) := fun y hy =>
    (value_res U y hy s).symm.trans ((congrArg (F.map (point (M.sub U) ⟨y, hy⟩))
      (h3 ⟨x, h1⟩ (F.map (incl M U) s))).trans (map_point_toPt (M.sub U) ⟨y, hy⟩ _))
  exact ⟨U, U.isOpen, h1, fun y hy => (key y hy).trans (key x h1).symm⟩

lemma cover_top {M : Mfd} {ι : Type} (U : ι → Opens M.carrier) (h : ∀ x, ∃ i, x ∈ U i) : (⨆ i, U i) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi⟩ := h x
  exact Opens.mem_iSup.2 ⟨i, hi⟩

lemma res_comm {M : Mfd} {U W X : Opens M.carrier} (h1 : X ≤ U) (h2 : X ≤ W) (s : F.obj M) :
    F.map (incl₂ M h1) (F.map (incl M U) s) = F.map (incl₂ M h2) (F.map (incl M W) s) := by
  rw [← F.map_comp, ← F.map_comp]; rfl

lemma separated (hs : IsSheaf F) {M : Mfd} (U : M.carrier → Opens M.carrier) (hU : ∀ x, x ∈ U x) {s t : F.obj M}
    (h : ∀ x, F.map (incl M (U x)) s = F.map (incl M (U x)) t) : s = t :=
  (hs M M.carrier U (cover_top U fun x => ⟨x, hU x⟩) (fun x => F.map (incl M (U x)) t)
    fun _ _ => res_comm _ _ t).unique h fun _ => rfl

lemma value_inj (hs : IsSheaf F) (hF : HomotopyInvariant F) {M : Mfd} {s t : F.obj M}
    (h : value F s = value F t) : s = t := by
  choose U h1 _ h3 using fun x => ball hF M x Set.univ isOpen_univ trivial
  refine separated hs U h1 fun x => ?_
  rw [h3 x ⟨x, h1 x⟩ (F.map (incl M (U x)) s), h3 x ⟨x, h1 x⟩ (F.map (incl M (U x)) t), value_res, value_res, h]

lemma empty_sub (hs : IsSheaf F) (M : Mfd) (hM : IsEmpty M.carrier) (s t : F.obj M) : s = t :=
  separated hs (fun _ => ⊤) (fun _ => trivial) fun x => hM.elim x

lemma value_surj (hs : IsSheaf F) (hF : HomotopyInvariant F) {M : Mfd} (c : M.carrier → F.obj pt)
    (hc : IsLocallyConstant c) : ∃ s : F.obj M, value F s = c := by
  choose U h1 h2 _ using fun x => ball hF M x {y | c y = c x} (hc.isOpen_fiber (c x)) rfl
  obtain ⟨s, h, -⟩ := hs M M.carrier U (cover_top U fun x => ⟨x, h1 x⟩) (fun x => F.map (toPt _) (c x)) (by
    intro x y
    by_cases hN : IsEmpty (M.sub (U x ⊓ U y)).carrier
    · exact empty_sub hs _ hN _ _
    · obtain ⟨z⟩ := not_isEmpty_iff.1 hN
      have hz1 : c z.1 = c x := h2 x _ z.2.1
      have hz2 : c z.1 = c y := h2 y _ z.2.2
      rw [← hz1, ← hz2, ← F.map_comp, ← F.map_comp]; rfl)
  refine ⟨s, funext fun x => ?_⟩
  exact (value_res (U x) x (h1 x) s).symm.trans ((congrArg (F.map (point (M.sub (U x)) ⟨x, h1 x⟩)) (h x)).trans
    (map_point_toPt (M.sub (U x)) ⟨x, h1 x⟩ (c x)))

theorem part1 (hs : IsSheaf F) (hF : HomotopyInvariant F) (M : Mfd) :
    (∀ s : F.obj M, IsLocallyConstant (value F s)) ∧
      ∀ c : M.carrier → F.obj pt, IsLocallyConstant c → ∃! s : F.obj M, value F s = c := by
  refine ⟨locConst hF, fun c hc => ?_⟩
  obtain ⟨s, h⟩ := value_surj hs hF c hc
  exact ⟨s, h, fun t ht => value_inj hs hF (ht.trans h.symm)⟩

end Sheaf

/-- The sheaf of locally constant functions. -/
def lc (A : Type) : Presheaf where
  obj M := {c : M.carrier → A // IsLocallyConstant c}
  map f c := ⟨fun x => c.1 (f.1 x), c.2.comp_continuous f.2.continuous⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

lemma lc_sheaf (A : Type) : IsSheaf (lc A) := by
  intro M ι U hU s hs
  have hx : ∀ x : M.carrier, ∃ i, x ∈ U i := fun x => by
    have : x ∈ ⨆ i, U i := by rw [hU]; trivial
    exact Opens.mem_iSup.1 this
  choose i hi using hx
  let c : M.carrier → A := fun x => (s (i x)).1 ⟨x, hi x⟩
  have hc : ∀ j (x : (M.sub (U j)).carrier), (s j).1 x = c x.1 := fun j x =>
    congrFun (congrArg Subtype.val (hs j (i x.1))) ⟨x.1, x.2, hi x.1⟩
  have hl : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h1 := ((IsLocallyConstant.iff_eventually_eq _).1 (s (i x)).2) ⟨x, hi x⟩
    have h2 := (U (i x)).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hi x⟩
    have h3 : (Filter.map Subtype.val (nhds (⟨x, hi x⟩ : U (i x)))) = nhds x := h2
    rw [← h3, Filter.eventually_map]
    refine Filter.Eventually.mono h1 fun y hy => ?_
    rw [← hc (i x) y]; exact hy
  refine ⟨⟨c, hl⟩, fun j => Subtype.ext (funext fun x => (hc j x).symm), fun d hd => Subtype.ext (funext fun x => ?_)⟩
  exact congrFun (congrArg Subtype.val (hd (i x))) ⟨x, hi x⟩

lemma lc_hom (A : Type) : HomotopyInvariant (lc A) := by
  intro M N f g H hH h0 h1 c
  refine Subtype.ext (funext fun x => ?_)
  have hcont : Continuous fun t : ℝ => H (x, t) := hH.continuous.comp (by fun_prop)
  have := (c.2.comp_continuous hcont).apply_eq_of_preconnectedSpace 0 1
  change c.1 (f.1 x) = c.1 (g.1 x)
  rw [← h0, ← h1]; exact this

/-- The value of this sheaf at the point. -/
noncomputable def lcPt (A : Type) : (lc A).obj pt ≃ A where
  toFun c := c.1 (0 : EuclideanSpace ℝ (Fin 0))
  invFun a := ⟨fun _ => a, IsLocallyConstant.const a⟩
  left_inv c := Subtype.ext (funext fun _ => congrArg c.1 (pt_sub _ _))
  right_inv _ := rfl

theorem part3 {F G : Presheaf} (hF : IsSheaf F) (hF' : HomotopyInvariant F) (hG : IsSheaf G) (hG' : HomotopyInvariant G)
    (η : ∀ M, F.obj M → G.obj M)
    (hη : ∀ (M N : Mfd) (f : SMap M N) (s : F.obj N), η M (F.map f s) = G.map f (η N s))
    (h : Function.Bijective (η pt)) (M : Mfd) : Function.Bijective (η M) := by
  have hv : ∀ (s : F.obj M) x, value G (η M s) x = η pt (value F s x) := fun s x => (hη _ _ _ _).symm
  constructor
  · intro s t hst
    refine value_inj hF hF' (funext fun x => h.1 ?_)
    rw [← hv, ← hv, hst]
  · intro t
    let e := Equiv.ofBijective _ h
    obtain ⟨s, hs⟩ := value_surj hF hF' (fun x => e.symm (value G t x)) ((locConst hG' t).comp e.symm)
    refine ⟨s, value_inj hG hG' (funext fun x => ?_)⟩
    rw [hv, hs]
    exact e.apply_symm_apply _

lemma units_poly (R : Type) [CommRing R] [IsDomain R] :
    Function.Bijective (Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom) := by
  constructor
  · intro a b h
    exact Units.ext (Polynomial.C_injective (congrArg Units.val h))
  · intro u
    obtain ⟨r, hr, h⟩ := Polynomial.isUnit_iff.1 u.isUnit
    obtain ⟨v, rfl⟩ := hr
    exact ⟨v, Units.ext h⟩

lemma units_laurent (k : Type) [Field k] :
    ∃ u : (LaurentPolynomial k)ˣ, ∀ a : k, (u : LaurentPolynomial k) ≠ LaurentPolynomial.C a := by
  obtain ⟨u, hu⟩ := LaurentPolynomial.isUnit_T (R := k) 1
  refine ⟨u, fun a h => ?_⟩
  rw [hu] at h
  have h1 := congrArg (fun p => p.coeff (1 : ℤ)) h
  simp at h1

end OMA.P_mo_251719

open OMA.P_mo_251719 in
theorem OMA.solution : type_of% @OMA.S_mo_251719.main := by
  refine ⟨fun F h1 h2 M => part1 h1 h2 M, fun A => ⟨lc A, lc_sheaf A, lc_hom A, ⟨lcPt A⟩⟩,
    fun F G h1 h2 h3 h4 η h5 h6 M => part3 h1 h2 h3 h4 η h5 h6 M, ?_, ?_⟩
  · intro R _ _; exact units_poly R
  · intro k _; exact units_laurent k
