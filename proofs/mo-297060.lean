import OMAStatements.S_mo_297060

/-!
Source: https://mathoverflow.net/questions/297060
Credit: @Cameron-Lyons (Codex)

We construct the map from holes into H¹ with supports in K, prove it
injective, and identify its image with the kernel of extension to
compact supports. A finite basis has representatives supported in one
fixed compact set. For the analytic case we deduce the local maximum
principle from a holomorphic real part and the maximum modulus theorem.
An extremal set argument then excludes extra components as well as
bounded holes. We also construct a compact connected envelope of the
set where harmonicity is not assumed.
-/

namespace OMA.S_mo_297060
noncomputable section
open Set Filter Module
open scoped Classical Topology

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [NoncompactSpace X]
  [LocallyConnectedSpace X] [FiniteDimensional ℝ (H (X := X) none)] {K : Set X}
  {u : X → ℝ} {C : Set X}

def extend (hK : IsCompact K) : H (some K) →ₗ[ℝ] H (X := X) none :=
  ((Submodule.factor (by
    rintro f ⟨g, A, ha, hg, hf⟩
    exact ⟨g, K, hK, fun x hx => hg x (fun h => hx (ha h)), hf⟩)).comp
      (H (some K)).subtype).codRestrict _ (by
    rintro ⟨_, f, ⟨hc, A, ha, hz⟩, rfl⟩
    exact ⟨f, ⟨hc, K, hK, fun x hx => hz x (fun h => hx (ha h))⟩, rfl⟩)

theorem mk_zero {S : Option (Set X)} {f : Cochain X} :
    (rel S).mkQ f = 0 ↔ f ∈ rel S := Submodule.Quotient.mk_eq_zero _

def connect (K : Set X) : holes K →ₗ[ℝ] H (some K) :=
  (((rel (some K)).mkQ.comp (diff X)).comp (holes K).subtype).codRestrict _ fun g => by
    refine ⟨diff X g, ⟨fun x => .of_forall fun p =>
      sub_add_sub_cancel' (g.1 p.2.1) (g.1 p.1) (g.1 p.2.2), K, Subset.rfl, fun x hx => ?_⟩, rfl⟩
    have hc := g.2.2.2 x hx
    filter_upwards [hc.prod_nhds hc] with p hp
    exact sub_eq_zero.mpr (hp.2.trans hp.1.symm)

theorem at_pair {x : X} {P : X × X → Prop} (h : ∀ᶠ p in 𝓝 (x,x), P p) :
    ∀ᶠ y in 𝓝 x, P (x,y) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem connect_inj (hK : IsCompact K) : Function.Injective (connect K) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨g, hg⟩ hz
  obtain ⟨k, A, ha, hk, he⟩ :=
    mk_zero.mp (congrArg Subtype.val hz : (rel (some K)).mkQ (diff X g) = 0)
  have hl : IsLocallyConstant (g - k) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (at_pair (he x)).mono fun y hy =>
      sub_eq_sub_iff_sub_eq_sub.1 (show g y - g x = k y - k x from hy)
  obtain ⟨B, hb, hgb⟩ := hg.2.1
  obtain ⟨z, hz⟩ := nonempty_compl.mpr (hK.union hb).ne_univ
  have hg0 := hgb z fun h => hz (Or.inr h)
  have hk0 := hk z fun h => hz (Or.inl (ha h))
  refine Subtype.ext (funext fun x => (?_ : g x = 0))
  by_cases hx : x ∈ K
  · exact hg.1 x hx
  · simpa only [Pi.sub_apply, hg0, hk0, hk x (fun h => hx (ha h)), sub_zero] using
      hl.apply_eq_of_preconnectedSpace x z

theorem exact_at_K (hK : IsCompact K) :
    (connect K).range = (extend hK).ker := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨A, hA, ha⟩ := g.2.2.1
    exact Subtype.ext (mk_zero.mpr ⟨g, A, hA, ha, fun x => .of_forall fun _ => rfl⟩ :
      (rel none).mkQ (diff X g) = 0)
  · rintro ⟨_, f, ⟨_, A, ha, hz⟩, rfl⟩ hm
    have he : (rel none).mkQ f = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hm)
    obtain ⟨g, B, hb, hg, hc⟩ := mk_zero.mp he
    let w : X → ℝ := fun x => if x ∈ K then 0 else g x
    have hw : w ∈ holes K := by
      refine ⟨fun x hx => by simp [w, hx], ⟨B, hb, fun x hx => by simp [w, hg x hx]⟩,
        fun x hx => ?_⟩
      filter_upwards [at_pair (hc x), at_pair (hz x (fun h => hx (ha h))),
        hK.isClosed.isOpen_compl.mem_nhds hx] with y e z hy
      have hg' : g y - g x = 0 := e.symm.trans z
      simp [w, hx, (show y ∉ K from hy), sub_eq_zero.mp hg']
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    change (rel (some K)).mkQ (diff X w) = (rel (some K)).mkQ f
    rw [← sub_eq_zero, ← map_sub, mk_zero]
    refine ⟨w - g, K, Subset.rfl, fun x hx => by simp [w, hx], fun x => ?_⟩
    filter_upwards [hc x] with p hp
    simp only [map_sub, Pi.sub_apply, hp]

theorem represented (y : H (X := X) none) :
    ∃ A : Set X, IsCompact A ∧ ∀ K : Set X, ∀ hK : IsCompact K,
      A ⊆ K → y ∈ (extend hK).range := by
  rcases y with ⟨_, f, ⟨hc, A, ha, hz⟩, rfl⟩
  exact ⟨A, ha, fun K hK h => ⟨⟨_, f, ⟨hc, A, h, hz⟩, rfl⟩, rfl⟩⟩

theorem defect : ∃ A : Set X, IsCompact A ∧ ∀ K : Set X, IsCompact K → A ⊆ K →
    FiniteDimensional ℝ (holes K) → FiniteDimensional ℝ (H (some K)) ∧
    euler K - ambient X = (finrank ℝ (LocallyConstant K ℝ) : ℤ) - 1 - finrank ℝ (holes K) := by
  let b := finBasis ℝ (H (X := X) none)
  choose C hC hm using fun i => represented (b i)
  refine ⟨⋃ i, C i, isCompact_iUnion hC, fun K hK h _ => ?_⟩
  have he : (extend hK).range = ⊤ := by
    rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hm i K hK ((subset_iUnion C i).trans h)
  have hk : FiniteDimensional ℝ (extend hK).ker := by
    rw [← exact_at_K hK]
    infer_instance
  have hq : FiniteDimensional ℝ (H (some K) ⧸ (extend hK).ker) :=
    Module.Finite.equiv (extend hK).quotKerEquivRange.symm
  have hd := Module.Finite.of_submodule_quotient (extend hK).ker
  have hr := (extend hK).finrank_range_add_finrank_ker
  rw [he, finrank_top, ← exact_at_K hK, LinearMap.finrank_range_of_inj (connect_inj hK)] at hr
  exact ⟨hd, by unfold euler ambient; omega⟩

open InnerProductSpace Metric

theorem harmonic_peak {f : ℂ → ℝ} {x : ℂ} (hf : HarmonicAt f x)
    (hm : IsLocalMax f x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r, hr, he⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) x hf
  obtain ⟨F, hd, hF⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := f) (z := x) (R := r) he
  have hb := ball_mem_nhds x hr
  have hx : (F x).re = f x := hF (mem_ball_self hr)
  have hmax : IsLocalMax (norm ∘ (fun y => Complex.exp (F y))) x := by
    filter_upwards [hb, hm] with z hz hz'
    have hj : (F z).re = f z := hF hz
    simpa [Complex.norm_exp, hx, hj] using hz'
  filter_upwards [hb, Complex.norm_eventually_eq_of_isLocalMax
    (mem_of_superset hb fun z hz => (hd z hz).differentiableAt.cexp) hmax] with z hz hz'
  have hj : (F z).re = f z := hF hz
  simpa [Complex.norm_exp, hx, hj] using hz'

theorem chart_peak (h : harmonicOff u C) {x : X} (hx : x ∉ C) (hm : IsLocalMax u x) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨e, he, hf⟩ := h x hx
  filter_upwards [e.eventually_left_inverse he, (e.continuousAt he).tendsto.eventually
    (harmonic_peak hf (IsMaxFilter.comp_tendsto (by rwa [e.left_inv he]) (e.tendsto_symm he)))]
    with y hy hy'
  simpa only [Function.comp_apply, e.left_inv he, hy] using hy'

theorem exclude_peak (hu : Continuous u) (hh : harmonicOff u C) {A : Set X}
    (hc : IsCompact A)
    (h : ∀ x ∈ A, IsMaxOn u A x → x ∉ C ∧ ∀ᶠ y in 𝓝 x, u x ≤ u y → y ∈ A) :
    ¬ A.Nonempty := by
  intro hn
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hn hu.continuousOn
  let M := A ∩ {x | u x = u z}
  have hM : IsClopen M := by
    refine ⟨hc.isClosed.inter (isClosed_eq hu continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro x ⟨hx, (he : u x = u z)⟩
    have ha : IsMaxOn u A x := fun y hy => (hm hy).trans he.ge
    obtain ⟨hxC, hf⟩ := h x hx ha
    filter_upwards [hf, chart_peak hh hxC (hf.mono fun y hy =>
      le_of_not_gt fun hgt => hgt.not_ge (ha (hy hgt.le)))] with y hy hy'
    exact ⟨hy hy'.ge, hy'.trans he⟩
  exact hc.ne_univ (eq_univ_of_forall fun y => ((hM.eq_univ ⟨z, hz, rfl⟩).ge (mem_univ y)).1)

theorem no_island (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hc : IsCompact {x | u x ≤ t}) (U V : Set X) (ho : IsOpen U) (hv : IsOpen V)
    (hs : {x | u x ≤ t} ⊆ U ∪ V) (hd : {x | u x ≤ t} ∩ (U ∩ V) = ∅)
    (hC : C ⊆ U) : {x | u x ≤ t} ⊆ U := by
  refine fun x hx => by_contra fun h => exclude_peak hu.neg
    (fun x hx => let ⟨e, he, hf⟩ := hh x hx; ⟨e, he, hf.neg⟩)
    (hc.inter_right ho.isClosed_compl) ?_ ⟨x, hx, h⟩
  rintro x ⟨hx, hxu⟩ _
  refine ⟨fun h => hxu (hC h), ?_⟩
  filter_upwards [hv.mem_nhds ((hs hx).resolve_left hxu)] with y hy hle
  have he : u y ≤ t := (neg_le_neg_iff.mp hle).trans hx
  exact ⟨he, fun h => hd.le ⟨he, h, hy⟩⟩

theorem level_connected (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hc : IsCompact {x | u x ≤ t}) (hC : IsConnected C) (hi : C ⊆ {x | u x ≤ t}) :
    IsConnected {x | u x ≤ t} :=
  ⟨hC.nonempty.mono hi, isPreconnected_iff_subset_of_disjoint.2 fun U V ho hv hs hd =>
    (isPreconnected_iff_subset_of_disjoint.1 hC.2 U V ho hv (hi.trans hs)
      (eq_empty_of_subset_empty ((inter_subset_inter_left _ hi).trans hd.le))).imp
      (no_island hu hh t hc U V ho hv hs hd)
      (no_island hu hh t hc V U hv ho (by rwa [union_comm]) (by rwa [inter_comm V U]))⟩

theorem level_holes (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hi : C ⊆ {x | u x ≤ t}) : holes {x | u x ≤ t} = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro g ⟨h₀, ⟨B, hB, hb⟩, hl⟩
  funext w
  by_contra hw
  have htw : t < u w := lt_of_not_ge fun he => hw (h₀ w he)
  have hwp : w ∈ closure {y | g y ≠ 0} := subset_closure hw
  refine exclude_peak hu hh ?_ ?_ ⟨w, hwp⟩
  · exact hB.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy => by_contra fun h => hy (hb y h)) hB.isClosed)
  intro x hx hm
  have hn : x ∉ {x | u x ≤ t} := (htw.trans_le (hm hwp)).not_ge
  refine ⟨fun h => hn (hi h), ?_⟩
  have he := hl x hn
  have hx' : g x ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually he).exists
    exact fun h => hy (hy'.trans h)
  filter_upwards [he] with y hy _
  exact subset_closure (show g y ≠ 0 from hy.symm ▸ hx')

theorem connected_envelope (s : X → ℝ) (hs : Continuous s) (hp : ∀ t, IsCompact {x | s x ≤ t})
    (hK : IsCompact K) : ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ K ⊆ C := by
  have base (x : X) : ∃ D ∈ 𝓝 x, IsCompact D ∧ IsConnected D := by
    obtain ⟨U, ⟨ho, hx, hu⟩, he⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
      ((isOpen_lt hs continuous_const).mem_nhds (lt_add_one (s x)))
    exact ⟨closure U, mem_of_superset (ho.mem_nhds hx) subset_closure,
      (hp (s x + 1)).of_isClosed_subset isClosed_closure (closure_minimal
        (fun y hy => (show s y < s x + 1 from he hy).le) (isClosed_le hs continuous_const)),
      hu.closure⟩
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  let P : Set X → Prop := fun A => ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ o ∈ C ∧ A ⊆ C
  have step {x : X} {D A : Set X} (hc : IsCompact D) (hd : IsConnected D)
      (hx : x ∈ D) (hA : A ⊆ D) (h : P {x}) : P A := by
    obtain ⟨B, hb, hh, ho, hs⟩ := h
    exact ⟨B ∪ D, hb.union hc, hh.union ⟨x, hs rfl, hx⟩ hd, Or.inl ho, hA.trans subset_union_right⟩
  have hR (x : X) : P {x} := by
    refine PreconnectedSpace.induction₂' (fun x y => P {x} → P {y}) (fun x => ?_)
      ⟨fun _ _ _ f g h => g (f h)⟩ o x ⟨{o}, isCompact_singleton, isConnected_singleton, rfl,
        Subset.rfl⟩
    obtain ⟨D, hm, hc, hd⟩ := base x
    filter_upwards [hm] with y hy
    exact ⟨step hc hd (mem_of_mem_nhds hm) (singleton_subset_iff.2 hy),
      step hc hd hy (singleton_subset_iff.2 (mem_of_mem_nhds hm))⟩
  suffices P K by
    obtain ⟨A, ha, hh, _, hs⟩ := this
    exact ⟨A, ha, hh, hs⟩
  refine hK.induction_on (p := P) ⟨{o}, isCompact_singleton, isConnected_singleton, rfl,
    empty_subset _⟩ ?_ ?_ ?_
  · rintro U V huv ⟨A, ha, hh, ho, h⟩
    exact ⟨A, ha, hh, ho, huv.trans h⟩
  · rintro U V ⟨A, ha, hh, ho, h⟩ ⟨B, hb, hi, hb', h'⟩
    exact ⟨A ∪ B, ha.union hb, hh.union ⟨o, ho, hb'⟩ hi, Or.inl ho, union_subset_union h h'⟩
  · intro x _
    obtain ⟨D, hm, hc, hd⟩ := base x
    exact ⟨D, mem_nhdsWithin_of_mem_nhds hm, step hc hd (mem_of_mem_nhds hm) Subset.rfl (hR x)⟩

theorem hzero_one (h : IsConnected K) : finrank ℝ (LocallyConstant K ℝ) = 1 := by
  have := Subtype.preconnectedSpace h.2
  obtain ⟨x⟩ := h.nonempty.to_subtype
  exact (LinearEquiv.ofBijective (LocallyConstant.constₗ ℝ)
    ⟨fun a b he => congrArg (fun g : LocallyConstant K ℝ => g x) he, fun g => ⟨g x,
      LocallyConstant.ext fun y => g.isLocallyConstant.apply_eq_of_preconnectedSpace x y⟩⟩
    ).finrank_eq.symm.trans (finrank_self ℝ)

end
end OMA.S_mo_297060

open OMA.S_mo_297060 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_297060.main := by
  intro X _ _ _ _ _ _
  obtain ⟨A, ha, h⟩ := defect (X := X)
  refine ⟨⟨A, ha, fun K hK hA _ => h K hK hA⟩, fun S hc _ hf he => ?_,
    fun s hs hp hk B hb hh => ?_⟩
  · rw [nhds_discrete, tendsto_pure]
    apply eventually_congr
    filter_upwards [he A ha] with n hn
    have := (h _ (hc n) hn (hf n)).2
    omega
  · obtain ⟨C, hc, hc', he⟩ := connected_envelope s hs hk (ha.union hb)
    obtain ⟨r, hr⟩ := hc.bddAbove_image hs.continuousOn
    filter_upwards [eventually_ge_atTop r, eventually_gt_atTop (0 : ℝ)] with t ht ht'
    have hi : C ⊆ {x | s x ≤ t} := fun x hx => (hr ⟨x, hx, rfl⟩).trans ht
    have hs' := hk t
    have heq : {x | (Real.log ∘ s) x ≤ Real.log t} = {x | s x ≤ t} :=
      Set.ext fun x => Real.log_le_log_iff (hp x) ht'
    rw [← heq] at hi hs' ⊢
    have hu : Continuous (Real.log ∘ s) := hs.log fun x => (hp x).ne'
    have hC : harmonicOff (Real.log ∘ s) C := fun x hx => hh x fun h => hx (he (Or.inr h))
    have h1 := level_connected hu hC _ hs' hc' hi
    have h2 := level_holes hu hC _ hi
    obtain ⟨hf, h⟩ := h _ hs' (fun x hx => hi (he (Or.inl hx))) (by rw [h2]; infer_instance)
    rw [hzero_one h1, h2, finrank_bot] at h
    exact ⟨h1, h2, hf, by omega⟩
