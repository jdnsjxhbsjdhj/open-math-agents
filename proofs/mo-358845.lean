import OMAStatements.S_mo_358845
import Mathlib

namespace OMA.P_mo_358845

private lemma padic_totallyDisconnected (ℓ : ℕ) [Fact ℓ.Prime] :
    TotallyDisconnectedSpace ℚ_[ℓ] := by
  refine ⟨fun s hs hsub x hx y hy => ?_⟩
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let U : Set ℚ_[ℓ] := Metric.closedBall x (‖x - y‖ / 2)
  have hclopen : IsClopen U := by
    refine ⟨Metric.isClosed_closedBall, ?_⟩
    rw [Metric.isOpen_iff]
    intro z hz
    refine ⟨‖x - y‖ / 2, by linarith, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hult : ‖w - x‖ ≤ max ‖w - z‖ ‖z - x‖ := by
      have : w - x = (w - z) + (z - x) := by ring
      rw [this]
      exact Padic.nonarchimedean _ _
    exact le_trans hult (max_le hw.le hz)
  have hsub_u : s ⊆ U ∨ s ⊆ Uᶜ :=
    hsub.subset_or_subset hclopen.isOpen hclopen.isClosed.isOpen_compl disjoint_compl_right
      (by rw [Set.union_compl_self]; exact Set.subset_univ _)
  rcases hsub_u with h1 | h2
  · have hyU : y ∈ U := h1 hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyU
    linarith
  · have hxU : x ∈ U := by
      rw [Metric.mem_closedBall, dist_self]; linarith
    exact h2 hx hxU

private lemma padicInt_totallyDisconnected (ℓ : ℕ) [Fact ℓ.Prime] :
    TotallyDisconnectedSpace ℤ_[ℓ] := by
  have : TotallyDisconnectedSpace ℚ_[ℓ] := padic_totallyDisconnected ℓ
  have hcont : Continuous (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) := continuous_subtype_val
  have hinj : Function.Injective (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) := Subtype.val_injective
  refine ⟨fun s hs hsub x hx y hy => ?_⟩
  have hconn : IsPreconnected ((fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) '' s) :=
    hsub.image _ hcont.continuousOn
  have heq := (padic_totallyDisconnected ℓ).isTotallyDisconnected_univ
    ((fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) '' s) (Set.subset_univ _) hconn
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact hinj heq

private lemma cont_eq_of_mem_component {U Z : Type*} [TopologicalSpace U] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (f : C(U, Z)) {x y : U}
    (h : connectedComponent x = connectedComponent y) : f x = f y := by
  have hmem : y ∈ connectedComponent x := by rw [h]; exact mem_connectedComponent
  have hpre : IsPreconnected (f '' connectedComponent x) :=
    isPreconnected_connectedComponent.image f f.continuous.continuousOn
  exact (isTotallyDisconnected_of_totallyDisconnectedSpace (f '' connectedComponent x))
    (f '' connectedComponent x) Set.Subset.rfl hpre
    ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hmem, rfl⟩

private lemma isOpen_connectedComponent_of_finite {U : Type*} [TopologicalSpace U]
    [Finite (ConnectedComponents U)] (x : U) : IsOpen (connectedComponent x) := by
  classical
  have hcompl : (connectedComponent x)ᶜ =
      ⋃ c : { c : ConnectedComponents U // c ≠ ConnectedComponents.mk x },
        ConnectedComponents.mk ⁻¹' {c.1} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      Subtype.exists]
    constructor
    · intro hy
      refine ⟨ConnectedComponents.mk y, ?_, rfl⟩
      intro heq
      exact hy ((ConnectedComponents.coe_eq_coe).mp heq ▸ mem_connectedComponent)
    · rintro ⟨c, hc, hcy⟩ hmem
      apply hc
      rw [← hcy]
      exact (ConnectedComponents.coe_eq_coe).mpr (connectedComponent_eq hmem).symm
  rw [← isClosed_compl_iff, hcompl]
  refine isClosed_iUnion_of_finite fun c => ?_
  obtain ⟨z, hz⟩ := Quotient.exists_rep c.1
  have hset : ConnectedComponents.mk ⁻¹' {c.1} = connectedComponent z := by
    ext w
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← hz]
    change ConnectedComponents.mk w = ConnectedComponents.mk z ↔ w ∈ connectedComponent z
    rw [ConnectedComponents.coe_eq_coe]
    exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
  rw [hset]
  exact isClosed_connectedComponent

private lemma cont_equiv_components {U Z : Type*} [TopologicalSpace U] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] [Finite (ConnectedComponents U)] :
    Nonempty (C(U, Z) ≃ (ConnectedComponents U → Z)) := by
  refine ⟨{
    toFun := fun f c => Quotient.liftOn c f fun x y h =>
      cont_eq_of_mem_component f ((ConnectedComponents.coe_eq_coe).mp (Quotient.sound h))
    invFun := fun g => ⟨fun x => g (ConnectedComponents.mk x), by
      rw [continuous_iff_continuousAt]
      intro x
      have hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent_of_finite x
      have hconst : ∀ y ∈ connectedComponent x,
          g (ConnectedComponents.mk y) = g (ConnectedComponents.mk x) := fun y hy =>
        congrArg g ((ConnectedComponents.coe_eq_coe).mpr (connectedComponent_eq hy).symm)
      exact continuousAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds mem_connectedComponent) hconst)⟩
    left_inv := fun f => by
      ext x; rfl
    right_inv := fun g => by
      ext c
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      rfl }⟩

private lemma locConst_bij_of_finite {U Z : Type*} [TopologicalSpace U] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] [Finite (ConnectedComponents U)] :
    Function.Bijective (fun f : LocallyConstant U Z => (f : C(U, Z))) := by
  refine ⟨fun f g h => LocallyConstant.ext fun x => DFunLike.congr_fun h x, fun f => ?_⟩
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent_of_finite x
    exact Filter.eventually_of_mem (hopen.mem_nhds mem_connectedComponent) fun y hy =>
      cont_eq_of_mem_component f (connectedComponent_eq hy).symm
  exact ⟨⟨f, hlc⟩, by ext x; rfl⟩

private lemma not_locConst_id_padicInt (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ IsLocallyConstant (id : ℤ_[ℓ] → ℤ_[ℓ]) := by
  intro hlc
  rw [IsLocallyConstant.iff_eventually_eq] at hlc
  have hev := hlc 0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have hℓ : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show ((ℓ : ℝ)⁻¹) < 1 by
    exact inv_lt_one_of_one_lt₀ hℓ)
  let x : ℤ_[ℓ] := (ℓ : ℤ_[ℓ]) ^ n
  have hnorm : ‖x‖ = (ℓ : ℝ)⁻¹ ^ n := by
    change ‖((ℓ : ℤ_[ℓ]) ^ n : ℤ_[ℓ])‖ = _
    rw [norm_pow, PadicInt.norm_p]
  have hxball : dist x 0 < ε := by
    rw [dist_zero_right, hnorm]; exact hn
  have h0 : x = 0 := hball hxball
  have : ‖x‖ = 0 := by rw [h0, norm_zero]
  rw [hnorm] at this
  exact pow_ne_zero n (inv_ne_zero hℓpos.ne') this

end OMA.P_mo_358845

theorem OMA.solution : type_of% @OMA.S_mo_358845.main := by
  intro ℓ hℓ
  have : TotallyDisconnectedSpace ℚ_[ℓ] := OMA.P_mo_358845.padic_totallyDisconnected ℓ
  have : TotallyDisconnectedSpace ℤ_[ℓ] := OMA.P_mo_358845.padicInt_totallyDisconnected ℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U _ _
    have hconst : ∀ {Z : Type} [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
        (f : C(U, Z)), IsLocallyConstant f ∧ ∀ x y : U, f x = f y := fun f => by
      have hall : ∀ x y : U, f x = f y := fun x y =>
        (isTotallyDisconnected_of_totallyDisconnectedSpace (f '' Set.univ))
          (f '' Set.univ) Set.Subset.rfl
          (isPreconnected_univ.image f f.continuous.continuousOn)
          ⟨x, Set.mem_univ x, rfl⟩ ⟨y, Set.mem_univ y, rfl⟩
      refine ⟨?_, hall⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun x => Filter.Eventually.of_forall fun y => hall y x
    let x₀ : U := Classical.arbitrary U
    have heqQ : Nonempty (C(U, ℚ_[ℓ]) ≃ ℚ_[ℓ]) :=
      ⟨{ toFun := fun f => f x₀
         invFun := fun z => ContinuousMap.const U z
         left_inv := fun f => by ext y; exact (hconst f).2 x₀ y
         right_inv := fun _ => rfl }⟩
    have heqZ : Nonempty (C(U, ℤ_[ℓ]) ≃ ℤ_[ℓ]) :=
      ⟨{ toFun := fun f => f x₀
         invFun := fun z => ContinuousMap.const U z
         left_inv := fun f => by ext y; exact (hconst f).2 x₀ y
         right_inv := fun _ => rfl }⟩
    exact ⟨hconst, heqQ, heqZ⟩
  · intro U _ _
    have hbijQ := OMA.P_mo_358845.locConst_bij_of_finite (U := U) (Z := ℚ_[ℓ])
    have hbijZ := OMA.P_mo_358845.locConst_bij_of_finite (U := U) (Z := ℤ_[ℓ])
    refine ⟨hbijQ, hbijZ, fun f => ?_,
      OMA.P_mo_358845.cont_equiv_components, OMA.P_mo_358845.cont_equiv_components⟩
    obtain ⟨g, hg⟩ := hbijQ.2 f
    exact ⟨hg ▸ g.isLocallyConstant, fun x y hxy => OMA.P_mo_358845.cont_eq_of_mem_component f hxy⟩
  · intro hsurj
    obtain ⟨g, hg⟩ := hsurj (ContinuousMap.id ℤ_[ℓ])
    have : (g : ℤ_[ℓ] → ℤ_[ℓ]) = id := funext fun x => DFunLike.congr_fun hg x
    exact OMA.P_mo_358845.not_locConst_id_padicInt ℓ (this ▸ g.isLocallyConstant)
  · intro hsurj
    obtain ⟨g, hg⟩ := hsurj ⟨fun z : ℤ_[ℓ] => (z : ℚ_[ℓ]), continuous_subtype_val⟩
    have hlc : IsLocallyConstant (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) := by
      have : (g : ℤ_[ℓ] → ℚ_[ℓ]) = fun z : ℤ_[ℓ] => (z : ℚ_[ℓ]) :=
        funext fun x => DFunLike.congr_fun hg x
      exact this ▸ g.isLocallyConstant
    have hlc_id : IsLocallyConstant (id : ℤ_[ℓ] → ℤ_[ℓ]) := by
      rw [IsLocallyConstant.iff_eventually_eq] at hlc ⊢
      exact fun x => (hlc x).mono fun y hy => Subtype.ext hy
    exact OMA.P_mo_358845.not_locConst_id_padicInt ℓ hlc_id
