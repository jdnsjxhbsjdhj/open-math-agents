import OMAStatements.S_mo_426050

namespace OMA.P_mo_426050

open OMA.S_mo_426050 Topology Filter

variable {R G : Type} [Ring R] [TopologicalSpace R]

lemma ind : @IsInducing _ _ (coeffTopology R G) _ (fun (x : MonoidAlgebra R G) (g : G) => x.coeff g) :=
  letI := coeffTopology R G
  ⟨rfl⟩

lemma cont_coeff (g : G) : @Continuous _ _ (coeffTopology R G) _ (fun x : MonoidAlgebra R G => x.coeff g) :=
  letI := coeffTopology R G
  (continuous_apply g).comp ind.continuous

lemma tendsto_iff {ι : Type} {l : Filter ι} {f : ι → MonoidAlgebra R G} {x : MonoidAlgebra R G} :
    Tendsto f l (@nhds _ (coeffTopology R G) x) ↔ ∀ g, Tendsto (fun i => (f i).coeff g) l (𝓝 (x.coeff g)) := by
  letI := coeffTopology R G
  rw [ind.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

lemma tendsto_single {u : G → G} (hu : Function.Injective u) :
    Tendsto (fun g => MonoidAlgebra.single (u g) (1 : R)) cofinite (@nhds _ (coeffTopology R G) 0) := by
  rw [tendsto_iff]
  intro h
  refine tendsto_const_nhds.congr' ?_
  have hfin : {g | u g = h}.Finite := Set.Subsingleton.finite fun a ha b hb => hu (ha.trans hb.symm)
  filter_upwards [hfin.compl_mem_cofinite] with g hg
  have hg' : u g ≠ h := hg
  classical
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hg']
  rfl

lemma finite_of_ring [Nontrivial R] [T2Space R] [Group G]
    (h : @IsTopologicalRing (MonoidAlgebra R G) (coeffTopology R G) _) : Finite G := by
  by_contra hG
  rw [not_finite_iff_infinite] at hG
  letI := coeffTopology R G
  have h1 := (tendsto_single (R := R) (G := G) Function.injective_id).mul (tendsto_single (R := R) inv_injective)
  have h2 : (fun g : G => MonoidAlgebra.single (id g) (1 : R) * MonoidAlgebra.single g⁻¹ (1 : R)) = fun _ => 1 := by
    funext g
    rw [MonoidAlgebra.single_mul_single, id, mul_inv_cancel, mul_one]
    rfl
  rw [h2, mul_zero] at h1
  have h3 := tendsto_iff.1 h1 1
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [MonoidAlgebra.coeff_one_one] at h4
  exact zero_ne_one h4

lemma sum_single_sub [Group G] (x : MonoidAlgebra R G) (g : G) (r : R) :
    ((x - MonoidAlgebra.single g r).coeff.sum fun _ r => r) = (x.coeff.sum fun _ r => r) - r := by
  have : (x - MonoidAlgebra.single g r).coeff = x.coeff - Finsupp.single g r := rfl
  rw [this, Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

lemma dense_aug [Group G] (hG : Infinite G) : @Dense _ (coeffTopology R G) (augmentationIdeal R G) := by
  letI := coeffTopology R G
  intro x
  let s := x.coeff.sum fun _ r => r
  have hs : ∀ g : G, x - MonoidAlgebra.single g s ∈ augmentationIdeal R G := by
    intro g
    show _ = _
    rw [sum_single_sub, sub_self]
  have ht : Tendsto (fun g : G => x - MonoidAlgebra.single g s) cofinite (𝓝 x) := by
    rw [tendsto_iff]
    intro h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Set.finite_singleton h).compl_mem_cofinite] with g hg
    have hg' : g ≠ h := hg
    classical
    show x.coeff h = (x.coeff - Finsupp.single g s) h
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg hg', sub_zero]
  exact mem_closure_of_tendsto ht (Eventually.of_forall hs)

lemma closed_aug [IsTopologicalRing R] [T2Space R] [Finite G] :
    @IsClosed _ (coeffTopology R G) (augmentationIdeal R G) := by
  letI := coeffTopology R G
  haveI := Fintype.ofFinite G
  have h : augmentationIdeal R G = {x : MonoidAlgebra R G | ∑ g, x.coeff g = 0} := by
    ext x
    show _ = _ ↔ _ = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [h]
  exact isClosed_eq (continuous_finset_sum _ fun g _ => cont_coeff g) continuous_const

lemma ring_of_finite [IsTopologicalRing R] [Group G] [Finite G] :
    @IsTopologicalRing (MonoidAlgebra R G) (coeffTopology R G) _ := by
  letI := coeffTopology R G
  haveI := Fintype.ofFinite G
  classical
  have hmul : ContinuousMul (MonoidAlgebra R G) := by
    refine ⟨ind.continuous_iff.2 (continuous_pi fun g => ?_)⟩
    have h : (fun p : MonoidAlgebra R G × MonoidAlgebra R G => (p.1 * p.2).coeff g) =
        fun p => ∑ a, ∑ b, if a * b = g then p.1.coeff a * p.2.coeff b else 0 := by
      funext p
      rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun a => by simp [Finsupp.sum])]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun b => by simp)]
    show Continuous fun p : MonoidAlgebra R G × MonoidAlgebra R G => (p.1 * p.2).coeff g
    rw [h]
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
    by_cases hab : a * b = g
    · simp only [if_pos hab]
      exact ((cont_coeff a).comp continuous_fst).mul ((cont_coeff b).comp continuous_snd)
    · simp only [if_neg hab]
      exact continuous_const
  have hadd : ContinuousAdd (MonoidAlgebra R G) := by
    refine ⟨ind.continuous_iff.2 (continuous_pi fun g => ?_)⟩
    exact ((cont_coeff g).comp continuous_fst).add ((cont_coeff g).comp continuous_snd)
  have hneg : ContinuousNeg (MonoidAlgebra R G) := by
    refine ⟨ind.continuous_iff.2 (continuous_pi fun g => ?_)⟩
    exact (cont_coeff g).neg
  exact { hmul, hadd, hneg with }

lemma compact_imp [Nontrivial R] [T2Space R] [Group G] (τ : TopologicalSpace (MonoidAlgebra R G))
    (hτ : ∀ g : G, Continuous fun x : MonoidAlgebra R G => x.coeff g) (hc : CompactSpace (MonoidAlgebra R G)) :
    CompactSpace R ∧ Finite G := by
  classical
  refine ⟨?_, ?_⟩
  · have hs : Function.Surjective fun x : MonoidAlgebra R G => x.coeff 1 := fun r =>
      ⟨MonoidAlgebra.single 1 r, by simp [MonoidAlgebra.coeff_single]⟩
    exact hs.compactSpace (hτ 1)
  · have hcont : Continuous fun (x : MonoidAlgebra R G) (g : G) => x.coeff g := continuous_pi hτ
    have hcl := (isCompact_range hcont).isClosed
    have hmem : (fun _ : G => (1 : R)) ∈ Set.range fun (x : MonoidAlgebra R G) (g : G) => x.coeff g := by
      have ht : Tendsto (fun (S : Finset G) (g : G) =>
          (MonoidAlgebra.ofCoeff (Finsupp.indicator S fun _ _ => (1 : R))).coeff g) atTop (𝓝 fun _ => 1) := by
        rw [tendsto_pi_nhds]
        intro g
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop {g}] with S hS
        have hg : g ∈ S := hS (Finset.mem_singleton_self g)
        exact (Finsupp.indicator_of_mem hg (fun _ _ => (1 : R))).symm
      exact hcl.mem_of_tendsto ht (Eventually.of_forall fun S => ⟨_, rfl⟩)
    obtain ⟨x, hx⟩ := hmem
    refine Set.finite_univ_iff.1 (x.coeff.support.finite_toSet.subset fun g _ => ?_)
    have h1 : x.coeff g = 1 := congrFun hx g
    rw [Finset.mem_coe, Finsupp.mem_support_iff, h1]
    exact one_ne_zero

lemma compact_of [IsTopologicalRing R] [T2Space R] [Group G] (hR : CompactSpace R) (hG : Finite G) :
    letI := coeffTopology R G
    CompactSpace (MonoidAlgebra R G) ∧ CompactSpace (MonoidAlgebra R G)ˣ ∧ IsCompact (unitNormalizer R G) := by
  letI := coeffTopology R G
  haveI : IsTopologicalRing (MonoidAlgebra R G) := ring_of_finite
  have hinj : Function.Injective fun (x : MonoidAlgebra R G) (g : G) => x.coeff g := fun x y h =>
    MonoidAlgebra.ext (DFunLike.coe_injective h)
  have hemb : IsEmbedding fun (x : MonoidAlgebra R G) (g : G) => x.coeff g := ⟨ind, hinj⟩
  haveI : T2Space (MonoidAlgebra R G) := hemb.t2Space
  have hsurj : Function.Surjective fun (x : MonoidAlgebra R G) (g : G) => x.coeff g := fun f =>
    ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), by funext g; simp⟩
  have hce : IsClosedEmbedding fun (x : MonoidAlgebra R G) (g : G) => x.coeff g :=
    ⟨hemb, by rw [hsurj.range_eq]; exact isClosed_univ⟩
  haveI hc : CompactSpace (MonoidAlgebra R G) := hce.compactSpace
  haveI hu : CompactSpace (MonoidAlgebra R G)ˣ := inferInstance
  refine ⟨hc, hu, IsClosed.isCompact ?_⟩
  have hset : unitNormalizer R G = ⋂ g : G,
      ((⋃ h : G, {u : (MonoidAlgebra R G)ˣ | (u : MonoidAlgebra R G) * MonoidAlgebra.of R G g *
        ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) = MonoidAlgebra.of R G h}) ∩
      ⋃ h : G, {u : (MonoidAlgebra R G)ˣ | ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) * MonoidAlgebra.of R G g *
        (u : MonoidAlgebra R G) = MonoidAlgebra.of R G h}) := by
    ext u
    simp only [unitNormalizer, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
  rw [hset]
  refine isClosed_iInter fun g => IsClosed.inter ?_ ?_
  · exact isClosed_iUnion_of_finite fun h => isClosed_eq
      ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv) continuous_const
  · exact isClosed_iUnion_of_finite fun h => isClosed_eq
      ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val) continuous_const

lemma finite_of_closed [Nontrivial R] [Group G] (h : @IsClosed _ (coeffTopology R G) (augmentationIdeal R G)) : Finite G := by
  by_contra hG
  rw [not_finite_iff_infinite] at hG
  letI := coeffTopology R G
  have h1 := (dense_aug (R := R) hG).closure_eq
  rw [h.closure_eq] at h1
  have h2 : MonoidAlgebra.single (1 : G) (1 : R) ∈ augmentationIdeal R G := h1 ▸ Set.mem_univ _
  have h3 : ((MonoidAlgebra.single (1 : G) (1 : R)).coeff.sum fun _ r => r) = 0 := h2
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl] at h3
  exact one_ne_zero h3

end OMA.P_mo_426050

open OMA.S_mo_426050 OMA.P_mo_426050 in
theorem OMA.solution : type_of% @OMA.S_mo_426050.main := by
  intro R G _ _ _ _ _ _
  exact ⟨⟨finite_of_ring, fun _ => ring_of_finite⟩, ⟨finite_of_closed, fun _ => closed_aug⟩, dense_aug, compact_imp,
    compact_of⟩
