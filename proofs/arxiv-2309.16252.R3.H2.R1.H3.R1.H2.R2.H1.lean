import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2

/-!
# Simultaneous conjugate generation across arbitrary nilpotent layers
-- Credit: @magnusbjorklof

Use all words of length h in the generators and identity. For a supplement K,
joining K to its conjugates by the generators crosses one layer. Indeed,
after adjoining the derived group of the layer, the resulting subgroup
is normalized by every generator. Its quotient is abelian, hence trivial.
In the finite nilpotent quotient of the layer, any proper image lies in a
normal maximal subgroup containing its commutator group. This removes
the derived group from the generating list. Iterate without changing the
alphabet for different choices of K or the series.

Related single-layer statements on the LTS wiki, unverified as of writing,
are declarations 2470224 and 2377237. This proof is independent.
-/
namespace LayerLift

open Function Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

theorem nil_lift {N J : Subgroup G} [N.Normal]
    {A : Type} [Group A] [Finite A] [Group.IsNilpotent A]
    (p : N →* A) (onto : Surjective p) (inside : ∀ x : N, p x = 1 → (x : G) ∈ J)
    (h : J ⊔ ⁅N,N⁆ = ⊤) : J = ⊤ := by
  have full : (J.subgroupOf N).map p = ⊤ := by
    refine (eq_top_or_exists_le_coatom _).resolve_right ?_
    rintro ⟨M,hm,le⟩
    have := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
    obtain ⟨a,-,ha⟩ := SetLike.exists_of_lt hm.lt_top
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨j,hj,z,hz,e⟩ := mem_sup_of_normal_right.1 (h.ge (mem_top x.1))
    obtain ⟨y,hy,rfl⟩ := N.map_subtype_commutator.ge hz
    apply ha
    -- the image of `x * y⁻¹ ∈ J` lies in `M`, and so does the image of the commutator element `y`
    simpa using M.mul_mem (le ⟨x * y⁻¹, by simpa [mem_subgroupOf, ← e] using hj, rfl⟩)
      ((map_commutator _ _ p).trans_le ((commutator_mono le_top le_top).trans
        (Normal.commutator_le_of_self_sup_commutative_eq_top
          (hm.2 _ (left_lt_sup.2 (mt zpowers_le.1 ha))) inferInstance)) (mem_map_of_mem p hy))
  have : N ≤ J := subgroupOf_eq_top.1 (by
    rw [← sup_eq_left.2 (show p.ker ≤ J.subgroupOf N from inside), ← comap_map_eq, full, comap_top])
  rw [← h, sup_eq_left.2 (N.commutator_le_self.trans this)]

/-- Every generator normalizes the intermediate subgroup once the
derived subgroup of the layer and the generator conjugates are present. -/
theorem one_step [Finite G] (perfect : commutator G = ⊤)
    {s : Set G} (gen : closure s = ⊤)
    {K N J : Subgroup G} [N.Normal] (cov : K ⊔ N = ⊤)
    (base : K ≤ J) (derived : ⁅N,N⁆ ≤ J)
    (images : ∀ x ∈ s, K.map (MulAut.conj x) ≤ J) : J = ⊤ := by
  have split (x : G) := mem_sup_of_normal_right.1 (cov.ge (mem_top x))
  have : J.Normal := by
    apply normalizer_eq_top_iff.1
    apply top_unique
    rw [← gen,closure_le]
    intro x hx
    apply mem_normalizer_iff_map_conj_eq.2
    refine eq_of_le_of_card_ge ?_ (card_map_of_injective (MulAut.conj x).injective).ge
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := split y
    rw [map_mul]
    refine J.mul_mem (images x hx ⟨b,hb,rfl⟩) ?_
    obtain ⟨k,hk,n,hn,rfl⟩ := split x
    -- `n z n⁻¹ = ⁅n,z⁆ z` lies in `J`, and so does its conjugate by `k`
    simpa [commutatorElement_def, mul_assoc] using J.mul_mem (J.mul_mem (base hk)
      (J.mul_mem (derived (commutator_mem_commutator hn hz)) ((J.mul_mem_cancel_left (base hb)).1 hy)))
      (J.inv_mem (base hk))
  let p := QuotientGroup.mk' J
  have lift (x : G) : ∃ n ∈ N, p x = p n := by
    obtain ⟨k,hk,n,hn,rfl⟩ := split x
    exact ⟨n,hn,by simp [show p k = 1 from (QuotientGroup.eq_one_iff _).2 (base hk)]⟩
  apply top_unique
  rw [← perfect]
  apply commutator_le.2
  intro x _ y _
  obtain ⟨a,ha,ea⟩ := lift x
  obtain ⟨b,hb,eb⟩ := lift y
  apply (QuotientGroup.eq_one_iff _).1
  change p ⁅x,y⁆ = 1
  rw [map_commutatorElement,ea,eb,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (derived (commutator_mem_commutator ha hb))

end LayerLift

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2.H1 := by
  -- All words of length h in the padded alphabet (identity and generators) form a common list,
  -- independent of the choice of supplement and of the normal series.
  rintro d h G _ _ perf ⟨s,hs,gen⟩
  -- pad the identity and the generators to a list of the prescribed size
  obtain ⟨a,⟨idx,eid⟩,hit⟩ : ∃ a : Fin (d+1) → G, (∃ i, a i = 1) ∧ ∀ x ∈ s, ∃ i, a i = x :=
    ⟨fun i => s.toList.getD i 1, ⟨Fin.last d, List.getD_eq_default _ _ (by simpa)⟩, fun x hx => by
      obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
      exact ⟨⟨n, by simp at hn; omega⟩, List.getD_eq_getElem _ _ hn⟩⟩
  induction h with
  | zero => exact ⟨1, fun K N z _ _ _ cov =>
      top_unique (le_iSup_of_le ⟨0, by simp⟩ fun x _ => ⟨x, by simp_all, by simp⟩)⟩
  | succ h ih =>
    obtain ⟨c,hc⟩ := ih
    rw [pow_succ]
    refine ⟨(fun i j => c i * a j).uncurry ∘ finProdFinEquiv.symm,
      fun K N z normal mono layers cov => ?_⟩
    have := normal (h+1)
    let L : Subgroup G := ⨆ j, K.map (MulAut.conj (a j))
    have inc (j) : K.map (MulAut.conj (a j)) ≤ L ⊔ N h ⊔ ⁅N (h+1), N (h+1)⁆ :=
      le_sup_left.trans' (le_sup_left.trans' (le_iSup_of_le j le_rfl))
    obtain ⟨A,_,_,_,p,sur,inside⟩ := layers h (by omega)
    rw [eq_top_iff, ← hc L N z normal (fun i _ => mono i (by omega)) (fun i _ => layers i (by omega))
      (LayerLift.nil_lift p sur (fun x hx => Subgroup.mem_sup_right (inside x hx))
        (LayerLift.one_step perf gen cov (fun x hx => inc idx ⟨x,hx,by simp [eid]⟩)
          le_sup_right fun x hx => by obtain ⟨j,rfl⟩ := hit x hx; exact inc j))]
    refine iSup_le fun i => (Subgroup.map_iSup _ _).trans_le
      (iSup_le fun j => le_iSup_of_le (finProdFinEquiv (i,j)) ?_)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [mul_assoc]⟩
