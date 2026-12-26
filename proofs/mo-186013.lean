import OMAStatements.S_mo_186013
open scoped Manifold ContDiff Topology unitInterval
open Filter OMA.S_mo_186013.SemiFlat

theorem OMA.solution : type_of% @OMA.S_mo_186013.main := by
  intro E _ _ H _ J V _ _ _ ι L D hc
  obtain ⟨B, hB, P, tP, p, h, ⟨r, hr1, hr2, hr3⟩, hm⟩ := hc
  have hne : ∀ i a, p a ∈ B.U i → r i a ≠ 0 := by
    intro i a ha h0
    have := hr1 i a ha
    simp [h0] at this
  have hg : ∀ i j x, x ∈ B.U i → x ∈ B.U j →
      B.g i j =ᶠ[𝓝 x] fun _ => B.g i j x := by
    intro i j x hi hj
    obtain ⟨⟨a, rfl⟩, -⟩ := hm x
    rw [← h.isLocalHomeomorph.map_nhds_eq a]
    have hpc := h.continuous.continuousAt (x := a)
    refine Filter.eventually_map.2 ?_
    filter_upwards [hr2 i a hi, hr2 j a hj, hpc ((B.opened i).mem_nhds hi),
      hpc ((B.opened j).mem_nhds hj)] with b h1 h2 h3 h4
    have e1 := hr3 i j b h3 h4
    have e2 := hr3 i j a hi hj
    rw [h1, h2, e2] at e1
    exact (mul_right_cancel₀ (hne j a hj) e1).symm
  refine ⟨B, hB, ⟨fun _ _ => 0, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact contMDiffOn_const
  · intro i x _ v
    simp
  · intro i j x hi hj v
    have : mfderiv J 𝓘(ℝ, ℂ) (B.g i j) x = 0 := by
      rw [(hg i j x hi hj).mfderiv_eq]
      exact mfderiv_const
    simp [mvfderiv, this]
  · intro x
    obtain ⟨a, ha⟩ := hm x
    obtain ⟨G, hG0, hG1, hGp⟩ : ∃ G : C(I, P), G 0 = a ∧ G 1 = a ∧
        ∀ t, p (G t) = D.orbit x t :=
      ⟨h.liftPath (D.orbit x) a ((D.orbit x).source.trans a.2.symm),
        h.liftPath_zero _ _ _, congrArg Subtype.val ha,
        fun t => congrFun (h.liftPath_lifts _ _ _) t⟩
    have hev : ∀ i t, D.orbit x t ∈ B.U i → ∀ᶠ s in 𝓝 t, r i (G s) = r i (G t) := by
      intro i t ht
      exact G.continuous.continuousAt.eventually (hr2 i (G t) (by rwa [hGp]))
    intro i hi w
    have hia : p a ∈ B.U i := by rw [a.2]; exact hi
    refine ⟨⟨fun j t => r j (G t) * (w / r i a), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro j k t hj hk
      simp only
      rw [hr3 j k (G t) (by rwa [hGp]) (by rwa [hGp]), hGp, mul_assoc]
    · intro j t hj
      filter_upwards [hev j t hj] with s hs
      simp [hs]
    · simp only [hG0]
      field_simp [hne i a hia]
    · intro z ⟨hz1, hz2⟩ hz0
      choose c hc using fun t => B.cover (D.orbit x t)
      have key : ∀ j t, D.orbit x t ∈ B.U j →
          z j t / r j (G t) = z (c t) t / r (c t) (G t) := by
        intro j t hj
        have h1 : p (G t) ∈ B.U j := by rwa [hGp]
        have h2 : p (G t) ∈ B.U (c t) := by rw [hGp]; exact hc t
        have e := hr3 j (c t) (G t) h1 h2
        have n1 := hne j _ h1
        have n2 := hne _ _ h2
        rw [div_eq_div_iff n1 n2, hz1 j (c t) t hj (hc t), e, hGp]
        ring
      have hl : IsLocallyConstant (fun t => z (c t) t / r (c t) (G t)) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro t
        have ho := (D.orbit x).continuous.continuousAt.eventually
          ((B.opened (c t)).mem_nhds (hc t))
        filter_upwards [hev _ t (hc t), hz2 _ t (hc t), ho] with s h1 h2 h3
        have h4 := h2.2
        simp at h4
        rw [← key (c t) s h3, h1, h4]
      have e := hl.apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ (0 : I)) (Set.mem_univ 1)
      rw [← key i 0 (by simpa using hi), ← key i 1 (by simpa using hi), hG0, hG1] at e
      rw [← hz0]
      exact ((div_left_inj' (hne i a hia)).1 e).symm
