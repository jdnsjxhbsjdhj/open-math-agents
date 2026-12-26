import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1

open scoped ContDiff Manifold
open TopologicalSpace

private theorem globalChart {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (U : Opens M) (x : M)
    (hs : (chartAt (EuclideanSpace ℝ (Fin 2)) x).source = U)
    (ht : (chartAt (EuclideanSpace ℝ (Fin 2)) x).target = Set.univ) :
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) U (EuclideanSpace ℝ (Fin 2)) ∞) := by
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hy (y : EuclideanSpace ℝ (Fin 2)) : y ∈ e.target := ht.symm ▸ Set.mem_univ y
  refine ⟨{ toFun := fun z => e z.val
            invFun := fun y => ⟨e.symm y, by change e.symm y ∈ (U : Set M); rw [← hs]; exact e.map_target (hy y)⟩
            left_inv := fun z => Subtype.ext (e.left_inv (hs.symm ▸ z.property))
            right_inv := fun y => e.right_inv (hy y)
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }⟩
  · exact contMDiffOn_chart.comp_contMDiff contMDiff_subtype_val
      (fun z => hs.symm ▸ z.property)
  · apply (ContMDiff.subtypeVal_comp_iff U _).mp
    have h : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := contMDiffOn_chart_symm
    rw [ht] at h
    exact contMDiffOn_univ.mp h

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro q
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  apply globalChart _ (-q)
  · change (stereographic' 2 (- -q)).source = {q}ᶜ
    rw [neg_neg, stereographic'_source]
  · exact stereographic'_target _
