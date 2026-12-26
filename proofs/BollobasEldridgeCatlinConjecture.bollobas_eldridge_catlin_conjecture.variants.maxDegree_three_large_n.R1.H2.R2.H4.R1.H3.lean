import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1
import Mathlib

/-! Extend the guest to a maximal graph compatible with its coloring. -/

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H3

open SimpleGraph OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1

private theorem classical_degree_bound {n k : ℕ} (F : SimpleGraph (Fin n))
    [inst : DecidableRel F.Adj] (h : F.maxDegree ≤ k) :
    letI : DecidableRel F.Adj := Classical.decRel F.Adj
    F.maxDegree ≤ k := by
  have hinst : inst = Classical.decRel F.Adj := Subsingleton.elim _ _
  subst inst
  exact h

private theorem saturate : H3 := by
  intro n F instF c hF hc
  classical
  let S : Set (SimpleGraph (Fin n)) :=
    {G | F ≤ G ∧ G.maxDegree ≤ 3 ∧ ∀ u v, G.Adj u v → c u ≠ c v}
  have hFmem : F ∈ S := ⟨le_rfl, classical_degree_bound F hF.le, hc⟩
  obtain ⟨G, hG, hmax⟩ := S.toFinite.exists_maximal ⟨F, hFmem⟩
  have hGprop : F ≤ G ∧ G.maxDegree ≤ 3 ∧ ∀ u v, G.Adj u v → c u ≠ c v := hG
  have hFG := hGprop.1
  have hGmax : G.maxDegree = 3 := by
    have hh : F.maxDegree ≤ G.maxDegree := F.maxDegree_le_of_forall_degree_le _ fun v =>
      (F.degree_le_of_le (v := v) hFG).trans (G.degree_le_maxDegree v)
    omega
  refine ⟨G, Classical.decRel G.Adj, hFG, hGmax, hGprop.2.2, ?_⟩
  intro u v huv hu hv
  by_contra huv'
  have hne : u ≠ v := fun h => huv (congrArg c h)
  let E := SimpleGraph.edge u v
  let G' := G ⊔ E
  have hGG' : G < G' := G.lt_sup_edge u v hne huv'
  have hdeg : G'.maxDegree ≤ 3 := by
    apply G'.maxDegree_le_of_forall_degree_le
    intro w
    have hNbr := SimpleGraph.neighborFinset_sup (G₁ := G) (G₂ := E) w
    have hEC : (E.neighborFinset w).card ≤ 1 := by
      have hsub : E.neighborFinset w ⊆ {if w = u then v else u} := by
        intro z hz
        have he : (w = u ∧ z = v ∨ w = v ∧ z = u) ∧ w ≠ z :=
          (SimpleGraph.edge_adj u v w z).mp ((E.mem_neighborFinset w z).mp hz)
        rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [hne.symm]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    by_cases hw : w = u ∨ w = v
    · have hwdeg : G.degree w < 3 := by
        rcases hw with rfl | rfl
        · exact hu
        · exact hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNbr]
      have hbound := Finset.card_union_le (G.neighborFinset w) (E.neighborFinset w)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hbound
      omega
    · have hzero : E.neighborFinset w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have he := (SimpleGraph.edge_adj u v w z).mp ((E.mem_neighborFinset w z).mp hz)
        exact hw (he.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNbr, hzero, Finset.union_empty,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree w).trans hGmax.le
  have hc' : ∀ y z, G'.Adj y z → c y ≠ c z := by
    intro y z hyz
    change G.Adj y z ∨ E.Adj y z at hyz
    rcases hyz with hyz | hyz
    · exact hGprop.2.2 y z hyz
    · rcases ((SimpleGraph.edge_adj u v y z).mp hyz).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
  have hG'mem : G' ∈ S := ⟨hFG.trans hGG'.le, classical_degree_bound G' hdeg, hc'⟩
  exact hGG'.not_ge (hmax hG'mem hGG'.le)

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H3

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1.H3 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H3.saturate
