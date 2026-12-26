import OMAReductions.R_mo_474516_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H2

private lemma exists_not_mem_of_not_fg {G : Type} [Group G]
    (hnot : ¬ Group.FG G) (P : Subgroup G) (hP : P.FG) :
    ∃ x : G, x ∉ P := by
  by_contra h
  push Not at h
  rcases hP with ⟨s, hs⟩
  apply hnot
  refine ⟨s, ?_⟩
  rw [hs]
  ext g
  simp [h g]

end OMA.P_mo_474516_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1.H2 := by
  intro G _ _ hnot
  classical
  have : Nonempty G := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let next : ℕ → {P : Subgroup G // P.FG} → {P : Subgroup G // P.FG} := fun n P =>
    ⟨P.1 ⊔ Subgroup.closure
        (({e n, Classical.choose (OMA.P_mo_474516_R1_H3_R1_H2.exists_not_mem_of_not_fg hnot P.1 P.2)} : Finset G) : Set G),
      P.2.sup ⟨{e n, Classical.choose (OMA.P_mo_474516_R1_H3_R1_H2.exists_not_mem_of_not_fg hnot P.1 P.2)}, rfl⟩⟩
  let F : ℕ → {P : Subgroup G // P.FG} := fun n => Nat.rec ⟨⊥, ⟨∅, by simp⟩⟩ next n
  let H : ℕ → Subgroup G := fun n => (F n).1
  refine ⟨H, fun n => (F n).2, ?_, ?_⟩
  · intro n
    rw [lt_iff_le_and_ne]
    refine ⟨le_sup_left, ?_⟩
    intro heq
    have hx_not :
        Classical.choose (OMA.P_mo_474516_R1_H3_R1_H2.exists_not_mem_of_not_fg hnot (F n).1 (F n).2) ∉
          H n :=
      Classical.choose_spec (OMA.P_mo_474516_R1_H3_R1_H2.exists_not_mem_of_not_fg hnot (F n).1 (F n).2)
    have hx_mem :
        Classical.choose (OMA.P_mo_474516_R1_H3_R1_H2.exists_not_mem_of_not_fg hnot (F n).1 (F n).2) ∈
          H (n + 1) :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
    exact hx_not (heq ▸ hx_mem)
  · rw [eq_top_iff]
    intro g _
    rcases he g with ⟨n, rfl⟩
    have hg : e n ∈ H (n + 1) :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
    exact le_iSup H (n + 1) hg
