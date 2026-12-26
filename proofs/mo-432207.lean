import OMAStatements.S_mo_432207

/-!
Source: https://mathoverflow.net/questions/432207
Credit: @Kay0k1

Fundamental group constraint for capping a circle times sphere boundary by a disk times sphere. Under the van Kampen factorization property the kernel is exactly the normal closure of the boundary generator. In particular a simply connected cap result forces normal generation. No diffeomorphism classification or geometric van Kampen proof.
-/

open OMA.S_mo_432207

theorem OMA.solution : type_of% @OMA.S_mo_432207.main := by
  intro G P _ _ b q kill factor
  let N := Subgroup.normalClosure ({b} : Set G)
  have hb : b ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton b)
  have h : q.ker = N := by
    apply le_antisymm
    · obtain ⟨u,hu⟩ := factor (G ⧸ N) (QuotientGroup.mk' N)
        ((QuotientGroup.eq_one_iff b).mpr hb)
      intro x hx
      change q x = 1 at hx
      apply (QuotientGroup.eq_one_iff x).mp
      change (QuotientGroup.mk' N) x = 1
      rw [← hu,hx,map_one]
    · apply Subgroup.normalClosure_le_normal
      exact Set.singleton_subset_iff.mpr (show b ∈ q.ker from kill)
  refine ⟨h, ?_⟩
  intro hp
  change N = ⊤
  rw [← h]
  exact top_unique fun x _ => show q x = 1 from hp.elim _ _
