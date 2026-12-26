import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! Project a pair cover to its distinguished blocks and two residual neighborhoods. -/
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier analysis of the normalized rows and pins: Kimi K3.1 Pro (OpenCode).
open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro V D P K part meet X s _ t _
  let Y := (P.filter fun p => Disjoint (K p) D ∧ (s ∈ K p ∨ t ∈ K p)).image K
  have back (B) (hb : B ∈ X ∪ Y) : ∃ p ∈ P, K p = B := by
    rcases mem_union.mp hb with h | h
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      exact ⟨p,(mem_filter.mp hp).1,e⟩
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      exact ⟨p,(mem_filter.mp hp).1,e⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hp).2
  · intro B hB
    obtain ⟨p,hp,rfl⟩ := back _ hB
    exact part p hp
  · intro v w hne
    obtain ⟨hit,sep⟩ := meet v w hne
    refine ⟨?_, ?_, ?_⟩
    · intro B hB hv hw
      obtain ⟨p,hp,rfl⟩ := back _ hB
      exact sep p hp hv hw
    · intro B hB C hC hv hw hv' hw'
      obtain ⟨p,hp,rfl⟩ := back _ hB
      obtain ⟨q,hq,rfl⟩ := back _ hC
      have u := hit ((part p hp).1 hv) ((part p hp).1 hw) (sep p hp hv hw)
      exact congrArg K (u.unique ⟨hp,hv,hw⟩ ⟨hq,hv',hw'⟩)
    · intro hv hw hd touch
      obtain ⟨p,⟨hp,hvp,hwp⟩,_⟩ := hit hv hw hd
      refine ⟨K p, ?_, hvp, hwp⟩
      by_cases hg : ∃ z ∈ K p, z ∈ D
      · exact mem_union_left _ (mem_image_of_mem K (mem_filter.mpr ⟨hp,hg⟩))
      · apply mem_union_right
        apply mem_image_of_mem
        refine mem_filter.mpr ⟨hp, disjoint_left.mpr (fun z hz hzd => hg ⟨z,hz,hzd⟩), ?_⟩
        rcases touch with h | rfl | rfl
        · exact (hg ⟨v,hvp,h⟩).elim
        · exact .inl hvp
        · exact .inr hvp
