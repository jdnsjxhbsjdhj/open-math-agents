import OMAStatements.S_mo_199168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199168.main := by
  refine ⟨?_, ?_⟩
  · intro G A B C _ _ _ _ _ _ _ _ d e hd he hed
    refine ⟨fun g b a hb => ⟨by rw [he, hb, smul_zero], by rw [smul_add, hd]⟩, ?_⟩
    intro hA hB
    have inv : ∀ (M : Type) [AddCommGroup M] [DistribMulAction G M] (x : M) (g : G),
        g • (∑ h : G, h • x) = ∑ h : G, h • x := by
      intro M _ _ x g
      rw [Finset.smul_sum]
      simp only [smul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • x)
    refine ⟨?_, ?_⟩
    · intro b hb h
      choose a ha using h
      obtain ⟨a', ha'⟩ := hA.2 (∑ g, a g)
      have ha2 : Fintype.card G • a' = ∑ g, a g := ha'
      have key : Fintype.card G • (b + d a') = ∑ g : G, g • b := by
        rw [smul_add, ← map_nsmul, ha2, map_sum]
        simp only [← ha]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
        abel
      refine ⟨b + d a', fun g => hB.1 ?_, by rw [map_add, hb, hed, add_zero], a', by abel⟩
      change Fintype.card G • (g • (b + d a')) = Fintype.card G • (b + d a')
      rw [smul_comm, key, inv]
    · intro a h
      obtain ⟨a', ha'⟩ := hA.2 (∑ g : G, g • a)
      have ha2 : Fintype.card G • a' = ∑ g : G, g • a := ha'
      refine ⟨a', fun g => hA.1 ?_, hB.1 ?_⟩
      · change Fintype.card G • (g • a') = Fintype.card G • a'
        rw [smul_comm, ha2, inv]
      · change Fintype.card G • d a' = Fintype.card G • d a
        rw [← map_nsmul, ha2, map_sum]
        simp only [hd, h]
        rw [Finset.sum_const, Finset.card_univ]
  · exact ⟨AddMonoidHom.mk' (fun a : ZMod 2 => if a = 0 then (0 : ZMod 4) else 2) (by decide),
      by decide, by decide, by decide, by decide⟩
