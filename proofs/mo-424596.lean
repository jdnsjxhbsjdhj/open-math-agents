import OMAStatements.S_mo_424596
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_424596

section
variable {G R M : Type} [Group G] [Fintype G] [CommRing R] (u : Rˣ)
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]

lemma rey_apply (m : M) : reynolds G R M u m = (↑u⁻¹ : R) • ∑ g : G, g • m := rfl

lemma inv_card (hu : (u : R) = (Fintype.card G : R)) (m : M) :
    (↑u⁻¹ : R) • (Fintype.card G • m) = m := by
  rw [← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul, Units.inv_mul, one_smul]

lemma rey_mem (m : M) : reynolds G R M u m ∈ invariantsSubmodule G R M := by
  intro g
  rw [rey_apply, smul_comm, Finset.smul_sum]
  congr 1
  simp only [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

lemma rey_fix (hu : (u : R) = (Fintype.card G : R)) (m : M)
    (hm : m ∈ invariantsSubmodule G R M) : reynolds G R M u m = m := by
  have h : ∀ g : G, g • m = m := hm
  rw [rey_apply]
  simp only [h, Finset.sum_const, Finset.card_univ]
  exact inv_card u hu m

lemma cocycle (hu : (u : R) = (Fintype.card G : R)) (c : G → M)
    (hc : ∀ g h : G, c (g * h) = c g + g • c h) :
    ∃ m : M, ∀ g : G, c g = g • m - m := by
  refine ⟨-((↑u⁻¹ : R) • ∑ h : G, c h), fun g => ?_⟩
  have h1 : ∑ h : G, c (g * h) = ∑ h : G, c h :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum] at h1
  have h2 := congrArg (fun x => (↑u⁻¹ : R) • x) h1
  simp only [smul_add] at h2
  rw [inv_card u hu] at h2
  rw [smul_neg, smul_comm g, ← h2]
  abel

end
end OMA_Helpers

open OMA.S_mo_424596 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_424596.main := by
  intro G R _ _ _ u hu
  refine ⟨?_, ?_⟩
  · intro M _ _ _ _
    refine ⟨rey_mem u, rey_fix u hu, fun m => rey_fix u hu _ (rey_mem u m), ⟨?_, ?_⟩,
      cocycle u hu⟩
    · rw [Submodule.disjoint_def]
      intro m hm hk
      rw [← rey_fix u hu m hm]
      exact hk
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro m
      refine Submodule.mem_sup.2 ⟨_, rey_mem u m, m - reynolds G R M u m, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, rey_fix u hu _ (rey_mem u m), sub_self]
  · intro A B C _ _ _ _ _ _ _ _ _ _ _ _ i p hi hp hinj hsurj hex
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨b, rfl⟩ := hsurj c
      refine ⟨reynolds G R B u b, rey_mem u b, ?_⟩
      rw [← rey_fix u hu _ hc, rey_apply, rey_apply, map_smul, map_sum]
      simp only [hp]
    · intro b hb h0
      have h : b ∈ LinearMap.range i := hex ▸ (LinearMap.mem_ker.2 h0)
      obtain ⟨a, rfl⟩ := h
      exact ⟨a, fun g => hinj ((hi g a).trans (hb g)), rfl⟩
