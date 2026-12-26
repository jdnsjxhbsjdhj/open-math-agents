import OMAStatements.S_mo_513564
import Mathlib

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_513564.main := by
  refine ⟨?_, ?_, by intros; rfl⟩
  · intro K A B1 C1 B2 C2 _ _ _ _ _ _ _ _ _ _ _ i1 p1 i2 p2 fB fC hi1 hp1 hex1 hi2 hp2 hex2 hsq1 hsq2
    have e : ker fB ≃ₗ[K] ker fC := .ofBijective (p1.restrict fun b h => by simp [← hsq2, mem_ker.1 h])
      ⟨(injective_restrict_iff _).2 <| disjoint_ker.2 fun b hb h => ?_, fun ⟨c, hc⟩ => ?_⟩
    · refine ⟨?i, ?s, and_congr ?i ?s, ⟨e⟩⟩
      · simp only [← ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
        exact e.toEquiv.subsingleton_congr
      refine ⟨fun h c => ?_, fun h b => ?_⟩
      · obtain ⟨b, rfl⟩ := hp2 c
        obtain ⟨b, rfl⟩ := h b
        exact ⟨_, (hsq2 b).symm⟩
      obtain ⟨c, hc⟩ := h (p2 b)
      obtain ⟨b1, rfl⟩ := hp1 c
      obtain ⟨a, ha⟩ : b - fB b1 ∈ range i2 := hex2 ▸ by simp [hsq2, hc]
      exact ⟨b1 + i1 a, by simp [hsq1, ha]⟩
    · obtain ⟨a, rfl⟩ : b ∈ range i1 := hex1 ▸ h
      simpa [hsq1, map_eq_zero_iff _ hi1, map_eq_zero_iff _ hi2] using hb
    obtain ⟨b, rfl⟩ := hp1 c
    obtain ⟨a, ha⟩ : fB b ∈ range i2 := hex2 ▸ by simpa [hsq2] using hc
    exact ⟨⟨b - i1 a, by simp [hsq1, ha]⟩, by ext; simp [mem_ker.1 (hex1.le (mem_range_self i1 a))]⟩
  · intro K A B1 C1 B2 C2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i1 p1 i2 p2 hi1 hp1 hex1 hi2 hp2 hex2
    have h1 := p1.finrank_range_add_finrank_ker
    have h2 := p2.finrank_range_add_finrank_ker
    rw [range_eq_top.2 hp1, finrank_top, ← hex1, finrank_range_of_inj hi1] at h1
    rw [range_eq_top.2 hp2, finrank_top, ← hex2, finrank_range_of_inj hi2] at h2
    omega
