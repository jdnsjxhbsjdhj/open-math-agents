import OMAStatements.S_mo_353030
import Mathlib

open OMA.S_mo_353030

theorem OMA.solution : type_of% @OMA.S_mo_353030.main := by
  refine ⟨?_, ?_⟩
  · intro K TX' TY TX _ _ _ _ _ _ _ _ _ _ df dg
    have hker : ∀ (u : TX') (v : TY), (u, v) ∈ LinearMap.ker (transMap df dg) ↔ df u = dg v := by
      intro u v
      change df u + -(dg v) = 0 ↔ df u = dg v
      rw [← sub_eq_add_neg, sub_eq_zero]
    have hrange : LinearMap.range (transMap df dg) = LinearMap.range df ⊔ LinearMap.range dg := by
      ext w
      simp only [LinearMap.mem_range, Submodule.mem_sup]
      constructor
      · rintro ⟨⟨u, v⟩, rfl⟩
        exact ⟨df u, ⟨u, rfl⟩, -(dg v), ⟨-v, map_neg dg v⟩, rfl⟩
      · rintro ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, rfl⟩
        refine ⟨(u, -v), ?_⟩
        change df u + -(dg (-v)) = df u + dg v
        rw [map_neg, neg_neg]
    have hsurj_iff : Function.Surjective (transMap df dg) ↔
        LinearMap.range df ⊔ LinearMap.range dg = ⊤ := by
      rw [← LinearMap.range_eq_top, hrange]
    have hrn := LinearMap.finrank_range_add_finrank_ker (transMap df dg)
    rw [Module.finrank_prod] at hrn
    have hle_rng : Module.finrank K (LinearMap.range (transMap df dg)) ≤ Module.finrank K TX :=
      Submodule.finrank_le _
    refine ⟨hker, hsurj_iff, fun hs => ?_, by omega, ?_⟩
    · rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hrn; omega
    · constructor
      · intro hlt hs
        rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hrn; omega
      · intro hns
        have hlt_sub : LinearMap.range (transMap df dg) < ⊤ :=
          lt_top_iff_ne_top.mpr fun ht => hns (LinearMap.range_eq_top.mp ht)
        have hlt_fr : Module.finrank K (LinearMap.range (transMap df dg)) < Module.finrank K TX := by
          simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_sub
        omega
  · intro K TX' TY TX _ _ _ _ _ _ _ df dg hdg
    refine ⟨fun w => ?_, fun u => ?_⟩
    · obtain ⟨v, hv⟩ := hdg (-w)
      refine ⟨(0, v), ?_⟩
      change df 0 + -(dg v) = w
      rw [map_zero, zero_add, hv, neg_neg]
    · obtain ⟨v, hv⟩ := hdg (df u)
      refine ⟨v, ?_⟩
      change df u + -(dg v) = 0
      rw [hv, add_neg_cancel]
