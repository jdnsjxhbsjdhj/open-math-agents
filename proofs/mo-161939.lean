import OMAStatements.S_mo_161939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161939.main := by
  refine ⟨?_, ?_, fun g r ↦ ⟨fun hg hr ↦ by omega, fun hg ↦ by omega⟩⟩
  · intro X J ι Xk Γ hinj hsub hfin
    have him : (ι '' Xk).Finite :=
      hfin.subset (Set.subset_inter (Set.image_subset_range ι Xk) hsub)
    exact Set.Finite.of_finite_image him hinj.injOn
  · intro K _ V _ _ _ W hlt
    have hq_pos : 0 < Module.finrank K (V ⧸ W) := by
      have h := Submodule.finrank_quotient_add_finrank W
      omega
    obtain ⟨q, hq_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hq_pos
    let b := Module.Basis.ofVectorSpace K (V ⧸ W)
    have hex : ∃ i, b.repr q i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq_ne (b.repr.injective (by ext i; rw [hall i, map_zero, Finsupp.zero_apply]))
    obtain ⟨i, hi⟩ := hex
    let ψ : (V ⧸ W) →ₗ[K] K := (b.coord i)
    let ω : Module.Dual K V := ψ.comp W.mkQ
    refine ⟨ω, ?_, ?_⟩
    · intro h0
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W q
      have h1 : ω v = 0 := by rw [h0]; rfl
      change ψ (Submodule.Quotient.mk v) = 0 at h1
      rw [hv] at h1
      exact hi h1
    · intro w hw
      change ψ (Submodule.Quotient.mk w) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
