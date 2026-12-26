import OMAStatements.S_mo_22171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_22171.main := by
  refine ⟨?_, ?_⟩
  · intro O C _ _ _ hinj α hα
    have hα' : algebraMap O C α ≠ 0 := fun h => hα (hinj (by rw [h, map_zero]))
    let p := LinearMap.range (Algebra.linearMap O C)
    let f₀ : O →ₗ[O] (C ⧸ p) :=
      p.mkQ ∘ₗ LinearMap.toSpanSingleton O C (algebraMap O C α)⁻¹
    have hf₀ : ∀ r : O, f₀ r = p.mkQ (algebraMap O C r * (algebraMap O C α)⁻¹) := by
      intro r
      simp [f₀, Algebra.smul_def]
    have hmem : ∀ r : O, f₀ r ∈ Submodule.torsionBy O (C ⧸ p) α := by
      intro r
      rw [Submodule.mem_torsionBy_iff, hf₀, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨r, ?_⟩
      rw [Algebra.linearMap_apply, Algebra.smul_def]
      field_simp
    let f := LinearMap.codRestrict (Submodule.torsionBy O (C ⧸ p) α) f₀ hmem
    have hker : LinearMap.ker f = Ideal.span {α} := by
      ext r
      rw [LinearMap.ker_codRestrict, LinearMap.mem_ker, hf₀, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨s, hs⟩
        rw [Algebra.linearMap_apply] at hs
        refine ⟨s, hinj ?_⟩
        rw [map_mul, hs]
        field_simp
      · rintro ⟨s, rfl⟩
        refine ⟨s, ?_⟩
        rw [Algebra.linearMap_apply, map_mul]
        field_simp
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := p.mkQ_surjective x
      rw [Submodule.mem_torsionBy_iff, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨r, hr⟩ := hx
      rw [Algebra.linearMap_apply, Algebra.smul_def] at hr
      refine ⟨r, Subtype.ext ?_⟩
      change f₀ r = p.mkQ z
      rw [hf₀, hr]
      congr 1
      field_simp
    exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (f.quotKerEquivOfSurjective hsurj)).symm⟩
  · intro O G A _ _ _ _ _ _ α
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      refine ⟨fun g => ?_, fun g h => ?_⟩
      · rw [smul_sub, ← smul_comm g α b, hb, ha, sub_self]
      · simp only [mul_smul, smul_sub]
        abel
    · intro a b b' hb hb'
      refine ⟨b' - b, by rw [smul_sub, hb, hb', sub_self], fun g => ?_⟩
      rw [smul_sub]
      abel
    · intro r b b' g
      rw [smul_add, smul_comm g r b, smul_sub]
      abel
    · intro a b ha hb
      constructor
      · rintro ⟨c, hc, h⟩
        refine ⟨b - c, fun g => ?_, by rw [smul_sub, hb, hc, sub_zero]⟩
        rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
        exact h g
      · rintro ⟨d, hd, h⟩
        refine ⟨b - d, by rw [smul_sub, hb, h, sub_self], fun g => ?_⟩
        rw [smul_sub, hd]
        abel
    · intro f hf
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨α • b, b, fun g => ?_, rfl, hb⟩
        have h := hf g
        rw [hb, smul_sub, sub_eq_zero] at h
        rw [smul_comm g α b, h]
      · rintro ⟨a, b, _, _, h⟩
        exact ⟨b, h⟩
    · intro hs φ hφ he
      obtain ⟨e, he⟩ := he
      obtain ⟨c, rfl⟩ := hs e
      refine ⟨fun g => φ g - (g • c - c), c, fun g h => ?_, fun g => ?_, fun g => ?_⟩
      · simp only [hφ g h, mul_smul, smul_sub]
        abel
      · simp only [smul_sub, he, smul_comm g α c, sub_self]
      · simp only [sub_add_cancel]
