import OMAStatements.S_mo_356522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356522.main := by
  constructor
  · intro WF _ WK C _ _ hle
    let f₁ : ↥WK →* (WF ⧸ C) := (QuotientGroup.mk' C).comp WK.subtype
    have hker1 : C.subgroupOf WK ≤ f₁.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr hx
    let i : (↥WK ⧸ C.subgroupOf WK) →* (WF ⧸ C) := QuotientGroup.lift _ f₁ hker1
    let p : (WF ⧸ C) →* (WF ⧸ WK) :=
      QuotientGroup.lift C (QuotientGroup.mk' WK) fun x hx ↦
        (QuotientGroup.eq_one_iff _).mpr (hle hx)
    refine ⟨i, p, ?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hxC : (x : WF) ∈ C := (QuotientGroup.eq_one_iff _).mp hq
      exact (QuotientGroup.eq_one_iff _).mpr hxC
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk g, rfl⟩
    · ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q'
        rw [MonoidHom.mem_ker]
        have hx : p (i (QuotientGroup.mk x)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr x.2
        rwa [← hq']
      · intro hg
        have hgW : g ∈ WK := (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hg)
        exact ⟨QuotientGroup.mk ⟨g, hgW⟩, rfl⟩
  · intro G A _ _ φ
    refine ⟨{ toFun := fun g ↦ (φ g)⁻¹
              map_one' := by simp
              map_mul' := fun g₁ g₂ ↦ by rw [map_mul, mul_inv_rev, mul_comm] }, fun _ ↦ rfl⟩
