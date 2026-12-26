import OMAStatements.S_mo_256521

open OMA.S_mo_256521

theorem OMA.solution : type_of% @OMA.S_mo_256521.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    ring
  · intro h k
    push_cast
    ring
  · intro M _ S1 S2 f g1 g2 hg1 hg2 stab
    have stab_mem (x y : M) : y ∈ stab x ↔ y ∈ S1 ∧ x * y * x⁻¹ ∈ S2 := by
      change (y ∈ S1 ∧ y ∈ S2.map (MulAut.conj x⁻¹).toMonoidHom) ↔ _
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨hy, z, hz, he⟩
        change x⁻¹ * z * (x⁻¹)⁻¹ = y at he
        refine ⟨hy, ?_⟩
        convert hz using 1
        rw [← he]
        group
      · rintro ⟨hy, hz⟩
        refine ⟨hy, x * y * x⁻¹, hz, ?_⟩
        change x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ = y
        group
    have conj_mem (S : Subgroup M) (x y : M) (hx : x ∈ S) :
        x * y * x⁻¹ ∈ S ↔ y ∈ S := by
      constructor
      · intro h
        have h' := S.mul_mem (S.mul_mem (S.inv_mem hx) h) hx
        convert h' using 1 <;> group
      · intro h
        exact S.mul_mem (S.mul_mem hx h) (S.inv_mem hx)
    let e : M ≃* M := MulAut.conj g1⁻¹
    have he (y : M) : e y ∈ stab (g2 * f * g1) ↔ y ∈ stab f := by
      rw [stab_mem, stab_mem]
      change (g1⁻¹ * y * (g1⁻¹)⁻¹ ∈ S1 ∧
        (g2 * f * g1) * (g1⁻¹ * y * (g1⁻¹)⁻¹) * (g2 * f * g1)⁻¹ ∈ S2) ↔ _
      have eq : (g2 * f * g1) * (g1⁻¹ * y * (g1⁻¹)⁻¹) *
          (g2 * f * g1)⁻¹ = g2 * (f * y * f⁻¹) * g2⁻¹ := by group
      rw [eq, conj_mem S1 _ _ (S1.inv_mem hg1), conj_mem S2 _ _ hg2]
    refine ⟨{
      toFun := fun y => ⟨e y, (he y).2 y.property⟩
      invFun := fun y => ⟨e.symm y, (he _).1 (by simpa using y.property)⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (e.map_mul x y)
    }⟩
  · intro C _ A B h
    constructor
    · rw [Set.disjoint_left]
      intro x hxA hxB
      have hx := h x hxA x hxB
      rw [dist_self] at hx
      norm_num at hx
    · intro a ha b hb c hc
      have h4 := h a ha b hb
      have ht := dist_triangle a c b
      linarith [hc.1, hc.2]
