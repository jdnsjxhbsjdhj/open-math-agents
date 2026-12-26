import OMAStatements.S_mo_483046

open OMA.S_mo_483046 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_483046.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨⟨x,y,z⟩,h⟩
    change x*y = 1 + t*z at h
    change y ≠ 0 ∨ x ≠ 0 ∨ -t ≠ 0
    by_cases ht : t = 0
    · left
      intro hy
      simp [ht,hy] at h
    · exact Or.inr (Or.inr (neg_ne_zero.mpr ht))
  · intro t ht
    constructor
    · rintro ⟨⟨x,y,z⟩,h⟩ ⟨⟨a,b,c⟩,g⟩ e
      change (x,y) = (a,b) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      change x*y = 1 + t*z at h
      change x*y = 1 + t*c at g
      have ez := mul_left_cancel₀ ht (add_left_cancel (h.symm.trans g))
      subst c
      rfl
    · rintro ⟨x,y⟩
      refine ⟨⟨(x,y,(x*y-1)/t), ?_⟩,rfl⟩
      change x*y = 1 + t*((x*y-1)/t)
      field_simp
      <;> ring
  · have nz (p : Fiber K 0) : p.val.1 ≠ 0 := by
      intro h
      have e := p.property
      simp [h] at e
    refine ⟨{ toFun := fun p => (⟨p.val.1,nz p⟩, p.val.2.2)
              invFun := fun q => ⟨(q.1.val,q.1.val⁻¹,q.2), by simp [q.1.property]⟩
              left_inv := ?_
              right_inv := fun _ => rfl }⟩
    rintro ⟨⟨x,y,z⟩,h⟩
    have e : x*y = 1 := by simpa using h
    have ey : y = x⁻¹ := eq_inv_of_mul_eq_one_right e
    subst y
    rfl
