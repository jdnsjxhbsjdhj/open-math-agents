import OMAStatements.S_mo_56355

/- Affine Cartier intersection. For a regular equation f and ideal J, multiplication by f identifies the kernel of f on R/J with (f) ∩ J modulo fJ. This computes the degree-one term of the tensor resolution on representatives, without global derived categories. -/
open OMA.S_mo_56355

theorem OMA.solution : type_of% @OMA.S_mo_56355.main := by
  intro R _ f J inj
  constructor
  · intro z
    change (z ∈ Ideal.span {f} ∧ z ∈ J) ↔ _
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨r,rfl⟩,h⟩
      exact ⟨r,h,rfl⟩
    · rintro ⟨r,h,rfl⟩
      exact ⟨dvd_mul_right _ _,h⟩
  · intro r s
    rw [← mul_sub, Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨t,ht,eq⟩
      have e : t = r - s := inj eq
      exact e ▸ ht
    · exact fun h => ⟨_,h,rfl⟩
