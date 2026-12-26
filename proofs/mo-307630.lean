import OMAStatements.S_mo_307630

open OMA.S_mo_307630

theorem OMA.solution : type_of% @OMA.S_mo_307630.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R V V₀ _ _ _ _ _ I I₀ p E symm orth exc pull D m
    have reverseOrth : I E (p D) = 0 := (symm E (p D)).trans (orth D)
    have selfInter (a : R) : I (p D - a • E) (p D - a • E) = I₀ D D - a ^ 2 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, orth, reverseOrth, exc, pull]
      ring
    refine ⟨selfInter m, ?_, ?_⟩
    · simp [orth, exc]
    · simpa using selfInter (1 : R)
  · intro R V _ _ _ I K E hK hE
    rw [map_add, LinearMap.add_apply, hK, hE]
    ring
  · intro R _ s c e d h
    constructor <;> rw [h] <;> ring
