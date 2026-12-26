import OMAStatements.S_mo_471827

open OMA.S_mo_471827

-- T is multiplication by -1/b, a unit of valuation 0 (computed on the rational -1/b), so it keeps valuations.
theorem OMA.solution : type_of% @OMA.S_mo_471827.main := fun b h u => by
  let T : K ≃ₜ K := .mulRight₀ (-(b : K)⁻¹) (by simp_all)
  have w := Padic.valuation_ratCast (p := 2) (-b⁻¹)
  have v (x : K) : (T x).valuation = x.valuation := by
    by_cases x = 0 <;> simp_all [T, Padic.valuation_mul, -mul_neg]
  exact ⟨T, fun x => by simp [T]; ring, ⟨by simp [T], v, fun x => by simp [T]; ring, fun x => by
    simp [step, v]; split_ifs <;> simp_all [T]; field_simp; ring⟩, fun x ⟨r, e⟩ => ⟨r * -b⁻¹, by simp [T, e]⟩⟩
