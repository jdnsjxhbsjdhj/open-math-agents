import OMAStatements.S_mo_452586

open OMA.S_mo_452586

-- Same idea: w = s v s* + (1 - s s*) is unitary, conj by w sends s t* to s v t*, and s* (s v t*) t = v.
theorem OMA.solution : type_of% @OMA.S_mo_452586.main := by
  rintro B _ A ⟨s, hsm, t, htm, hs, ht, hst⟩
  have hs' (x : B) : star s * (s * x) = x := by rw [← mul_assoc, hs, one_mul]
  have h0 (x : B) : star t * (s * x) = 0 := by rw [← mul_assoc, ← star_star s, ← star_mul, hst]; simp
  have hm (a : B) (ha : a ∈ A) : a ∈ StarAlgebra.adjoin ℂ (innerOrbit A) :=
    StarAlgebra.subset_adjoin _ _ ⟨1, a, ha, by simp⟩
  refine top_unique (le_trans (fun x _ => ?_) (StarSubalgebra.le_topologicalClosure _))
  obtain ⟨u, c, rfl, _⟩ := CStarAlgebra.exists_sum_four_unitary x
  refine sum_mem fun i _ => StarSubalgebra.smul_mem _ ?_ _
  obtain ⟨v, hv⟩ := u i
  have ⟨h1, h2⟩ := Unitary.mem_iff.1 hv
  have h1' (x : B) : star v * (v * x) = x := by rw [← mul_assoc, h1, one_mul]
  have h2' (x : B) : v * (star v * x) = x := by rw [← mul_assoc, h2, one_mul]
  have := mul_mem (mul_mem (star_mem (hm s hsm)) (StarAlgebra.subset_adjoin ℂ _
    ⟨⟨s * v * star s + (1 - s * star s), Unitary.mem_iff.2 (by
      constructor <;> simp [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hs', h1', h2'])⟩,
      s * star t, mul_mem hsm (star_mem htm), rfl⟩)) (hm t htm)
  simpa [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hs', h0, ht] using this
