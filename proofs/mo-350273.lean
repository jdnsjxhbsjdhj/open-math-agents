import OMAStatements.S_mo_350273

theorem OMA.solution : type_of% @OMA.S_mo_350273.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ φ p
    refine ⟨map_one φ, ?_, ?_⟩
    · intro a b ha hb
      simp only [map_add, map_neg, map_mul, ha, hb, and_self]
    · intro j k b c hb hc
      rw [map_mul, hb, hc, pow_add]
      ac_rfl
  · intro ι _ d hsum hnonneg x
    have hle : d x ≤ ∑ y : ι, d y :=
      Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)
    rw [hsum] at hle
    exact le_antisymm hle (hnonneg x)
  · intro K A _ _ _ _ f hf
    letI := hf.finite
    exact not_finite ℕ
