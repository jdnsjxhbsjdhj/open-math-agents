import OMAStatements.S_mo_135849

def OMA_mo135849_T (n : ℤ) : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = a + n * b * Real.goldenRatio}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    use a * c + n * n * b * d, a * d + b * c + n * b * d
    simp
    linear_combination n * n * b * d * Real.goldenRatio_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    use a + c, b + d
    simp
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    use -a, -b
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_135849.main := by
  intro φ R S
  have q : φ ∈ R := Subring.subset_closure rfl
  refine ⟨Subring.closure_le.2 (by simp; convert add_mem q q using 1; ring),
    AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.2 ⟨φ, q, fun h ↦ ?_, fun x h ↦ ?_⟩⟩
  · obtain ⟨a, b, e⟩ :=
      (Subring.closure_le.2 (by simp; use 0, 1; ring) : S ≤ OMA_mo135849_T 2) h
    exact (Real.goldenRatio_irrational.intCast_mul (by omega : 1 - 2 * b ≠ 0)).ne_int a
      (by simp at e ⊢; linarith)
  · obtain ⟨a, b, rfl⟩ :=
      (Subring.closure_le.2 (by simp; use 0, 1; ring) : R ≤ OMA_mo135849_T 1) h
    have H : ∀ (k : ℤ) y, y = a + k * (1 + √5) → y ∈ S := fun k _ h ↦
      h ▸ add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ k) (Subring.subset_closure rfl))
    obtain ⟨k, rfl | rfl⟩ := b.even_or_odd'
    exacts [.inr (H k _ (by simp; ring)), .inl (H (k + 1) _ (by simp; ring))]
