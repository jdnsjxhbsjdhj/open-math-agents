import OMAStatements.S_mo_165960

open MvPolynomial OMA.S_mo_165960

theorem OMA.solution : type_of% @OMA.S_mo_165960.main := by
  intro K _
  have hmul_le : ∀ t : K, line K * pt K t ≤ fam K t := by
    intro t
    rw [line, pt, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact Ideal.subset_span (by simp)
    · dsimp only; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) t ≠ 0
  · intro t ht
    have hcop : line K ⊔ pt K t = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h0 : (X 0 : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t :=
        Ideal.mem_sup_left (Ideal.subset_span (by simp))
      have h1 : (X 0 - C t : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t :=
        Ideal.mem_sup_right (Ideal.subset_span (by simp))
      have hCt : C t ∈ line K ⊔ pt K t := by
        simpa using Submodule.sub_mem _ h0 h1
      have := Ideal.mul_mem_left _ (C t⁻¹) hCt
      simpa [← map_mul, inv_mul_cancel₀ ht] using this
    refine ⟨le_antisymm ?_ ?_, hcop⟩
    · refine Ideal.span_le.mpr ?_
      rintro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
      · exact ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),
               Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))⟩
      · exact ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),
               Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))⟩
    · rw [← Ideal.mul_eq_inf_of_coprime hcop]
      exact hmul_le t
  -- (2a) fam K 0 ≤ line K
  · refine Ideal.span_le.mpr ?_
    rintro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  -- (2b) line K = fam K 0 ⊔ span {X 0}
  · refine le_antisymm ?_ ?_
    · refine Ideal.span_le.mpr ?_
      rintro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · refine sup_le ?_ (Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span (by simp)))
      refine Ideal.span_le.mpr ?_
      rintro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  -- (2c) X 0 ∉ fam K 0
  · intro hmem
    let φ : MvPolynomial (Fin 3) K →+* Polynomial K :=
      eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
    have hle : fam K 0 ≤ Ideal.comap φ (Ideal.span {Polynomial.X ^ 2}) := by
      refine Ideal.span_le.mpr ?_
      rintro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · simp [φ]
      · simp [φ, sq]
      · simp [φ]
    have hx : φ (X 0) ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ 2} := hle hmem
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, hq⟩ := hx
    have hc := congrArg (fun p : Polynomial K => p.coeff 1) hq
    simp [φ, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero] at hc
  -- (2d) ∀ f ∈ line, ∀ g ∈ pt 0, f * g ∈ fam 0
  · intro f hf g hg
    exact hmul_le 0 (Ideal.mul_mem_mul hf hg)
