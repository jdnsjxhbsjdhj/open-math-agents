import OMAStatements.S_mo_485601

open InnerProductSpace

lemma OMA.mo485601_ker {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (d : V →ₗ[ℝ] V) (h : V)
    (hL : (d.comp d.adjoint + d.adjoint.comp d) h = 0) :
    d h = 0 ∧ d.adjoint h = 0 := by
  have h1 : inner ℝ ((d.comp d.adjoint + d.adjoint.comp d) h) h
      = inner ℝ (d.adjoint h) (d.adjoint h) + inner ℝ (d h) (d h) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  rw [hL, inner_zero_left] at h1
  have a := real_inner_self_nonneg (x := d.adjoint h)
  have b := real_inner_self_nonneg (x := d h)
  have e1 : inner ℝ (d h) (d h) = (0:ℝ) := by linarith
  have e2 : inner ℝ (d.adjoint h) (d.adjoint h) = (0:ℝ) := by linarith
  exact ⟨inner_self_eq_zero.mp e1, inner_self_eq_zero.mp e2⟩

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hd
  have hdd : ∀ x, d (d x) = 0 := fun x => by
    simpa using LinearMap.congr_fun hd x
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [hdd]
  · intro z hz
    simp [hz]
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      (LinearMap.range d).exists_add_mem_mem_orthogonal z
    obtain ⟨y, rfl⟩ := ha
    have hdb : d b = 0 := by simpa [hdd] using hz
    have hδb : d.adjoint b = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [LinearMap.adjoint_inner_right]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hb _ ⟨_, rfl⟩
    refine ⟨b, ⟨by simp [hdb, hδb], y, add_comm _ _⟩, ?_⟩
    rintro h ⟨hL, w, hw⟩
    obtain ⟨-, hδh⟩ := OMA.mo485601_ker d h hL
    have hdiff : h - b = d (y - w) := by
      rw [map_sub]; linear_combination (norm := module) -hw
    have : inner ℝ (h - b) (d (y - w)) = (0:ℝ) := by
      rw [← LinearMap.adjoint_inner_left, map_sub, hδh, hδb, sub_zero, inner_zero_left]
    rw [← hdiff] at this
    exact sub_eq_zero.mp (inner_self_eq_zero.mp this)
