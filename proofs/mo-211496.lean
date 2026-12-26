import OMAStatements.S_mo_211496

open OMA.S_mo_211496

theorem OMA.solution : type_of% @OMA.S_mo_211496.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n t hn ht
    have hp : ‖t ^ (n - 1)‖ < 1 := by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_lt_one₀ (abs_nonneg t) ht (by omega)
    simp only [mul_comm _ (n - 1), pow_mul]
    refine ⟨hasSum_geometric_of_norm_lt_one hp, ?_⟩
    intro N
    have h := geom_sum_mul (t ^ (n - 1)) (N + 1)
    linear_combination -h
  · intro n d _
    simp only [dvd_def]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, Nat.mul_comm _ _⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, Nat.mul_comm _ _⟩
  · intro n X _ x₀ f hf
    let g : C(unitInterval × (Fin n → ℝ), Fin n → ℝ) :=
      ⟨fun p => (p.1 : ℝ) • p.2,
        (continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
    refine ⟨f.comp g, ?_, ?_⟩
    · intro x
      change f ((0 : ℝ) • x) = x₀
      simpa using hf
    · intro x
      change f ((1 : ℝ) • x) = f x
      simp
  · intro X _ x₀ γ₁ γ₂ γ₃
    exact ⟨⟨Path.Homotopy.reflTrans γ₁⟩, ⟨Path.Homotopy.transRefl γ₁⟩,
      ⟨Path.Homotopy.transAssoc γ₁ γ₂ γ₃⟩, ⟨(Path.Homotopy.reflTransSymm γ₁).symm⟩⟩
  · intro n
    omega
