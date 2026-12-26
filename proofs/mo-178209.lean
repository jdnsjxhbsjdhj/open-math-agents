import OMAStatements.S_mo_178209

open OMA.S_mo_178209

theorem OMA.solution : type_of% @OMA.S_mo_178209.main := by
  intro E _ σ a b hσ ha hsa hb hsb
  have preserves (c : E) (hc : c ≠ 0) (u : E) :
      (∀ x y : E, c * (u * x) * σ (u * y) = c * x * σ y) ↔
        u * σ u = 1 := by
    constructor
    · intro h
      apply mul_left_cancel₀ hc
      simpa [mul_assoc] using h 1 1
    · intro h x y
      rw [map_mul]
      calc
        c * (u * x) * (σ u * σ y) = (u * σ u) * (c * x * σ y) := by ring
        _ = c * x * σ y := by rw [h, one_mul]
  refine ⟨preserves a ha, preserves b hb, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hsa, hsb, mul_neg]
  · simp
  · intro u v hu hv
    constructor
    · rw [map_mul]
      calc
        u * v * (σ u * σ v) = (u * σ u) * (v * σ v) := by ring
        _ = 1 := by rw [hu, hv, mul_one]
    · rw [map_inv₀, ← mul_inv, hu, inv_one]
  · intro t ht
    have hst : σ t ≠ 0 := by
      intro h
      apply ht
      calc
        t = σ (σ t) := (hσ t).symm
        _ = 0 := by rw [h, map_zero]
    rw [map_mul, map_inv₀, hσ]
    calc
      t * (σ t)⁻¹ * (σ t * t⁻¹) = (t * t⁻¹) * (σ t * (σ t)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ht, mul_inv_cancel₀ hst, mul_one]
