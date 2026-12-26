import OMAStatements.S_mo_515498

-- Square the five tangency distances (simp with EuclideanSpace.dist_sq_eq), write a, b, c as squares,
-- solve x, w, h from three tangencies, then eliminate beta with explicit linear_combinations.
theorem OMA.solution : type_of% @OMA.S_mo_515498.main := by
  intro w h a b c x ha hb hc hah hch hx1 hx2 h1 h2 h3 h4 h5
  have e1 := congrArg (·^2) h1
  have e2 := congrArg (·^2) h2
  have e3 := congrArg (·^2) h3
  have e4 := congrArg (·^2) h4
  have e5 := congrArg (·^2) h5
  rw [← sq_eq_sq₀ dist_nonneg (by linarith)]
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, EuclideanSpace.real_norm_sq_eq] at e1 e2 e3 e4 e5 ⊢
  have sq : ∀ t : ℝ, 0 < t → ∃ u, 0 < u ∧ t = u ^ 2 := fun t ht => ⟨√t, by positivity, (Real.sq_sqrt ht.le).symm⟩
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 2 = v ^ 2 → u = v := fun u v hu hv => (pow_left_inj₀ hu hv two_ne_zero).mp
  obtain ⟨α, hα, rfl⟩ := sq a ha
  obtain ⟨β, hβ, rfl⟩ := sq b hb
  obtain ⟨γ, hγ, rfl⟩ := sq c hc
  obtain rfl : x = 2 * α * β - w + α ^ 2 := by linarith [key (x + w - α ^ 2) (2 * α * β) (by linarith) (by positivity) (by linear_combination e1)]
  obtain rfl : w = (2 * α * β + 2 * β * γ + α ^ 2 + γ ^ 2) / 2 := by linarith [key (w - γ ^ 2 - (2 * α * β - w + α ^ 2)) (2 * β * γ) (by linarith) (by positivity) (by linear_combination e2)]
  obtain rfl : h = (α + γ) ^ 2 / 2 := by linarith [key (2 * h - α ^ 2 - γ ^ 2) (2 * α * γ) (by linarith) (by positivity) (by linear_combination e4)]
  have S4 : (γ - α) * ((α + γ) + 2 * β) * (α + γ) ^ 2 = β ^ 2 * (4 * α ^ 2 - 2 * (α + γ) ^ 2) := by
    linear_combination e3 - 2 * e5
  have S5 : 2 * β * (4 * α * γ) = (α + γ) * (2 * α ^ 2 + 2 * γ ^ 2) :=
    mul_left_cancel₀ (by positivity : 2 * β + α + γ ≠ 0) (by linear_combination (-4) * e5)
  have S6 : 2 * (γ - α) * (α + γ) ^ 3 * (4 * α * γ) =
      ((α + γ) ^ 2 + (γ - α) ^ 2) ^ 2 * (4 * α ^ 2 - 2 * (α + γ) ^ 2) / 4 := by
    apply mul_left_cancel₀ (by positivity : (α + γ) ^ 2 ≠ 0)
    linear_combination (4 * α * γ) ^ 2 * S4 -
      ((γ - α) * (α + γ) ^ 2 * (4 * α * γ) - ((α + γ) * (2 * α ^ 2 + 2 * γ ^ 2) +
        2 * β * (4 * α * γ)) * (4 * α ^ 2 - 2 * (α + γ) ^ 2) / 4) * S5
  apply mul_left_cancel₀ (by positivity : (4 * α * γ) ^ 2 ≠ 0)
  linear_combination (2 * (4 * α * γ) ^ 2) * e3 - (4 * (4 * α * γ) ^ 2) * e5 - (2 * α) ^ 2 * S6 +
    (1 / 2) * (2 * α) ^ 2 * (2 * β * (4 * α * γ) + (α + γ) * (2 * α ^ 2 + 2 * γ ^ 2)) * S5
