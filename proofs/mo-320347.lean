import OMAStatements.S_mo_320347

open OMA.S_mo_320347

private theorem secondLog (a z : ℝ) (hp : 0 < z ^ 2 + a) :
    deriv (fun u => deriv (fun t : ℝ => Real.log (t ^ 2 + a)) u) z =
      (2 * (z ^ 2 + a) - (2 * z) * (2 * z)) / (z ^ 2 + a) ^ 2 := by
  have hpder (u : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + a) (2 * u) u := by
    convert ((hasDerivAt_id u).pow 2).add_const a using 1 <;> first | rfl | simp [pow_one]
  have hn : ∀ᶠ u in nhds z, 0 < u ^ 2 + a :=
    (isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)).mem_nhds hp
  have he : (fun u => deriv (fun t : ℝ => Real.log (t ^ 2 + a)) u)
      =ᶠ[nhds z] (fun u => (2 * u) / (u ^ 2 + a)) := by
    filter_upwards [hn] with u hu
    simpa [div_eq_mul_inv, mul_comm] using ((hpder u).log (ne_of_gt hu)).deriv
  have hl : HasDerivAt (fun u : ℝ => 2 * u) 2 z := by
    simpa using (hasDerivAt_id z).const_mul 2
  rw [Filter.EventuallyEq.deriv_eq he]
  exact (hl.div (hpder z) (ne_of_gt hp)).deriv

private theorem laplaceLog (x y e : ℝ) (hp : 0 < x ^ 2 + y ^ 2 + e ^ 2) :
    deriv (fun u => deriv (fun t : ℝ => Real.log (t ^ 2 + y ^ 2 + e ^ 2)) u) x +
      deriv (fun v => deriv (fun t : ℝ => Real.log (x ^ 2 + t ^ 2 + e ^ 2)) v) y =
      4 * e ^ 2 / (x ^ 2 + y ^ 2 + e ^ 2) ^ 2 := by
  rw [show (fun t : ℝ => Real.log (t ^ 2 + y ^ 2 + e ^ 2)) =
      (fun t => Real.log (t ^ 2 + (y ^ 2 + e ^ 2))) by
        funext t
        rw [add_assoc],
      show (fun t : ℝ => Real.log (x ^ 2 + t ^ 2 + e ^ 2)) =
      (fun t => Real.log (t ^ 2 + (x ^ 2 + e ^ 2))) by
        funext t
        congr 1
        ring]
  rw [secondLog (y ^ 2 + e ^ 2) x (by linarith),
    secondLog (x ^ 2 + e ^ 2) y (by linarith)]
  rw [← add_assoc, ← add_assoc, add_comm (y ^ 2) (x ^ 2)]
  rw [← add_div]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_320347.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h ψ hh
    have normalize (a : ℝ) (ha : 0 < a) : Real.exp (-Real.log a) * a = 1 := by
      rw [Real.exp_neg, Real.exp_log ha, inv_mul_cancel₀ (ne_of_gt ha)]
    refine ⟨normalize h hh, normalize _ (mul_pos (Real.exp_pos ψ) hh), ?_⟩
    intro φ
    rw [← Real.exp_add]
    congr 1
    ring
  · exact laplaceLog
  · intro x y h
    have hp : 0 < x ^ 2 + y ^ 2 := by
      by_contra! hn
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact h (by simp [hx, hy])
    simpa using laplaceLog x y 0 (by simpa using hp)
  · intro V W _ _ _ _ cup w c v₁ v₂
    dsimp only
    refine ⟨by simp, by simp [norm_mul], ?_, ?_⟩
    · simpa only [map_add, LinearMap.add_apply] using norm_add_le (cup v₁ w) (cup v₂ w)
    · simp [norm_mul, mul_pow]
