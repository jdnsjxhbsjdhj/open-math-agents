import OMAStatements.S_mo_364706

open OMA.S_mo_364706

theorem OMA.solution : type_of% @OMA.S_mo_364706.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    ring
  · dsimp
    have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro K V _ _ _ s c h
    have hs (v : V) : s (s v) = c • v := LinearMap.congr_fun h v
    constructor
    · intro hc
      constructor <;> ext v <;>
        simp [hs, smul_smul, hc]
    · intro lam hlam
      ext v
      change s (s v + lam • v) - lam • (s v + lam • v) = 0
      simp only [map_add, map_smul, smul_add, hs, smul_smul, ← pow_two, hlam]
      abel
  · intro K V _ _ _ s lam htwo hlam h v
    have hs (w : V) : s (s w) = lam ^ 2 • w := LinearMap.congr_fun h w
    have hk : (2 * lam) ≠ 0 := mul_ne_zero htwo hlam
    let P : V →ₗ[K] V := (2 * lam)⁻¹ • (s + lam • LinearMap.id)
    have hP (w : V) : P w = (2 * lam)⁻¹ • (s w + lam • w) := rfl
    have pos (w : V) : s (P w) = lam • P w := by
      simp only [hP, map_smul, map_add, hs, smul_add, smul_smul]
      rw [add_comm (((2 * lam)⁻¹ * lam ^ 2) • w)]
      apply congrArg₂ (· + ·)
      · exact congrArg (fun a : K => a • s w) (by ring)
      · exact congrArg (fun a : K => a • w) (by ring)
    have neg (w : V) : s (w - P w) = (-lam) • (w - P w) := by
      have hscale : (lam + lam) * (2 * lam)⁻¹ = 1 := by
        rw [← two_mul, mul_inv_cancel₀ hk]
      have hsum : (lam + lam) • P w = s w + lam • w := by
        rw [hP, smul_smul, hscale, one_smul]
      rw [map_sub, pos, smul_sub, neg_smul, neg_smul]
      rw [add_smul] at hsum
      have hw : s w = (lam • P w + lam • P w) - lam • w :=
        eq_sub_of_add_eq hsum.symm
      rw [hw]
      abel
    refine ⟨(P v, v - P v), ⟨by simp, pos v, neg v⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩
    change v = x + y at hxy
    change s x = lam • x at hx
    change s y = (-lam) • y at hy
    have hPx : P x = x := by
      rw [hP, hx, ← add_smul, ← two_mul, smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hPy : P y = 0 := by
      rw [hP, hy, ← add_smul, neg_add_cancel, zero_smul, smul_zero]
    have hv : P v = x := by rw [hxy, map_add, hPx, hPy, add_zero]
    exact Prod.ext hv.symm (by rw [hv, hxy, add_sub_cancel_left])
