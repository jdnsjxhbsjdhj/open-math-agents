import OMAStatements.S_mo_357684

open OMA.S_mo_357684 Filter Topology Complex

lemma mp_lim (x : ℂ) (hx : x ≠ 0) :
    Tendsto (modeProduct x) atTop (𝓝 (Complex.sinh (x / 2) / (x / 2))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z : ℂ := x / (2 * Real.pi * I) with hz
  have h := Complex.tendsto_euler_sin_prod z
  have hpz : (Real.pi : ℂ) * z = -(x / 2) * I := by
    rw [hz]; field_simp; rw [I_sq]; ring
  have hpz0 : (Real.pi : ℂ) * z ≠ 0 := by
    rw [hpz]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hx two_ne_zero)) I_ne_zero
  have h2 := h.div_const ((Real.pi : ℂ) * z)
  have hlim : Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z)
      = Complex.sinh (x / 2) / (x / 2) := by
    rw [hpz, sin_mul_I, sinh_neg]
    field_simp
  rw [hlim] at h2
  refine h2.congr (fun N => ?_)
  rw [mul_div_cancel_left₀ _ hpz0]
  unfold modeProduct
  refine Finset.prod_congr rfl (fun n _ => ?_)
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hz]
  field_simp
  ring

lemma aHat_todd (x : ℂ) (hs : Complex.sinh (x / 2) ≠ 0) :
    aHat x * Complex.exp (x / 2) = todd x := by
  unfold aHat todd
  have h1 : Complex.sinh (x / 2) = Complex.exp (x / 2) * (1 - Complex.exp (-x)) / 2 := by
    rw [Complex.sinh, mul_sub, mul_one, ← Complex.exp_add]
    congr 3
    ring
  have h2 : 1 - Complex.exp (-x) ≠ 0 := by
    intro h; apply hs; rw [h1, h]; simp
  have h3 := Complex.exp_ne_zero (x / 2)
  rw [h1]
  field_simp

lemma inv_lim (x : ℂ) (hx : x ≠ 0) (hs : Complex.sinh (x / 2) ≠ 0) :
    Tendsto (fun N => (modeProduct x N)⁻¹) atTop (𝓝 (aHat x)) := by
  have h := (mp_lim x hx).inv₀ (div_ne_zero hs (div_ne_zero hx two_ne_zero))
  rw [inv_div] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_357684.main := by
  refine ⟨mp_lim, fun x hx hs => ⟨inv_lim x hx hs, aHat_todd x hs⟩, ?_⟩
  intro d x hx hs
  refine ⟨tendsto_finset_prod _ (fun i _ => inv_lim _ (hx i) (hs i)), ?_⟩
  rw [Finset.sum_div, Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (aHat_todd _ (hs i)).symm)
