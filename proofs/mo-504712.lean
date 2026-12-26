import OMAStatements.S_mo_504712

open OMA.S_mo_504712

open scoped Topology

theorem pos (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) : 0 < a ^ 2 + b ^ 2 := by
  by_contra hc
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact h (by simp [ha, hb])

theorem dr (y s : ℝ) (h : 0 < s ^ 2 + y ^ 2) :
    HasDerivAt (fun s => Real.sqrt (s ^ 2 + y ^ 2)) (s / Real.sqrt (s ^ 2 + y ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2)
  have h2 := h1.sqrt h.ne'
  convert h2 using 1
  field_simp

theorem ddr (y s : ℝ) (h : 0 < s ^ 2 + y ^ 2) :
    HasDerivAt (fun s => s / Real.sqrt (s ^ 2 + y ^ 2))
      (y ^ 2 / Real.sqrt (s ^ 2 + y ^ 2) ^ 3) s := by
  have hs : Real.sqrt (s ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h2 := (hasDerivAt_id s).div (dr y s h) hs
  refine h2.congr_deriv ?_
  have e := Real.sq_sqrt h.le
  simp only [id]
  field_simp
  rw [e]; ring

theorem hXu (s y : ℝ) (h : 0 < s ^ 2 + y ^ 2) :
    Xu (s, y) = ![s / r (s, y), 1, 0, s / r (s, y)] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact dr y s h
  · exact hasDerivAt_id s
  · exact hasDerivAt_const s y
  · exact dr y s h

theorem hXv (x s : ℝ) (h : 0 < x ^ 2 + s ^ 2) :
    Xv (x, s) = ![s / r (x, s), 0, 1, s / r (x, s)] := by
  have d : HasDerivAt (fun s => r (x, s)) (s / r (x, s)) s := by
    have := dr x s (by linarith)
    simpa only [r, add_comm] using this
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact d
  · exact hasDerivAt_const s x
  · exact hasDerivAt_id s
  · exact d

theorem hXuu (x y : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    Xuu (x, y) = (y ^ 2 / r (x, y) ^ 3) • k := by
  have ev : (fun s => Xu (s, y)) =ᶠ[𝓝 x]
      (fun s => ![s / r (s, y), 1, 0, s / r (s, y)]) := by
    have : ∀ᶠ s in 𝓝 x, 0 < s ^ 2 + y ^ 2 :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ => s ^ 2 + y ^ 2)).mem_nhds h
    filter_upwards [this] with s hs using hXu s y hs
  unfold Xuu
  rw [ev.deriv_eq]
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i <;> simp [k, r]
  · exact ddr y x h
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact ddr y x h

theorem hXvv (x y : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    Xvv (x, y) = (x ^ 2 / r (x, y) ^ 3) • k := by
  have ev : (fun s => Xv (x, s)) =ᶠ[𝓝 y]
      (fun s => ![s / r (x, s), 0, 1, s / r (x, s)]) := by
    have : ∀ᶠ s in 𝓝 y, 0 < x ^ 2 + s ^ 2 :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ => x ^ 2 + s ^ 2)).mem_nhds h
    filter_upwards [this] with s hs using hXv x s hs
  have d : HasDerivAt (fun s => s / r (x, s)) (x ^ 2 / r (x, y) ^ 3) y := by
    have := ddr x y (by linarith)
    simpa only [r, add_comm] using this
  unfold Xvv
  rw [ev.deriv_eq]
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i <;> simp [k]
  · exact d
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact d

theorem hH (x y : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    Xuu (x, y) + Xvv (x, y) = (1 / r (x, y)) • k := by
  rw [hXuu x y h, hXvv x y h, ← add_smul]
  congr 1
  have hr : r (x, y) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have e : r (x, y) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h.le
  field_simp
  rw [e]; ring

theorem OMA.solution : type_of% @OMA.S_mo_504712.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hp
    have h := pos x y hp
    have hr : r (x, y) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have e : r (x, y) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h.le
    rw [hH x y h, hXu x y h, hXv x y h]
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [eta]
    · simp [eta]
    · simp [eta]
    · simp [eta, k]
    · simp [eta, k]
    · simp [eta, k]
    · intro c
      have := congrFun c 0
      simp [k, hr] at this
  · have : Continuous r := by unfold r; fun_prop
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [X] <;> fun_prop
  · intro hd
    have h0 : DifferentiableAt ℝ (fun p => X p 0) 0 := differentiableAt_pi.1 hd 0
    have h1 : DifferentiableAt ℝ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) 0 := by fun_prop
    have h2 : DifferentiableAt ℝ (fun s : ℝ => X (s, 0) 0) 0 :=
      DifferentiableAt.comp (g := fun p => X p 0) (0:ℝ) h0 h1
    have : (fun s : ℝ => X (s, 0) 0) = fun s => |s| := by
      funext s; simp [X, r, Real.sqrt_sq_eq_abs]
    rw [this] at h2
    exact not_differentiableAt_abs_zero h2
  · simp [eta, k]
  · intro c
    have := congrFun c 0
    simp [k] at this
  · intro C δ hδ
    have hC : 0 < |C| + 1 := by positivity
    set t := min (δ / 2) (1 / (|C| + 1)) with ht
    have t0 : 0 < t := lt_min (by linarith) (by positivity)
    refine ⟨(t, 0), ?_, ?_, ?_⟩
    · intro c
      exact t0.ne' (congrArg Prod.fst c)
    · have : ‖((t, 0) : ℝ × ℝ)‖ = t := by
        simp [Prod.norm_def, abs_of_pos t0, t0.le]
      rw [this]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have h : 0 < t ^ 2 + (0:ℝ) ^ 2 := by positivity
      rw [hH t 0 h]
      have hr : r (t, 0) = t := by simp [r, Real.sqrt_sq t0.le]
      have : |C| + 1 ≤ 1 / t := by
        rw [le_one_div hC t0]
        exact min_le_right _ _
      simp [k, hr]
      rw [one_div] at this
      linarith [le_abs_self C]

