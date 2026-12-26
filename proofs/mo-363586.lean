import OMAStatements.S_mo_363586

open OMA.S_mo_363586

theorem OMA.solution : type_of% @OMA.S_mo_363586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b m φ hab ha hb hd hc
    have hφ : ContinuousOn φ (Set.uIcc a b) :=
      fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
    have hφ' : ContinuousOn (deriv φ) (Set.uIcc a b) :=
      fun x hx => (hd x hx).2.continuousAt.continuousWithinAt
    let f : ℝ → ℝ := fun x => deriv φ x ^ 2 + m ^ 2 * φ x ^ 2
    let g : ℝ → ℝ := fun x => φ x * (-deriv (deriv φ) x + m ^ 2 * φ x)
    have hf : ContinuousOn f (Set.uIcc a b) :=
      (hφ'.pow 2).add (continuousOn_const.mul (hφ.pow 2))
    have hg : ContinuousOn g (Set.uIcc a b) :=
      hφ.mul (hc.neg.add (continuousOn_const.mul hφ))
    have hf' : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => φ t * deriv φ t) (f x - g x) x := by
      intro x hx
      have he : f x - g x = deriv φ x * deriv φ x + φ x * deriv (deriv φ) x := by
        dsimp [f, g]
        ring
      rw [he]
      exact (hd x hx).1.hasDerivAt.fun_mul (hd x hx).2.hasDerivAt
    have he : (∫ x in a..b, f x - g x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf'
        ((hf.sub hg).intervalIntegrable), ha, hb]
      ring
    rw [intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable] at he
    exact sub_eq_zero.mp he
  · intro p φ m lam hl
    dsimp
    have hp := sq_nonneg p
    have hm := mul_nonneg (sq_nonneg m) (sq_nonneg φ)
    have ht := mul_nonneg hl.le (pow_nonneg (abs_nonneg φ) 4)
    rw [show |φ| ^ 4 = φ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at ht
    have hbound : lam * φ ^ 4 ≤ 1 / 2 * p ^ 2 + 1 / 2 * m ^ 2 * φ ^ 2 + lam * φ ^ 4 := by
      linarith only [hp, hm]
    refine ⟨hbound, ht.trans hbound, ?_, Real.exp_pos _, Real.exp_le_exp.mpr (neg_le_neg hbound), ?_⟩
    · constructor
      · intro h
        have h1 : p ^ 2 = 0 := by linarith only [h, hp, hm, ht]
        have h2 : lam * φ ^ 4 = 0 := by linarith only [h, hp, hm, ht]
        exact ⟨by_contra fun hn => (pow_ne_zero 2 hn) h1, by_contra fun hn => (pow_ne_zero 4 hn) ((mul_eq_zero.mp h2).resolve_left hl.ne')⟩
      · rintro ⟨rfl, rfl⟩
        ring
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  · intro m lam hm hl
    dsimp
    let V : ℝ → ℝ := fun x => 1 / 2 * m ^ 2 * x ^ 2 + lam * x ^ 4
    have hV (x : ℝ) : HasDerivAt V (m ^ 2 * x + 4 * lam * x ^ 3) x := by
      have he : m ^ 2 * x + 4 * lam * x ^ 3 =
          (1 / 2 * m ^ 2) * (2 * x ^ (2 - 1) * 1) + lam * (4 * x ^ (4 - 1) * 1) := by
        norm_num
        ring
      rw [he]
      exact (((hasDerivAt_id' x).fun_pow 2).const_mul (1 / 2 * m ^ 2)).fun_add
        (((hasDerivAt_id' x).fun_pow 4).const_mul lam)
    have hd : deriv V = fun x => m ^ 2 * x + 4 * lam * x ^ 3 :=
      funext fun x => (hV x).deriv
    have hD (x : ℝ) : HasDerivAt (deriv V) (m ^ 2 + 12 * lam * x ^ 2) x := by
      rw [hd]
      have he : m ^ 2 + 12 * lam * x ^ 2 =
          m ^ 2 * 1 + (4 * lam) * (3 * x ^ (3 - 1) * 1) := by
        norm_num
        ring
      rw [he]
      exact ((hasDerivAt_id' x).const_mul (m ^ 2)).fun_add
        (((hasDerivAt_id' x).fun_pow 3).const_mul (4 * lam))
    have hdd (x : ℝ) : deriv (deriv V) x = m ^ 2 + 12 * lam * x ^ 2 := (hD x).deriv
    refine ⟨fun x => by ring, hdd, ?_, ?_⟩
    · change ConvexOn ℝ Set.univ V
      apply convexOn_of_deriv2_nonneg (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      · exact fun x _ => (hV x).continuousAt.continuousWithinAt
      · exact fun x _ => (hV x).differentiableAt.differentiableWithinAt
      · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
      · intro x hx
        change 0 ≤ deriv (deriv V) x
        rw [hdd]
        positivity
    · intro x
      have hz : V 0 = 0 := by simp [V]
      have h2 : 0 ≤ 1 / 2 * m ^ 2 * x ^ 2 := by positivity
      have h4 : 0 ≤ lam * x ^ 4 := by positivity
      change V 0 ≤ V x ∧ (V x = V 0 ↔ x = 0)
      rw [hz]
      refine ⟨add_nonneg h2 h4, ?_⟩
      constructor
      · intro hx
        change 1 / 2 * m ^ 2 * x ^ 2 + lam * x ^ 4 = 0 at hx
        have ht : lam * x ^ 4 = 0 := by linarith only [hx, h2, h4]
        exact by_contra fun hn => (pow_ne_zero 4 hn) ((mul_eq_zero.mp ht).resolve_left hl.ne')
      · rintro rfl
        exact hz
  · intro Ω _ _ S O hS hO
    let Z : ℝ := ∑ ω : Ω, Real.exp (-S ω)
    have hz : 0 < Z := by
      exact Finset.sum_pos (fun ω _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    let f : Ω → ℝ := fun ω => Real.exp (-S ω) * O ω
    have hf (ω : Ω) : f (-ω) = -f ω := by simp [f, hS, hO]
    have hs : (∑ ω : Ω, f ω) = 0 := by
      have he := Equiv.sum_comp (Equiv.neg Ω) f
      change (∑ ω : Ω, f (-ω)) = ∑ ω : Ω, f ω at he
      simp only [hf, Finset.sum_neg_distrib] at he
      linarith
    change (Nonempty Ω → 0 < Z) ∧
      (Nonempty Ω → Z⁻¹ * (∑ ω : Ω, Real.exp (-S ω) * 1) = 1) ∧
      0 ≤ Z⁻¹ * (∑ ω : Ω, Real.exp (-S ω) * (O ω) ^ 2) ∧
      Z⁻¹ * (∑ ω : Ω, f ω) = 0
    refine ⟨fun _ => hz, ?_, ?_, by rw [hs, mul_zero]⟩
    · intro _
      simp only [mul_one]
      exact inv_mul_cancel₀ hz.ne'
    · exact mul_nonneg (inv_nonneg.mpr hz.le) (Finset.sum_nonneg fun ω _ => by positivity)
