import OMAStatements.S_mo_182694

open OMA.S_mo_182694 Filter Topology

private theorem scale (d : ℕ) (b : ℝ) (v : Fin d → ℝ) :
    nsq d (fun i => b * v i) = b ^ 2 * nsq d v := by
  simp only [nsq, mul_pow, Finset.mul_sum]

private theorem energy (k m : ℕ) (a t : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ) :
    morseF k m a (negGradFlow k m t x y).1 (negGradFlow k m t x y).2 =
      -(Real.exp (4 * t) * nsq k x) + Real.exp (-4 * t) * nsq m y + a := by
  simp only [morseF, negGradFlow, scale, pow_two, ← Real.exp_add]
  congr 4 <;> ring

private theorem nsq_nonneg (d : ℕ) (v : Fin d → ℝ) : 0 ≤ nsq d v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem nsq_pos (d : ℕ) (v : Fin d → ℝ) (h : v ≠ 0) : 0 < nsq d v := by
  classical
  have he : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := he
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

private theorem expDeriv (b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
  simpa using ((hasDerivAt_id t).const_mul b).exp

private theorem width (k m : ℕ) (a ε c T : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ)
    (hc : a < c) (hT : 0 < T) (h : salamonNbr k m a ε c T x y) :
    (Real.exp (4 * T) - Real.exp (-4 * T)) * nsq k x ≤ ε + Real.exp (-4 * T) * (c - a) ∧
    nsq k x ≤ (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T)) := by
  obtain ⟨h₁, h₂⟩ := h
  rw [energy] at h₁
  unfold morseF at h₂
  have hs : nsq m y ≤ c - a + nsq k x := by linarith
  have hm := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-4 * T)).le
  have hb : (Real.exp (4 * T) - Real.exp (-4 * T)) * nsq k x ≤
      ε + Real.exp (-4 * T) * (c - a) := by linarith only [h₁, hm]
  refine ⟨hb, (le_div_iff₀ (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))).2 ?_⟩
  have he : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hf := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hc.le)
  rw [one_mul] at hf
  rw [mul_comm]
  linarith

private theorem width_limit (ε c a : ℝ) :
    Tendsto (fun T : ℝ => (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T))) atTop (nhds 0) := by
  have hp : Tendsto (fun T : ℝ => Real.exp (4 * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hd : Tendsto (fun T : ℝ => Real.exp (4 * T) - Real.exp (-4 * T)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right atTop (-1 : ℝ) hp)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have he : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    change Real.exp (4 * T) + -1 ≤ Real.exp (4 * T) - Real.exp (-4 * T)
    linarith
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    hd.inv_tendsto_atTop.const_mul (ε + c - a)

theorem OMA.solution : type_of% @OMA.S_mo_182694.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m a t x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      change HasDerivAt (fun s => Real.exp (2 * s) * x i) (2 * (Real.exp (2 * t) * x i)) t
      rw [show 2 * (Real.exp (2 * t) * x i) = (Real.exp (2 * t) * 2) * x i by ring]
      exact (expDeriv 2 t).mul_const (x i)
    · intro j
      change HasDerivAt (fun s => Real.exp (-2 * s) * y j) (-2 * (Real.exp (-2 * t) * y j)) t
      rw [show -2 * (Real.exp (-2 * t) * y j) = (Real.exp (-2 * t) * -2) * y j by ring]
      exact (expDeriv (-2) t).mul_const (y j)
    · simp only [energy]
      have hder := (((expDeriv 4 t).mul_const (nsq k x)).neg.add
        ((expDeriv (-4) t).mul_const (nsq m y))).add_const a
      convert! hder using 1 <;> ring
    · intro h
      have hx := mul_nonneg (Real.exp_pos (4 * t)).le (nsq_nonneg k x)
      have hy := mul_nonneg (Real.exp_pos (-4 * t)).le (nsq_nonneg m y)
      rcases h with h | h
      · have hp := mul_pos (Real.exp_pos (4 * t)) (nsq_pos k x h)
        linarith
      · have hp := mul_pos (Real.exp_pos (-4 * t)) (nsq_pos m y h)
        linarith
  · intro k m a ε c T y hε _ _ hy
    have hz : nsq k (0 : Fin k → ℝ) = 0 := by simp [nsq]
    change a - ε ≤ morseF k m a (negGradFlow k m T 0 y).1
      (negGradFlow k m T 0 y).2 ∧ morseF k m a 0 y ≤ c
    rw [energy, morseF, hz, mul_zero, neg_zero, zero_add, zero_add]
    have hp := mul_nonneg (Real.exp_pos (-4 * T)).le (nsq_nonneg m y)
    constructor <;> linarith
  · intro k m a ε c T x y _ hc hT h
    exact width k m a ε c T x y hc hT h
  · intro ε c a _ _
    exact width_limit ε c a
  · intro k m a ε c x y _ hc h
    have hx : x = 0 := by
      by_contra hn
      have hp := nsq_pos k x hn
      have he := (width_limit ε c a).eventually (gt_mem_nhds hp)
      have ht : ∀ᶠ T : ℝ in atTop, 0 < T := eventually_gt_atTop 0
      obtain ⟨T, hlt, hT⟩ := (he.and ht).exists
      exact (not_lt_of_ge (width k m a ε c T x y hc hT (h T hT)).2) hlt
    refine ⟨hx, ?_⟩
    have hh := (h 1 zero_lt_one).2
    have hz : nsq k (0 : Fin k → ℝ) = 0 := by simp [nsq]
    rw [morseF, hx, hz] at hh
    linarith
