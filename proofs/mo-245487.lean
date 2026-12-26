import OMAStatements.S_mo_245487

open OMA.S_mo_245487
open Filter Set
open scoped Topology BigOperators

private theorem len_deriv {f : ℝ → ℝ} {t v : ℝ}
    (hf : HasDerivAt f v t) (h : 1 < f t) :
    HasDerivAt (hypLen f) (2 * v / Real.sqrt (f t ^ 2 - 1)) t := by
  unfold hypLen
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_assoc, mul_comm (Real.sqrt (f t ^ 2 - 1))⁻¹ v]
    using (((Real.hasDerivAt_arcosh h).comp t hf).const_mul (2 : ℝ))

private theorem general_len (f : ℝ → ℝ) (t : ℝ)
    (hf : ContDiffAt ℝ 2 f t) (h : 1 < f t) :
    deriv (hypLen f) t = 2 * deriv f t / Real.sqrt (f t ^ 2 - 1) ∧
    deriv (deriv (hypLen f)) t =
      2 * (deriv (deriv f) t * (f t ^ 2 - 1) - f t * deriv f t ^ 2) /
        (f t ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
  have hdf := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdd : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hp : 0 < f t ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have hr : (f t ^ 2 - 1) ^ ((3 : ℝ) / 2) = Real.sqrt (f t ^ 2 - 1) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
    congr 1
    norm_num
  have hev : deriv (hypLen f) =ᶠ[𝓝 t]
      (fun x => 2 * deriv f x / Real.sqrt (f x ^ 2 - 1)) := by
    have hnear : ∀ᶠ x in 𝓝 t, 1 < f x :=
      continuousAt_const.eventually_lt hdf.continuousAt h
    filter_upwards [hf.eventually (by norm_num), hnear] with x hx hfx
    exact (len_deriv (hx.differentiableAt (by norm_num)).hasDerivAt hfx).deriv
  have hden := (((hdf.pow 2).sub_const 1).sqrt hp.ne')
  have hquot := (hdd.hasDerivAt.const_mul 2).div hden hs.ne'
  refine ⟨(len_deriv hdf h).deriv, ?_⟩
  rw [(hquot.congr_of_eventuallyEq hev).deriv, hr]
  change (2 * deriv (deriv f) t * Real.sqrt (f t ^ 2 - 1) -
    2 * deriv f t * (2 * f t ^ (2 - 1) * deriv f t / (2 * Real.sqrt (f t ^ 2 - 1)))) /
      Real.sqrt (f t ^ 2 - 1) ^ 2 = _
  set q := Real.sqrt (f t ^ 2 - 1)
  rw [← hsq]
  norm_num
  field_simp [hs.ne'] <;> ring

private theorem trace_deriv (A t₀ t : ℝ) :
    HasDerivAt (eqTrace A t₀) (A * Real.sinh (t - t₀)) t := by
  unfold eqTrace
  simpa using (((Real.hasDerivAt_cosh (t - t₀)).comp t
    ((hasDerivAt_id t).sub_const t₀)).const_mul A)

private theorem trace_deriv₂ (A t₀ t : ℝ) :
    deriv (deriv (eqTrace A t₀)) t = eqTrace A t₀ t := by
  have he : deriv (eqTrace A t₀) = fun s => A * Real.sinh (s - t₀) :=
    funext fun s => (trace_deriv A t₀ s).deriv
  rw [he]
  simpa [eqTrace] using (((Real.hasDerivAt_sinh (t - t₀)).comp t
    ((hasDerivAt_id t).sub_const t₀)).const_mul A).deriv

private theorem trace_gt {A : ℝ} (hA : 1 < A) (t₀ t : ℝ) : 1 < eqTrace A t₀ t :=
  by
    apply hA.trans_le
    simpa [eqTrace] using
      (mul_le_mul_of_nonneg_left (Real.one_le_cosh (t - t₀)) (show 0 ≤ A by linarith))

private theorem trace_smooth (A t₀ : ℝ) : ContDiff ℝ 2 (eqTrace A t₀) := by
  unfold eqTrace
  fun_prop

private theorem trace_len (A t₀ t : ℝ) (hA : 1 < A) :
    deriv (deriv (hypLen (eqTrace A t₀))) t =
      2 * (A ^ 2 - 1) * eqTrace A t₀ t /
        (eqTrace A t₀ t ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
  rw [(general_len _ _ (trace_smooth A t₀).contDiffAt (trace_gt hA t₀ t)).2,
    trace_deriv₂, (trace_deriv A t₀ t).deriv]
  have hs := Real.cosh_sq_sub_sinh_sq (t - t₀)
  congr 1
  unfold eqTrace
  linear_combination (2 * A ^ 3 * Real.cosh (t - t₀)) * hs

private theorem trace_pos (A t₀ t : ℝ) (hA : 1 < A) :
    0 < deriv (deriv (hypLen (eqTrace A t₀))) t := by
  rw [trace_len A t₀ t hA]
  have hx := trace_gt hA t₀ t
  exact div_pos (mul_pos (mul_pos (by norm_num) (by nlinarith)) (by linarith))
    (Real.rpow_pos_of_pos (by nlinarith) _)

theorem OMA.solution : type_of% @OMA.S_mo_245487.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f t hf h
    obtain ⟨h₁, h₂⟩ := general_len f t hf h
    refine ⟨h₁, h₂, ?_⟩
    intro hn
    rw [h₂]
    exact div_pos (mul_pos (by norm_num) hn) (Real.rpow_pos_of_pos (by nlinarith) _)
  · intro A t₀ t hA
    have ht := trace_gt hA t₀ t
    have ht₀ := trace_gt hA t₀ t₀
    have hm : eqTrace A t₀ t₀ ≤ eqTrace A t₀ t := by
      simpa [eqTrace] using
        (mul_le_mul_of_nonneg_left (Real.one_le_cosh (t - t₀)) (show 0 ≤ A by linarith))
    refine ⟨ht, trace_len A t₀ t hA, trace_pos A t₀ t hA, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (Real.strictMonoOn_arcosh.monotoneOn (show eqTrace A t₀ t₀ ∈ Ioi 0 from zero_lt_one.trans ht₀)
          (show eqTrace A t₀ t ∈ Ioi 0 from zero_lt_one.trans ht) hm) (by norm_num)
    · constructor
      · intro he
        have he' : eqTrace A t₀ t = eqTrace A t₀ t₀ :=
          Real.arcosh_injOn ht.le ht₀.le (by dsimp [hypLen] at he; linarith)
        have hc : Real.cosh (t - t₀) = 1 := by
          simpa [eqTrace, show A ≠ 0 by linarith] using he'
        have hz : t - t₀ = 0 := by
          by_contra hn
          exact (ne_of_gt (Real.one_lt_cosh.mpr hn)) hc
        linarith
      · rintro rfl
        rfl
  · intro m A t₀ t hm hA
    have hd (i : Fin m) (x : ℝ) := len_deriv (trace_deriv (A i) (t₀ i) x)
      (trace_gt (hA i) (t₀ i) x)
    have h₁ : deriv (fun s => ∑ i : Fin m, hypLen (eqTrace (A i) (t₀ i)) s) =
        fun s => ∑ i : Fin m, deriv (hypLen (eqTrace (A i) (t₀ i))) s := by
      funext s
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i s).differentiableAt.hasDerivAt).deriv
    have hdiff (i : Fin m) : DifferentiableAt ℝ (deriv (hypLen (eqTrace (A i) (t₀ i)))) t := by
      have he : deriv (hypLen (eqTrace (A i) (t₀ i))) =
          fun s => 2 * (A i * Real.sinh (s - t₀ i)) /
            Real.sqrt (eqTrace (A i) (t₀ i) s ^ 2 - 1) :=
        funext fun s => (hd i s).deriv
      rw [he]
      have hh := trace_gt (hA i) (t₀ i) t
      have hp : 0 < eqTrace (A i) (t₀ i) t ^ 2 - 1 := by nlinarith
      have hx := trace_deriv (A i) (t₀ i) t
      exact (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => 2 * (A i * Real.sinh (s - t₀ i))) t).div
        ((((hx.pow 2).sub_const 1).sqrt hp.ne').differentiableAt) (Real.sqrt_pos.2 hp).ne'
    rw [h₁, (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdiff i).hasDerivAt).deriv]
    exact Finset.sum_pos (fun i _ => trace_pos (A i) (t₀ i) t (hA i))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
