import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R3

-- Reduction HasseWeil.exists_hasMeromorphicContinuation.R3.H1.R1 of step HasseWeil.exists_hasMeromorphicContinuation.R3.H1
-- Credit: @erubboli

/-!
Use one smoothing parameter for the product of the two Dirichlet series.
The frequency of the pair (m,n) is mn, not m+n. Its Mellin transform is
Gamma(s) times the square, with only one Gamma factor to remove.

The first input concerns absolute convergence of the ordinary series.
The second is cancellation of the smoothed double sum at zero; it is a
substantial extra estimate, not a consequence of absolute convergence.
Local continuity and exponential decay at infinity are proved below, as
is the Mellin identity giving zero error at the interior probes.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R3_H1_R1

open Filter Topology Asymptotics Set MeasureTheory

/-- A weighted absolute sum of the single coefficients. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∀ σ : ℝ, 3 / 2 < σ → Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ σ)

/-- Rapid decay of the heat sum at the origin. The use of term at zero
sets the coefficient at index zero to zero on each axis. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    let a (n : ℕ) : ℂ := E.LFunction n
    let heat (t : ℝ) := ∑' i : ℕ × ℕ, LSeries.term a 0 i.1 * LSeries.term a 0 i.2 *
      Real.exp (-((i.1 : ℝ) * i.2) * t)
    ∀ b : ℝ, heat =O[𝓝[>] 0] (fun t : ℝ => t ^ b)

lemma smooth_tail (x t : ℝ) (hx : 1 ≤ x) (ht : 1 ≤ t) :
    Real.exp (-x*t) ≤ Real.exp (-x) * Real.exp (1-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

lemma smooth_dom (x u t : ℝ) (hx : 1 ≤ x) (hu : 0 < u) (ht : u ≤ t) :
    Real.exp (-x*t) ≤ 1 / x^2 * (2 / u^2) := by
  have hx' : 0 < x := by linarith
  have hm : -x*t ≤ -(x*u) := by nlinarith
  refine (Real.exp_le_exp.mpr hm).trans ?_
  rw [Real.exp_neg, inv_eq_one_div, div_mul_div_comm, one_mul]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  have h := Real.pow_div_factorial_le_exp (x*u) (by positivity) 2
  norm_num [Nat.factorial] at h
  nlinarith [show x^2 * u^2 = (x*u)^2 by ring]

lemma smooth_transform {I : Type} [Countable I] (a : I → ℂ) (p : I → ℝ)
    (hp : ∀ i, a i = 0 ∨ 1 ≤ p i)
    (h2 : Summable fun i => ‖a i‖ / (p i)^2)
    (hzero : ∀ b : ℝ, (fun t : ℝ => ∑' i, a i * Real.exp (-p i * t)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ b)) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s : ℂ, 0 < s.re →
      (Summable fun i => ‖a i‖ / (p i)^s.re) →
      HasSum (fun i => a i / (p i : ℂ)^s) (F s) := by
  let f (i : I) (t : ℝ) := a i * (Real.exp (-p i * t) : ℂ)
  let heat (t : ℝ) := ∑' i, f i t
  have bound (i : I) (u t : ℝ) (hu : 0 < u) (ht : u ≤ t) :
      ‖f i t‖ ≤ ‖a i‖ / (p i)^2 * (2 / u^2) := by
    rcases hp i with h | h
    · simp [f, h]
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [← mul_assoc, mul_one_div] using
      mul_le_mul_of_nonneg_left (smooth_dom _ _ _ h hu ht) (norm_nonneg (a i))
  have summ (t : ℝ) (ht : 0 < t) : Summable (fun i => f i t) :=
    (h2.mul_right (2 / t^2)).of_norm_bounded fun i => bound i t t ht le_rfl
  have hc : ContinuousOn heat (Ioi 0) := by
    apply continuousOn_of_locally_continuousOn
    intro x hx
    have hx' : 0 < x := hx
    refine ⟨Ioi (x/2), isOpen_Ioi, half_lt_self hx', ?_⟩
    exact continuousOn_tsum (f := f) (fun i => by unfold f; fun_prop)
      (h2.mul_right (2 / (x/2)^2)) (fun i t ht => bound i _ _ (half_pos hx') ht.2.le)
  have htop : heat =O[atTop] (fun t : ℝ => Real.exp (-1 * t)) := by
    apply IsBigO.of_bound ((∑' i, ‖f i 1‖) * Real.exp 1)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1 := (summ 1 (by norm_num)).norm
    have hT := (summ t (by linarith)).norm
    have hm (i : I) : ‖f i t‖ ≤ ‖f i 1‖ * Real.exp (1-t) := by
      rcases hp i with h | h
      · simp [f, h]
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (smooth_tail _ _ h ht) (norm_nonneg _)
    refine (norm_tsum_le_tsum_norm hT).trans ((hT.tsum_le_tsum hm (h1.mul_right _)).trans ?_)
    rw [tsum_mul_right, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    simp [sub_eq_add_neg]
  have hd : Differentiable ℂ (mellin heat) := by
    intro s
    apply mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0:ℝ) < 1)
      (hc.locallyIntegrableOn measurableSet_Ioi) htop (hzero (-(s.re - 1)))
    linarith
  have hm : Meromorphic (mellin heat) := fun s => (hd.analyticAt s).meromorphicAt
  refine ⟨mellin heat / Complex.Gamma, hm.div Meromorphic.Gamma, ?_⟩
  intro s hs hsumm
  have hsum := hasSum_mellin (a := a) (p := p) (F := heat)
    (fun i => (hp i).imp_right (fun h => by linarith)) hs (fun t ht => (summ t ht).hasSum) hsumm
  refine (hsum.div_const (Complex.Gamma s)).congr_fun fun i => ?_
  rw [div_right_comm, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hs)]

lemma pair_term (a : ℕ → ℂ) (s : ℂ) (i j : ℕ) :
    LSeries.term a s i * LSeries.term a s j =
      (LSeries.term a 0 i * LSeries.term a 0 j) / (((i : ℝ) * j : ℝ) : ℂ) ^ s := by
  by_cases hi : i = 0
  · simp [hi]
  by_cases hj : j = 0
  · simp [hj]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  simp [hi, hj, div_mul_div_comm]

lemma pair_weights (a : ℕ → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hs : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) :
    Summable fun i : ℕ × ℕ => ‖LSeries.term a 0 i.1 * LSeries.term a 0 i.2‖ /
      ((i.1 : ℝ) * i.2) ^ σ := by
  have hp : 0 ≤ (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) := fun n => by dsimp; positivity
  refine (hs.mul_of_nonneg hs hp hp).congr ?_
  rintro ⟨i, j⟩
  by_cases hi : i = 0
  · simp [hi, Real.zero_rpow hσ.ne']
  by_cases hj : j = 0
  · simp [hj, Real.zero_rpow hσ.ne']
  simp [hi, hj, Real.mul_rpow, div_mul_div_comm]

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R3.H1 := by
  intro h1 h2 K _ _ E _
  let a (n : ℕ) : ℂ := E.LFunction n
  let c (i : ℕ × ℕ) := LSeries.term a 0 i.1 * LSeries.term a 0 i.2
  let p (i : ℕ × ℕ) := (i.1 : ℝ) * i.2
  have hp (i : ℕ × ℕ) : c i = 0 ∨ 1 ≤ p i := by
    by_cases hi : i.1 = 0
    · exact Or.inl (by simp [c, hi])
    by_cases hj : i.2 = 0
    · exact Or.inl (by simp [c, hj])
    right
    unfold p
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  have hs (σ : ℝ) (hσ : 3/2 < σ) : Summable fun i => ‖c i‖ / (p i)^σ :=
    pair_weights a σ (by linarith) (h1 K E σ hσ)
  have hsq : Summable fun i => ‖c i‖ / (p i)^2 := by
    simpa using hs 2 (by norm_num)
  obtain ⟨F, hF, hm⟩ := smooth_transform c p hp hsq (h2 K E)
  have hsum (s : ℂ) (h : 3/2 < s.re) : HasSum (fun i : ℕ × ℕ =>
      LSeries.term a s i.1 * LSeries.term a s i.2) (F s) :=
    (hm s (by linarith) (hs s.re h)).congr_fun (fun i => pair_term a s i.1 i.2)
  refine ⟨F, hF, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (hsum _ ?_).summable
    rw [show (3:ℂ)/2 + (n:ℂ)⁻¹ = (((3:ℝ)/2 + (n:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact lt_add_of_pos_right _ (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine ⟨F _, hsum _ ?_, by simp⟩
    rw [show (2:ℂ) + (n:ℂ)⁻¹ = (((2:ℝ) + (n:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact lt_add_of_lt_of_nonneg (by norm_num) (by positivity)

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R3_H1_R1
