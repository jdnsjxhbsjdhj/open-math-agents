import OMAStatements.S_mo_459520
import Mathlib

namespace OMA.P_mo_459520

open OMA.S_mo_459520

lemma ellipK_bounds {k : ℝ} (hk : |k| < 1) :
    Real.pi / 2 ≤ ellipK k ∧ ellipK k ≤ (Real.pi / 2) / Real.sqrt (1 - k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [sq_abs k, abs_nonneg k]
  have h1k : 0 < 1 - k ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr h1k
  have hcont : Continuous (fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (Real.continuous_sin.pow 2)))) fun θ => ?_
    have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)]
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      intervalIntegrable_const (hcont.intervalIntegrable _ _)
      (fun θ _ => by
        have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
        have hpos : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
          have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
          nlinarith [sq_nonneg k]
        have hle1 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; nlinarith [sq_nonneg k]
        exact one_le_inv₀ (Real.sqrt_pos.mpr hpos) |>.mpr hle1)
    simpa [ellipK] using h
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      (hcont.intervalIntegrable _ _) intervalIntegrable_const
      (fun θ _ => by
        have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        have hge : 1 - k ^ 2 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith [sq_nonneg k]
        have hsq_le : Real.sqrt (1 - k ^ 2) ≤ Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
          Real.sqrt_le_sqrt hge
        exact inv_anti₀ hsq_pos hsq_le)
    simpa [ellipK, div_eq_mul_inv] using h

lemma wallis_even (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) =
      (Real.pi / 2) * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 2) =
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m) := by
      have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun x : ℝ => Real.sin x ^ (2 * m + 1))
            ((2 * m + 1 : ℝ) * Real.sin θ ^ (2 * m) * Real.cos θ) θ := fun θ _ => by
        have := (Real.hasDerivAt_sin θ).pow (2 * m + 1)
        refine this.congr_deriv ?_; push_cast; ring
      have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin θ) θ := fun θ _ => by
        exact (Real.hasDerivAt_cos θ).neg.congr_deriv (neg_neg _)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((continuous_const.mul (Real.continuous_sin.pow (2 * m))).mul Real.continuous_cos |>.intervalIntegrable _ _)
        (Real.continuous_sin.intervalIntegrable _ _)
      simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _),
        mul_zero, neg_zero, zero_sub] at hibp
      have hlhs : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 1) * Real.sin θ =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 2) :=
        intervalIntegral.integral_congr fun θ _ => by ring
      have hrhs : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((2 * m + 1 : ℝ) * Real.sin θ ^ (2 * m) * Real.cos θ) * (-Real.cos θ) =
          -(2 * m + 1 : ℝ) * ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m)) -
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 2))) := by
        rw [← intervalIntegral.integral_sub
          (f := fun θ : ℝ => Real.sin θ ^ (2 * m))
          (g := fun θ : ℝ => Real.sin θ ^ (2 * m + 2))
          ((Real.continuous_sin.pow (2 * m)).intervalIntegrable _ _)
          ((Real.continuous_sin.pow (2 * m + 2)).intervalIntegrable _ _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
        calc ((2 * m + 1 : ℝ) * Real.sin θ ^ (2 * m) * Real.cos θ) * (-Real.cos θ)
            = -(2 * m + 1 : ℝ) * (Real.sin θ ^ (2 * m) * Real.cos θ ^ 2) := by ring
          _ = -(2 * m + 1 : ℝ) * (Real.sin θ ^ (2 * m) * (1 - Real.sin θ ^ 2)) := by rw [hcs]
          _ = -(2 * m + 1 : ℝ) * (Real.sin θ ^ (2 * m) - Real.sin θ ^ (2 * m + 2)) := by
                rw [pow_add, pow_two]; ring
      rw [hlhs, hrhs] at hibp
      have hm2 : (2 * m + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hm2]; linarith
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, hstep, ih]
    have hf : ((2 * m + 2).factorial : ℝ) =
        (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfm : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : (m + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (2 * m + 2 : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [hf, hfm, pow_succ (4 : ℝ) m]
    field_simp [h1, h2, h3, h4]
    ring

end OMA.P_mo_459520

open OMA.P_mo_459520 OMA.S_mo_459520 in
theorem OMA.solution : type_of% @OMA.S_mo_459520.main := by
  intro k n N
  have hK0 : ellipK 0 = Real.pi / 2 := by simp [ellipK]
  have hKpos : ∀ x : ℝ, |x| < 1 → 0 < ellipK x := fun x hx =>
    lt_of_lt_of_le (by linarith [Real.pi_pos]) (ellipK_bounds hx).1
  have hsqrt_lt : ∀ x : ℝ, 0 < x → x < 1 → |Real.sqrt (1 - x ^ 2)| < 1 := fun x hx0 hx1 => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    nlinarith
  have htheta_eq : theta3Trunc N k = 1 + 2 * ∑ m ∈ Finset.Icc 1 N, k ^ (m ^ 2) := by
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert 0 ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
          (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy z 0 with hn | rfl | hp
        · right; right; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩ | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
    have h0nm : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
        (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; rintro (⟨m, ⟨h1, _⟩, h⟩ | ⟨m, ⟨h1, _⟩, h⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)))
        ((Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      rcases hz1 with ⟨m1, ⟨h1, _⟩, rfl⟩; rcases hz2 with ⟨m2, ⟨h2, _⟩, he⟩; omega
    unfold theta3Trunc
    rw [hsplit, Finset.sum_insert h0nm, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    simp only [Int.natAbs_zero, zero_pow (by norm_num : 2 ≠ 0), pow_zero,
      Int.natAbs_natCast, Int.natAbs_neg]
    ring
  refine ⟨hK0, by simp [ellipK], fun hk => ellipK_bounds hk, wallis_even n, ?_, ?_, ?_, ?_, htheta_eq⟩
  · intro hk0 hk1
    have h1 : 0 < ellipK k := hKpos k (by rwa [abs_of_pos hk0])
    have h2 : 0 < ellipK (Real.sqrt (1 - k ^ 2)) := hKpos _ (hsqrt_lt k hk0 hk1)
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) h2) h1
  · have hhalf : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
      have hs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hs, show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num]
      rw [show (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 from hs.symm, Real.sqrt_sq (by positivity)]
    have hpos : ellipK (1 / Real.sqrt 2) ≠ 0 := ne_of_gt (hKpos _ (by
      rw [abs_of_pos (by positivity)]
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      exact (div_lt_one (by positivity)).mpr this))
    unfold jacobiQ; rw [hhalf]; congr 1; field_simp [hpos]
  · intro hk0 hk1
    have h1 : ellipK k ≠ 0 := ne_of_gt (hKpos k (by rwa [abs_of_pos hk0]))
    have h2 : ellipK (Real.sqrt (1 - k ^ 2)) ≠ 0 := ne_of_gt (hKpos _ (hsqrt_lt k hk0 hk1))
    have hsq : Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2) = k := by
      rw [Real.sq_sqrt (by nlinarith), show 1 - (1 - k ^ 2) = k ^ 2 by ring,
        Real.sqrt_sq (le_of_lt hk0)]
    unfold jacobiQ
    rw [Real.log_exp, Real.log_exp, hsq]
    field_simp [h1, h2]
  · have hth0 : theta3Trunc N 0 = 1 := by
      have h := htheta_eq
      unfold theta3Trunc
      have : ∀ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (0 : ℝ) ^ (z.natAbs ^ 2) = if z = 0 then 1 else 0 := by
        intro z _
        by_cases hz : z = 0
        · simp [hz]
        · simp [hz, zero_pow (by positivity : z.natAbs ^ 2 ≠ 0)]
      rw [Finset.sum_congr rfl this]; simp
    exact ⟨hth0, by rw [hK0, hth0]; ring⟩
