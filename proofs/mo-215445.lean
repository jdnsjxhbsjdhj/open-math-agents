import OMAStatements.S_mo_215445
import Mathlib

open OMA.S_mo_215445 Filter Topology
namespace OMA_Helpers

lemma holo : DifferentiableOn ℂ expInv {z : ℂ | z ≠ 0} := by
  intro z hz
  have h : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (1 / z)) z :=
    ((differentiableAt_const (1 : ℂ)).fun_div differentiableAt_fun_id (show z ≠ 0 from hz)).cexp
  exact h.differentiableWithinAt

lemma nonzero : ∃ hf : DifferentiableOn ℂ expInv slitPlane, toHyperfunction expInv hf ≠ 0 := by
  refine ⟨holo.mono (by intro z hz; exact fun e => (show z.im ≠ 0 from hz) (by simp [e])), ?_⟩
  intro he
  obtain ⟨h, hd, heq⟩ := Submodule.Quotient.mk_eq_zero _ |>.mp he
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let w : ℂ := B + Complex.I
  have wi : w.im = 1 := by simp [w]
  have wn : 1 ≤ ‖w‖ := by simpa [wi] using Complex.abs_im_le_norm w
  have wz : w ≠ 0 := by intro e; simp [e] at wi
  have hi : w⁻¹.im ≠ 0 := by
    rw [Complex.inv_im, wi]
    exact div_ne_zero (by norm_num) (by simp [wz])
  have hb := hB w⁻¹ (by simpa [Metric.mem_closedBall, norm_inv] using
    (inv_le_one_of_one_le₀ wn))
  rw [← heq _ hi] at hb
  change ‖expInv w⁻¹‖ ≤ B at hb
  simp [expInv, Complex.norm_exp, w] at hb
  linarith [Real.add_one_le_exp B]

lemma pairing (m : ℕ) :
    expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) ∧
    expInvPairing (fun z : ℂ => z ^ m) ≠ 0 := by
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hn : ((m+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (m+1).factorial_ne_zero
  suffices h : expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) from
    ⟨h, by rw [h]; exact div_ne_zero one_ne_zero hn⟩
  unfold expInvPairing
  rw [tsum_eq_single m]
  · simp only [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    field_simp
  · intro k hk
    rcases lt_or_gt_of_ne hk with h | h
    · simp [iteratedDeriv_pow, zero_pow (Nat.sub_pos_of_lt h).ne']
    · simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr h]

lemma bounds {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ N, ∀ x, ‖iteratedDeriv j f x‖ ≤ B := by
  have aux (j : ℕ) : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  choose b hb using fun j => (aux j).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv j (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)))
  obtain ⟨B,hB⟩ := ((Set.finite_Iic N).image b).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun j hj x =>
    (hb j x).trans ((hB (Set.mem_image_of_mem b hj)).trans (le_max_left _ _))⟩

lemma scale (T : DistributionSupportedAtZero) (m : ℕ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), f x = (x : ℂ) ^ m)
    (c : ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) (fun x => f (c * x)))
    (hk : HasCompactSupport (fun x => f (c * x))) :
    T.toFun (fun x => f (c * x)) = (c : ℂ) ^ m * T.toFun f := by
  let g := fun x => f (c * x)
  let a := -(c : ℂ) ^ m
  have ha : ContDiff ℝ (⊤ : ℕ∞) (a • f) := contDiff_const.smul hf
  have hs : HasCompactSupport (a • f) := hc.smul_left (f := fun _ => a)
  have hz : 0 ∉ tsupport (g + a • f) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have ht : Tendsto (fun x : ℝ => c * x) (𝓝 0) (𝓝 0) := by
      simpa [Pi.mul_def] using (continuous_const.mul continuous_id' :
        Continuous (fun x : ℝ => c * x)).tendsto 0
    filter_upwards [he, ht.eventually he] with x hx hy
    change f (c*x) = _ at hy
    simp [g, a, hx, hy, mul_pow]
  have h := T.supp_zero (g + a • f) (hg.add ha) (hk.add hs) hz
  rw [T.map_add g (a • f) hg hk ha hs, T.map_smul _ _ hf hc] at h
  exact sub_eq_zero.mp (by simpa [g, a, sub_eq_add_neg] using h)

lemma finiteOrder (T : DistributionSupportedAtZero) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → ∀ χ : ℝ → ℂ, IsCutoffAtZero χ →
      T.toFun (fun x : ℝ => χ x * (x : ℂ) ^ m) = 0 := by
  have K := isCompact_closedBall (0 : ℝ) 1
  obtain ⟨N,C,hC,hT⟩ := T.exists_order_bound _ K
  refine ⟨N, ?_⟩
  rintro m hm χ ⟨hd,hk,he⟩
  let f := fun x : ℝ => χ x * (x : ℂ) ^ m
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hd.mul (Complex.ofRealCLM.contDiff.pow m)
  have hc : HasCompactSupport f := hk.mul_right (f' := fun x : ℝ => (x : ℂ) ^ m)
  have he' : ∀ᶠ x in 𝓝 (0 : ℝ), f x = (x : ℂ) ^ m := by
    filter_upwards [he] with x hx using by simp [f,hx]
  change T.toFun f = 0
  by_contra h
  have hp := norm_pos_iff.mpr h
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B,hB,hb⟩ := bounds hf hc N
  obtain ⟨c,hc'⟩ := exists_gt (max (max 1 R) (C * B / ‖T.toFun f‖))
  obtain ⟨hc1,hr⟩ := max_lt_iff.mp hc'
  obtain ⟨h1,hR'⟩ := max_lt_iff.mp hc1
  have cp : 0 < c := by linarith
  let g := fun x : ℝ => f (c * x)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.mul contDiff_id)
  have hs : tsupport g ⊆ Metric.closedBall (0 : ℝ) 1 := by
    intro x hx
    have hx' : c * x ∈ tsupport f :=
      tsupport_comp_subset_preimage f (show Continuous (fun x : ℝ => c*x) by fun_prop) hx
    have hxr := hR hx'
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Real.norm_eq_abs,
      abs_of_pos cp] at hxr ⊢
    exact le_of_mul_le_mul_left (by simpa using hxr.trans hR'.le) cp
  have hgc : HasCompactSupport g := K.of_isClosed_subset (isClosed_tsupport _) hs
  have ht := hT g hg hgc hs (c ^ N * B) (by positivity) (by
    intro j hj x _
    have hj' : ContDiff ℝ j f :=
      hf.of_le (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top))
    unfold g
    rw [iteratedDeriv_comp_const_smul hj' c, norm_smul, norm_pow,
      Real.norm_eq_abs, abs_of_pos cp]
    exact mul_le_mul (pow_le_pow_right₀ h1.le hj) (hb j hj _) (norm_nonneg _) (by positivity))
  change ‖T.toFun (fun x => f (c*x))‖ ≤ _ at ht
  rw [scale T m f hf hc he' c hg hgc, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos cp] at ht
  apply (not_lt_of_ge ht)
  calc
    C * (c ^ N * B) = c ^ N * (C * B) := by ring
    _ < c ^ N * (c * ‖T.toFun f‖) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hr) (by positivity)
    _ = c ^ (N+1) * ‖T.toFun f‖ := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1.le hm) hp.le

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_215445.main := by
  refine ⟨holo, nonzero, pairing, finiteOrder, ?_⟩
  rintro ⟨T, χ, hχ, he⟩
  obtain ⟨N,hN⟩ := finiteOrder T
  exact (pairing (N+1)).2 ((he _).symm.trans (hN _ (Nat.lt_succ_self N) χ hχ))
