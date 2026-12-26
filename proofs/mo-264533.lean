import OMAStatements.S_mo_264533

open OMA.S_mo_264533 MeasureTheory MvPolynomial Filter
open scoped Topology ENNReal

namespace OMA.P264533

theorem log_ball (R : ℝ) :
    ∫⁻ w in Metric.closedBall (0 : ℂ) R, ENNReal.ofReal (Real.log ‖w‖ ^ 2) < ∞ := by
  set f : ℂ → ℝ≥0∞ := (Metric.closedBall (0 : ℂ) R).indicator
    (fun w => ENNReal.ofReal (Real.log ‖w‖ ^ 2)) with hf
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet, ← hf,
    ← Complex.lintegral_comp_polarCoord_symm f]
  have hC : ∀ r ∈ Set.Icc (0:ℝ) R, r * Real.log r ^ 2 ≤ 4 + |R| ^ 3 := by
    rintro r ⟨r0, rR⟩
    have p3 : 0 ≤ |R| ^ 3 := by positivity
    rcases r0.eq_or_lt with h | h
    · subst h
      rw [zero_mul]; linarith
    rcases le_or_gt r 1 with h1 | h1
    · have a := Real.abs_log_mul_self_rpow_lt r (1/2) h h1 (by norm_num)
      rw [← Real.sqrt_eq_rpow] at a
      have b := pow_le_pow_left₀ (abs_nonneg _) a.le 2
      rw [sq_abs, mul_pow, Real.sq_sqrt r0] at b
      norm_num at b
      linarith
    · have l0 : 0 ≤ Real.log r := Real.log_nonneg h1.le
      have l1 : Real.log r ≤ r := Real.log_le_self r0
      have q : r * Real.log r ^ 2 ≤ r ^ 3 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 l1 2) r0
        linarith [show r * r ^ 2 = r ^ 3 by ring]
      have := pow_le_pow_left₀ r0 (rR.trans (le_abs_self R)) 3
      linarith
  set S : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi with hS
  have le : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p)
        ≤ S.indicator (fun _ => ENNReal.ofReal (4 + |R| ^ 3)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : 0 < r := hr
    have nw : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    by_cases h : r ≤ R
    · have m : (r, θ) ∈ S := ⟨⟨hr0.le, h⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
      have m' : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0:ℂ) R :=
        mem_closedBall_zero_iff.2 (by rw [nw]; exact h)
      rw [Set.indicator_of_mem m, hf, Set.indicator_of_mem m', nw,
        smul_eq_mul, ← ENNReal.ofReal_mul hr0.le]
      exact ENNReal.ofReal_le_ofReal (hC r ⟨hr0.le, h⟩)
    · have m' : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0:ℂ) R :=
        fun c => h (by rwa [mem_closedBall_zero_iff, nw] at c)
      rw [hf, Set.indicator_of_notMem m', smul_zero]
      exact bot_le
  refine lt_of_le_of_lt (setLIntegral_mono' polarCoord.open_target.measurableSet le) ?_
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
  rw [lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- log of a linear factor normalised by its Mahler measure. -/
noncomputable def hr (r x : ℂ) : ℝ := Real.log ‖x - r‖ - Real.log (max 1 ‖r‖)

theorem factor_bound (ρ : ℝ) (hρ : 1 ≤ ρ) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ r : ℂ,
    ∫⁻ x in Metric.closedBall (0 : ℂ) ρ, ENNReal.ofReal (hr r x ^ 2) ≤ C := by
  set A := Real.log (1 + ρ) + Real.log (2 * ρ) + Real.log 2 with hA
  have l1 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
  have l2 : 0 ≤ Real.log (2 * ρ) := Real.log_nonneg (by linarith)
  have l3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set I := ∫⁻ w in Metric.closedBall (0 : ℂ) (3 * ρ), ENNReal.ofReal (Real.log ‖w‖ ^ 2) with hI
  set V := volume (Metric.closedBall (0 : ℂ) ρ) with hV
  have Vt : V < ∞ := (isCompact_closedBall _ _).measure_lt_top
  refine ⟨ENNReal.ofReal (2 * A ^ 2) * V + 2 * I, ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top Vt,
      ENNReal.mul_lt_top (by norm_num) (log_ball _)⟩, fun r => ?_⟩
  have m1 : (1:ℝ) ≤ max 1 ‖r‖ := le_max_left _ _
  have lm : 0 ≤ Real.log (max 1 ‖r‖) := Real.log_nonneg m1
  have upper : ∀ x : ℂ, ‖x‖ ≤ ρ → x ≠ r → hr r x ≤ Real.log (1 + ρ) := by
    intro x hx hne
    have p : 0 < ‖x - r‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have le : ‖x - r‖ ≤ (1 + ρ) * max 1 ‖r‖ := by
      have := norm_sub_le x r
      have := le_max_right 1 ‖r‖
      nlinarith
    have := Real.log_le_log p le
    rw [Real.log_mul (by positivity) (by positivity)] at this
    unfold hr; linarith
  have point : ∀ x : ℂ, ‖x‖ ≤ ρ → x ≠ r →
      hr r x ^ 2 ≤ 2 * A ^ 2 + (if ‖r‖ ≤ 2 * ρ then 2 * Real.log ‖x - r‖ ^ 2 else 0) := by
    intro x hx hne
    have up := upper x hx hne
    by_cases h : ‖r‖ ≤ 2 * ρ
    · rw [if_pos h]
      have lmle : Real.log (max 1 ‖r‖) ≤ Real.log (2 * ρ) :=
        Real.log_le_log (by positivity) (max_le (by linarith) h)
      have a1 : |hr r x| ≤ A + |Real.log ‖x - r‖| := by
        rw [abs_le]
        have := neg_abs_le (Real.log ‖x - r‖)
        have := abs_nonneg (Real.log ‖x - r‖)
        constructor
        · unfold hr; linarith
        · linarith
      have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      rw [sq_abs] at a2
      nlinarith [sq_nonneg (A - |Real.log ‖x - r‖|), sq_abs (Real.log ‖x - r‖)]
    · rw [if_neg h, add_zero]
      push Not at h
      have big : max 1 ‖r‖ = ‖r‖ := max_eq_right (by linarith)
      have low : ‖r‖ / 2 ≤ ‖x - r‖ := by
        have := norm_sub_norm_le r x
        rw [norm_sub_rev] at this
        linarith
      have r0 : 0 < ‖r‖ := by linarith
      have := Real.log_le_log (by positivity) low
      rw [Real.log_div r0.ne' two_ne_zero] at this
      have a1 : |hr r x| ≤ A := by
        rw [abs_le]
        constructor
        · unfold hr; rw [big]; linarith
        · linarith
      have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      rw [sq_abs] at a2
      nlinarith [sq_nonneg A]
  have ae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : ℂ) ρ), ENNReal.ofReal (hr r x ^ 2)
      ≤ ENNReal.ofReal (2 * A ^ 2)
        + (if ‖r‖ ≤ 2 * ρ then 2 * ENNReal.ofReal (Real.log ‖x - r‖ ^ 2) else 0) := by
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume r)] with x hx hne
    have := ENNReal.ofReal_le_ofReal (point x (mem_closedBall_zero_iff.1 hx) hne)
    refine this.trans (le_trans ENNReal.ofReal_add_le (add_le_add le_rfl (le_of_eq ?_)))
    split_ifs
    · rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    · exact ENNReal.ofReal_zero
  refine (lintegral_mono_ae ae).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  refine add_le_add le_rfl ?_
  split_ifs with h
  · have meas : Measurable fun x : ℂ => ENNReal.ofReal (Real.log ‖x - r‖ ^ 2) :=
      ((Real.measurable_log.comp (measurable_id.sub_const r).norm).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ meas]
    refine mul_le_mul_right ?_ 2
    rw [hI, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
      ← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
      ← lintegral_sub_right_eq_self
        ((Metric.closedBall (0:ℂ) (3 * ρ)).indicator
          fun w => ENNReal.ofReal (Real.log ‖w‖ ^ 2)) r]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0:ℂ) ρ
    · have : x - r ∈ Metric.closedBall (0:ℂ) (3 * ρ) := by
        rw [mem_closedBall_zero_iff] at hx ⊢
        have := norm_sub_le x r
        linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem this]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  · simp

theorem eval_bound (n d : ℕ) (ρ B : ℝ) (hρ : 1 ≤ ρ) (hB : 0 ≤ B) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ F : MvPolynomial (Fin n) ℂ, F.totalDegree ≤ d → (∀ m, ‖coeff m F‖ ≤ B) →
      ∀ z : Fin n → ℂ, ‖z‖ ≤ ρ → ‖eval z F‖ ≤ M := by
  set T : Finset (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding |>
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).map with hT
  refine ⟨T.card * (B * ρ ^ d), by positivity, fun F hd hc z hz => ?_⟩
  have sub : F.support ⊆ T := by
    intro m hm
    rw [hT, Finset.mem_map]
    refine ⟨fun i => m i, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have h1 := (le_totalDegree hm).trans hd
      have h2 : m i ≤ m.sum fun _ e => e := by
        by_cases h : i ∈ m.support
        · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) h
        · rw [Finsupp.notMem_support_iff.1 h]; exact Nat.zero_le _
      omega
    · ext i; simp
  rw [eval_eq']
  refine (norm_sum_le _ _).trans ?_
  have term : ∀ m ∈ F.support, ‖coeff m F * ∏ i, z i ^ m i‖ ≤ B * ρ ^ d := by
    intro m hm
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hc m) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    have h1 := (le_totalDegree hm).trans hd
    have h2 : ∑ i, m i ≤ d := by
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    calc ∏ i, ‖z i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _
      _ = ρ ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ρ ^ d := pow_le_pow_right₀ hρ h2
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub)
    (by positivity)

theorem one_var (d : ℕ) (ρ : ℝ) (C1 : ℝ≥0∞)
    (hC1 : ∀ r : ℂ, ∫⁻ x in Metric.closedBall (0 : ℂ) ρ, ENNReal.ofReal (hr r x ^ 2) ≤ C1)
    (q : Polynomial ℂ) (hq : q ≠ 0) (hd : q.natDegree ≤ d) :
    ∫⁻ x in Metric.closedBall (0 : ℂ) ρ, ENNReal.ofReal (Real.log ‖q.eval x‖ ^ 2)
      ≤ ENNReal.ofReal ((d + 1) * Real.log q.mahlerMeasure ^ 2)
          * volume (Metric.closedBall (0 : ℂ) ρ) + ENNReal.ofReal (d + 1) * (d * C1) := by
  have card : q.roots.card ≤ d := (Polynomial.card_roots' q).trans hd
  have point : ∀ x, q.eval x ≠ 0 → Real.log ‖q.eval x‖ ^ 2
      ≤ (d + 1) * Real.log q.mahlerMeasure ^ 2
        + (d + 1) * (q.roots.map fun r => hr r x ^ 2).sum := by
    intro x hx
    have split : q = Polynomial.C q.leadingCoeff
        * (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
      (IsAlgClosed.splits q).eq_prod_roots
    have ev : q.eval x = q.leadingCoeff * (q.roots.map fun a => x - a).prod := by
      conv_lhs => rw [split]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      simp [Function.comp_def]
    have lc : ‖q.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hq)
    have ne : ∀ r ∈ q.roots, x - r ≠ 0 := by
      intro r hr h
      rw [sub_eq_zero] at h
      subst h
      exact hx (Polynomial.mem_roots'.1 hr).2
    have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, x - r ≠ 0) →
        Real.log ‖(s.map fun a => x - a).prod‖
          = (s.map fun r => hr r x).sum + Real.log (s.map fun a => max 1 ‖a‖).prod
        ∧ (s.map fun a => x - a).prod ≠ 0 ∧ (s.map fun a => max 1 ‖a‖).prod ≠ 0 := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        intro h
        obtain ⟨e, n1, n2⟩ := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
        have ha := h a (Multiset.mem_cons_self _ _)
        have m0 : max 1 ‖a‖ ≠ 0 := (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        refine ⟨?_, mul_ne_zero ha n1, mul_ne_zero m0 n2⟩
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 n1),
          Real.log_mul m0 n2, e]
        unfold hr; ring
    obtain ⟨e, n1, n2⟩ := gen q.roots ne
    have total : Real.log ‖q.eval x‖
        = Real.log q.mahlerMeasure + (q.roots.map fun r => hr r x).sum := by
      rw [ev, norm_mul, Real.log_mul lc (norm_ne_zero_iff.2 n1), e,
        Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Real.log_mul lc n2]
      ring
    have cs : ∀ s : Multiset ℝ, s.sum ^ 2 ≤ s.card * (s.map fun t => t ^ 2).sum := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        have k : 2 * a * s.sum ≤ s.card * a ^ 2 + (s.map fun t => t ^ 2).sum := by
          clear ih
          induction s using Multiset.induction with
          | empty => simp
          | cons b s ih =>
            simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one]
            nlinarith [sq_nonneg (a - b)]
        nlinarith
    have h := cs (Real.log q.mahlerMeasure ::ₘ q.roots.map fun r => hr r x)
    rw [Multiset.sum_cons, ← total] at h
    simp only [Multiset.card_cons, Multiset.card_map, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_map, Function.comp_def] at h
    refine h.trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right card 1) ?_
    refine add_nonneg (sq_nonneg _) (Multiset.sum_nonneg fun t ht => ?_)
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ht
    exact sq_nonneg _
  have meas : ∀ r : ℂ, Measurable fun x => ENNReal.ofReal (hr r x ^ 2) := fun r =>
    (((Real.measurable_log.comp (measurable_id.sub_const r).norm).sub_const _).pow_const
      2).ennreal_ofReal
  have msum : ∀ s : Multiset ℂ,
      Measurable (fun x => (s.map fun r => ENNReal.ofReal (hr r x ^ 2)).sum) ∧
      ∫⁻ x in Metric.closedBall (0 : ℂ) ρ, (s.map fun r => ENNReal.ofReal (hr r x ^ 2)).sum
        ≤ s.card * C1 := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      refine ⟨(meas a).add ih.1, ?_⟩
      rw [lintegral_add_left (meas a), add_mul, one_mul, add_comm (_ * C1)]
      exact add_le_add (hC1 a) ih.2
  have ofs : ∀ (x : ℂ) (s : Multiset ℂ), ENNReal.ofReal (s.map fun r => hr r x ^ 2).sum
      = (s.map fun r => ENNReal.ofReal (hr r x ^ 2)).sum := by
    intro x s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ENNReal.ofReal_add (sq_nonneg _), ih]
      refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ht
      exact sq_nonneg _
  have ae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : ℂ) ρ),
      ENNReal.ofReal (Real.log ‖q.eval x‖ ^ 2)
      ≤ ENNReal.ofReal ((d + 1) * Real.log q.mahlerMeasure ^ 2)
        + ENNReal.ofReal (d + 1) * (q.roots.map fun r => ENNReal.ofReal (hr r x ^ 2)).sum := by
    have fin : ∀ᵐ x : ℂ, q.eval x ≠ 0 := by
      have : {x : ℂ | q.IsRoot x}.Finite := Polynomial.finite_setOf_isRoot hq
      exact measure_eq_zero_iff_ae_notMem.1 (this.measure_zero volume)
    filter_upwards [ae_restrict_of_ae fin] with x hx
    refine (ENNReal.ofReal_le_ofReal (point x hx)).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl (le_of_eq ?_)))
    rw [ENNReal.ofReal_mul (by positivity), ofs]
  refine (lintegral_mono_ae ae).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul _ (msum q.roots).1]
  refine add_le_add le_rfl (mul_le_mul_right ((msum q.roots).2.trans ?_) _)
  exact mul_le_mul_left (by exact_mod_cast card) _

theorem uniform (d : ℕ) (ρ δ B : ℝ) (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ F : MvPolynomial (Fin n) ℂ, F.totalDegree ≤ d →
      (∀ m, ‖coeff m F‖ ≤ B) → (∃ m, δ ≤ ‖coeff m F‖) →
      (∫⁻ z in Metric.closedBall (0 : Fin n → ℂ) ρ,
          ENNReal.ofReal (Real.log ‖eval z F‖ ^ 2) ≤ C) ∧
      ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : Fin n → ℂ) ρ), eval z F ≠ 0 := by
  have ρ0 : (0:ℝ) ≤ ρ := by linarith
  induction n with
  | zero =>
    set L := |Real.log δ| + |Real.log B| with hL
    refine ⟨ENNReal.ofReal (L ^ 2) * volume (Metric.closedBall (0 : Fin 0 → ℂ) ρ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top,
      fun F _ hc ⟨m, hm⟩ => ?_⟩
    have m0 : m = 0 := Subsingleton.elim _ _
    subst m0
    have ev : ∀ z : Fin 0 → ℂ, eval z F = coeff 0 F := by
      intro z
      conv_lhs => rw [eq_C_of_isEmpty F]
      rw [eval_C]
    have pos : 0 < ‖coeff 0 F‖ := lt_of_lt_of_le hδ hm
    constructor
    · rw [← setLIntegral_const]
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      rw [ev]
      have a := Real.log_le_log hδ hm
      have b := Real.log_le_log pos (hc 0)
      have : |Real.log ‖coeff 0 F‖| ≤ L := by
        rw [abs_le]
        have := neg_abs_le (Real.log δ)
        have := le_abs_self (Real.log B)
        have := abs_nonneg (Real.log δ)
        have := abs_nonneg (Real.log B)
        constructor <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rwa [sq_abs] at this
    · refine Eventually.of_forall fun z => ?_
      rw [ev]
      exact norm_pos_iff.1 pos
  | succ n ih =>
    obtain ⟨Cn, Cnt, hCn⟩ := ih
    obtain ⟨C1, C1t, hC1⟩ := factor_bound ρ hρ
    obtain ⟨M, M0, hM⟩ := eval_bound n d ρ B hρ hB
    set Bx := Metric.closedBall (0 : ℂ) ρ with hBx
    set P := Metric.closedBall (0 : Fin n → ℂ) ρ with hP
    have Vt : volume Bx < ∞ := (isCompact_closedBall _ _).measure_lt_top
    have Pt : volume P < ∞ := (isCompact_closedBall _ _).measure_lt_top
    set U := Real.log ((d + 1) * M) with hU
    set c := (d : ℝ) * Real.log 2 with hc'
    set α : ℝ≥0∞ := ENNReal.ofReal ((d + 1) * (U ^ 2 + 2 * c ^ 2)) * volume Bx
      + ENNReal.ofReal (d + 1) * (d * C1) with hα
    set β : ℝ≥0∞ := ENNReal.ofReal ((d + 1) * 2) * volume Bx with hβ
    have αt : α < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top Vt,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) C1t)⟩
    have βt : β < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top Vt
    refine ⟨α * volume P + β * Cn,
      ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top αt Pt, ENNReal.mul_lt_top βt Cnt⟩,
      fun F hd hc ⟨m, hm⟩ => ?_⟩
    set p := finSuccEquiv ℂ n F with hp
    have cc : ∀ k (s : Fin n →₀ ℕ), coeff s (p.coeff k) = coeff (s.cons k) F := fun k s =>
      finSuccEquiv_coeff_coeff s F k
    have adeg : ∀ k, (p.coeff k).totalDegree ≤ d := by
      intro k
      by_cases h : p.coeff k = 0
      · rw [h, totalDegree_zero]; exact Nat.zero_le _
      · have : (p.coeff k).totalDegree + k ≤ F.totalDegree :=
          totalDegree_coeff_finSuccEquiv_add_le F k h
        omega
    have pdeg : p.natDegree ≤ d := by
      rw [hp, natDegree_finSuccEquiv]
      exact (degreeOf_le_totalDegree F 0).trans hd
    set a := p.coeff (m 0) with ha
    have am : δ ≤ ‖coeff m.tail a‖ := by rwa [ha, cc, Finsupp.cons_tail]
    have IH := hCn a (adeg _) (fun s => by rw [ha, cc]; exact hc _) ⟨_, am⟩
    set q : (Fin n → ℂ) → Polynomial ℂ := fun w => p.map (eval w) with hq
    have ev : ∀ (x : ℂ) (w : Fin n → ℂ), eval (Fin.cons x w) F = (q w).eval x := fun x w =>
      eval_eq_eval_mv_eval' w x F
    have qc : ∀ w k, (q w).coeff k = eval w (p.coeff k) := fun w k => Polynomial.coeff_map _ _
    have qdeg : ∀ w, (q w).natDegree ≤ d := fun w => Polynomial.natDegree_map_le.trans pdeg
    have good : ∀ w, eval w a ≠ 0 → q w ≠ 0 := by
      intro w h e
      apply h
      rw [ha, ← qc, e, Polynomial.coeff_zero]
    have inner : ∀ w ∈ P, eval w a ≠ 0 →
        ∫⁻ x in Bx, ENNReal.ofReal (Real.log ‖(q w).eval x‖ ^ 2)
          ≤ α + β * ENNReal.ofReal (Real.log ‖eval w a‖ ^ 2) := by
      intro w hw hw0
      have q0 := good w hw0
      have Mpos : 0 < (q w).mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero q0
      have up : (q w).mahlerMeasure ≤ (d + 1) * M := by
        refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans ?_
        rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) (d + 1)
          (Nat.lt_succ_of_le (qdeg w))]
        have : ∀ k ∈ Finset.range (d + 1), ‖(q w).coeff k‖ ≤ M := by
          intro k _
          rw [qc]
          exact hM _ (adeg k) (fun s => by rw [cc]; exact hc _) w
            (mem_closedBall_zero_iff.1 hw)
        refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have low : ‖eval w a‖ ≤ 2 ^ d * (q w).mahlerMeasure := by
        rw [ha, ← qc]
        refine (Polynomial.norm_coeff_le_choose_mul_mahlerMeasure _ _).trans
          (mul_le_mul_of_nonneg_right ?_ Mpos.le)
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right two_pos (qdeg w))
      have logbound : Real.log (q w).mahlerMeasure ^ 2
          ≤ U ^ 2 + 2 * c ^ 2 + 2 * Real.log ‖eval w a‖ ^ 2 := by
        have h1 : Real.log (q w).mahlerMeasure ≤ U := Real.log_le_log Mpos up
        have h2 : Real.log ‖eval w a‖ - c ≤ Real.log (q w).mahlerMeasure := by
          have := Real.log_le_log (norm_pos_iff.2 hw0) low
          rw [Real.log_mul (by positivity) Mpos.ne', Real.log_pow] at this
          rw [hc']; linarith
        rcases le_total 0 (Real.log (q w).mahlerMeasure) with h | h
        · nlinarith [sq_nonneg c, sq_nonneg (Real.log ‖eval w a‖)]
        · nlinarith [sq_nonneg U, sq_nonneg (Real.log ‖eval w a‖ + c)]
      refine (one_var d ρ C1 hC1 (q w) q0 (qdeg w)).trans ?_
      have : ENNReal.ofReal ((d + 1) * Real.log (q w).mahlerMeasure ^ 2)
          ≤ ENNReal.ofReal ((d + 1) * (U ^ 2 + 2 * c ^ 2))
            + ENNReal.ofReal ((d + 1) * 2) * ENNReal.ofReal (Real.log ‖eval w a‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        have := mul_le_mul_of_nonneg_left logbound (show (0:ℝ) ≤ d + 1 by positivity)
        linarith
      refine (add_le_add (mul_le_mul_left this _) le_rfl).trans (le_of_eq ?_)
      rw [hα, hβ, ← hBx]
      ring
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with he
    have esymm : ∀ (x : ℂ) (w : Fin n → ℂ), e.symm (x, w) = (Fin.cons x w : Fin (n + 1) → ℂ) := by
      intro x w
      change Fin.insertNth 0 x w = (Fin.cons x w : Fin (n + 1) → ℂ)
      rw [Fin.insertNth_zero']
    have pre : e ⁻¹' (Bx ×ˢ P) = Metric.closedBall (0 : Fin (n + 1) → ℂ) ρ := by
      ext z
      obtain ⟨⟨x, w⟩, rfl⟩ := e.symm.surjective z
      rw [Set.mem_preimage, e.apply_symm_apply, esymm, Set.mem_prod, hBx, hP,
        mem_closedBall_zero_iff, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
        pi_norm_le_iff_of_nonneg ρ0, pi_norm_le_iff_of_nonneg ρ0, Fin.forall_fin_succ]
      simp
    have mp : MeasurePreserving e
        (volume.restrict (Metric.closedBall (0 : Fin (n + 1) → ℂ) ρ))
        ((volume.restrict Bx).prod (volume.restrict P)) := by
      rw [Measure.prod_restrict, ← pre]
      exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).restrict_preimage
        (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
    have cont : Continuous fun y : ℂ × (Fin n → ℂ) => eval (Fin.cons y.1 y.2 : Fin (n+1) → ℂ) F :=
      (MvPolynomial.continuous_eval F).comp (continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using continuous_fst
        · simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_snd)
    have aew : ∀ᵐ w ∂volume.restrict P, w ∈ P ∧ eval w a ≠ 0 :=
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).and IH.2
    have back : ∀ z : Fin (n + 1) → ℂ, eval (Fin.cons (e z).1 (e z).2 : Fin (n+1) → ℂ) F
        = eval z F := by
      intro z
      rw [← esymm, Prod.mk.eta, e.symm_apply_apply]
    constructor
    · have G : Measurable fun y : ℂ × (Fin n → ℂ) =>
          ENNReal.ofReal (Real.log ‖eval (Fin.cons y.1 y.2 : Fin (n+1) → ℂ) F‖ ^ 2) :=
        ((Real.measurable_log.comp cont.measurable.norm).pow_const 2).ennreal_ofReal
      have t := mp.lintegral_comp G
      simp only [back] at t
      rw [t, lintegral_prod_symm _ G.aemeasurable]
      have am2 : Measurable fun w : Fin n → ℂ =>
          ENNReal.ofReal (Real.log ‖eval w a‖ ^ 2) :=
        ((Real.measurable_log.comp (MvPolynomial.continuous_eval a).measurable.norm).pow_const
          2).ennreal_ofReal
      have step : ∀ᵐ w ∂volume.restrict P,
          (∫⁻ x in Bx, ENNReal.ofReal (Real.log ‖eval (Fin.cons x w : Fin (n+1) → ℂ) F‖ ^ 2))
            ≤ α + β * ENNReal.ofReal (Real.log ‖eval w a‖ ^ 2) := by
        filter_upwards [aew] with w hw
        simp only [ev]
        exact inner w hw.1 hw.2
      refine (lintegral_mono_ae step).trans ?_
      rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ am2]
      exact add_le_add le_rfl (mul_le_mul_right IH.1 _)
    · have Z : MeasurableSet {y : ℂ × (Fin n → ℂ) |
          eval (Fin.cons y.1 y.2 : Fin (n+1) → ℂ) F ≠ 0} :=
        (isOpen_ne_fun cont continuous_const).measurableSet
      have pr : ∀ᵐ y ∂(volume.restrict Bx).prod (volume.restrict P),
          eval (Fin.cons y.1 y.2 : Fin (n+1) → ℂ) F ≠ 0 := by
        have sw : ∀ᵐ y ∂(volume.restrict P).prod (volume.restrict Bx),
            eval (Fin.cons y.2 y.1 : Fin (n+1) → ℂ) F ≠ 0 := by
          refine (Measure.ae_prod_iff_ae_ae (measurable_swap Z)).2 ?_
          filter_upwards [aew] with w hw
          have : {x : ℂ | (q w).IsRoot x}.Finite := Polynomial.finite_setOf_isRoot (good w hw.2)
          have fin : ∀ᵐ x : ℂ, (q w).eval x ≠ 0 :=
            measure_eq_zero_iff_ae_notMem.1 (this.measure_zero volume)
          filter_upwards [ae_restrict_of_ae fin] with x hx
          rwa [ev]
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae sw
      filter_upwards [mp.quasiMeasurePreserving.ae pr] with z hz
      rwa [back] at hz

theorem l1 (n d : ℕ) (Fs : ℕ → MvPolynomial (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ)
    (hd : ∀ i, (Fs i).totalDegree ≤ d)
    (hc : ∀ m, Tendsto (fun i => coeff m (Fs i)) atTop (𝓝 (coeff m F))) (hF : F ≠ 0)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    let μ := volume.restrict (Metric.closedBall (0 : Fin n → ℂ) ρ)
    Integrable (pot F) μ ∧ (∀ᶠ i in atTop, Integrable (pot (Fs i)) μ) ∧
      Tendsto (fun i => ∫ z, |pot (Fs i) z - pot F z| ∂μ) atTop (𝓝 0) := by
  intro μ
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hF
  have Fd : F.totalDegree ≤ d := by
    refine Finset.sup_le fun s hs => ?_
    have s0 : coeff s F ≠ 0 := mem_support_iff.1 hs
    obtain ⟨i, hi⟩ := ((hc s).eventually_ne s0).exists
    exact (le_totalDegree (mem_support_iff.2 hi)).trans (hd i)
  set δ := ‖coeff m F‖ / 2 with hδ
  have δ0 : 0 < δ := by have := norm_pos_iff.2 hm; positivity
  -- a uniform bound on all coefficients
  have small : ∀ s : Fin n →₀ ℕ, d < (s.sum fun _ e => e) →
      coeff s F = 0 ∧ ∀ i, coeff s (Fs i) = 0 := fun s hs =>
    ⟨coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt Fd hs),
      fun i => coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (hd i) hs)⟩
  set T : Finset (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding |>
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).map with hT
  have outT : ∀ s ∉ T, d < (s.sum fun _ e => e) := by
    intro s hs
    by_contra h
    apply hs
    rw [hT, Finset.mem_map]
    refine ⟨fun i => s i, ?_, by ext i; simp⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have h2 : s i ≤ s.sum fun _ e => e := by
      by_cases h : i ∈ s.support
      · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) h
      · rw [Finsupp.notMem_support_iff.1 h]; exact Nat.zero_le _
    omega
  set B := ∑ s ∈ T, (‖coeff s F‖ + 1) with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have evB : ∀ᶠ i in atTop, ∀ s ∈ T, ‖coeff s (Fs i)‖ ≤ ‖coeff s F‖ + 1 := by
    rw [eventually_all_finset]
    intro s _
    exact (hc s).norm.eventually (eventually_le_nhds (lt_add_one _))
  have mem_le : ∀ (G : MvPolynomial (Fin n) ℂ), (∀ s ∉ T, coeff s G = 0) →
      (∀ s ∈ T, ‖coeff s G‖ ≤ ‖coeff s F‖ + 1) → ∀ s, ‖coeff s G‖ ≤ B := by
    intro G h0 h1 s
    by_cases hs : s ∈ T
    · exact (h1 s hs).trans (Finset.single_le_sum (f := fun t => ‖coeff t F‖ + 1)
        (fun _ _ => by positivity) hs)
    · rw [h0 s hs, norm_zero]; exact B0
  have evδ : ∀ᶠ i in atTop, δ ≤ ‖coeff m (Fs i)‖ :=
    (hc m).norm.eventually (eventually_ge_nhds (by have := norm_pos_iff.2 hm; linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evB.and evδ)
  obtain ⟨C, Ct, hC⟩ := uniform d ρ δ B hρ δ0 B0 n
  have G : ∀ i, N ≤ i → _ := fun i hi => hC (Fs i) (hd i)
    (mem_le _ (fun s hs => (small s (outT s hs)).2 i) (hN i hi).1) ⟨m, (hN i hi).2⟩
  have GF := hC F Fd (mem_le _ (fun s hs => (small s (outT s hs)).1)
    (fun s _ => by linarith)) ⟨m, by rw [hδ]; linarith [norm_nonneg (coeff m F)]⟩
  have meas : ∀ H : MvPolynomial (Fin n) ℂ, AEStronglyMeasurable (pot H) μ := fun H =>
    (Real.measurable_log.comp
      (MvPolynomial.continuous_eval H).measurable.norm).aestronglyMeasurable
  have sqC : C ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) Ct.ne
  have two : ∀ (H : MvPolynomial (Fin n) ℂ) (ν : Measure (Fin n → ℂ)), ν ≤ μ →
      (∫⁻ z, ENNReal.ofReal (Real.log ‖eval z H‖ ^ 2) ∂μ ≤ C) →
      eLpNorm (pot H) 2 ν ≤ C ^ (1 / 2 : ℝ) := by
    intro H ν hν h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_trans (lintegral_mono' hν fun z => le_of_eq ?_) h
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le,
      Real.rpow_two, sq_abs, pot]
  have mem2 : ∀ (H : MvPolynomial (Fin n) ℂ),
      (∫⁻ z, ENNReal.ofReal (Real.log ‖eval z H‖ ^ 2) ∂μ ≤ C) → MemLp (pot H) 2 μ :=
    fun H h => ⟨meas H, lt_of_le_of_lt (two H μ le_rfl h) sqC⟩
  have iF : Integrable (pot F) μ := (mem2 F GF.1).integrable one_le_two
  have iN : ∀ i, Integrable (pot (Fs (i + N))) μ := fun i =>
    (mem2 _ (G _ (Nat.le_add_left _ _)).1).integrable one_le_two
  refine ⟨iF, (eventually_ge_atTop N).mono fun i hi => (mem2 _ (G i hi).1).integrable one_le_two,
    ?_⟩
  have ui : UnifIntegrable (fun i => pot (Fs (i + N))) 1 μ := by
    intro ε hε
    set K := (C ^ (1 / 2 : ℝ)).toReal with hK
    have K0 : 0 ≤ K := ENNReal.toReal_nonneg
    refine ⟨(ε / (K + 1)) ^ 2, by positivity, fun i s hs hμ => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (meas _).restrict).trans ?_
    have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
      norm_num
    rw [e, Measure.restrict_apply_univ]
    have a := two _ (μ.restrict s) Measure.restrict_le_self (G _ (Nat.le_add_left N i)).1
    have b : μ s ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ε / (K + 1)) := by
      refine (ENNReal.rpow_le_rpow hμ (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    refine (mul_le_mul' a b).trans ?_
    rw [← ENNReal.ofReal_toReal sqC.ne, ← hK, ← ENNReal.ofReal_mul K0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have ae : ∀ᵐ z ∂μ, Tendsto (fun i => pot (Fs (i + N)) z) atTop (𝓝 (pot F z)) := by
    filter_upwards [GF.2] with z hz
    have ev : Tendsto (fun i => eval z (Fs i)) atTop (𝓝 (eval z F)) := by
      have ex : ∀ H : MvPolynomial (Fin n) ℂ, (∀ s ∉ T, coeff s H = 0) →
          eval z H = ∑ s ∈ T, coeff s H * ∏ j, z j ^ s j := by
        intro H h
        rw [eval_eq']
        refine Finset.sum_subset (fun s hs => ?_) (fun s _ hs => ?_)
        · by_contra c
          exact mem_support_iff.1 hs (h s c)
        · rw [notMem_support_iff.1 hs, zero_mul]
      rw [ex F fun s hs => (small s (outT s hs)).1]
      simp_rw [fun i => ex (Fs i) fun s hs => (small s (outT s hs)).2 i]
      exact tendsto_finsetSum _ fun s _ => (hc s).mul_const _
    exact ((ev.comp (tendsto_add_atTop_nat N)).norm).log (norm_ne_zero_iff.2 hz)
  have lim := tendsto_Lp_finite_of_tendsto_ae (μ := μ) le_rfl ENNReal.one_ne_top
    (fun i => meas (Fs (i + N))) (memLp_one_iff_integrable.2 iF) ui ae
  have lim2 : Tendsto (fun i => ∫ z, |pot (Fs (i + N)) z - pot F z| ∂μ) atTop (𝓝 0) := by
    have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at t
    refine t.congr fun i => ?_
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm ((meas _).sub iF.aestronglyMeasurable)]
    rfl
  exact (tendsto_add_atTop_iff_nat N).1 lim2

end OMA.P264533

theorem OMA.solution : type_of% @OMA.S_mo_264533.main := by
  intro n d Fs F hd hc hF
  have big : ∀ K : Set (Fin n → ℂ), IsCompact K →
      ∃ ρ : ℝ, 1 ≤ ρ ∧ K ⊆ Metric.closedBall 0 ρ := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max 1 r, le_max_left _ _, hr.trans (Metric.closedBall_subset_closedBall
      (le_max_right _ _))⟩
  have loc : ∀ K : Set (Fin n → ℂ), IsCompact K →
      IntegrableOn (pot F) K ∧ (∀ᶠ i in atTop, IntegrableOn (pot (Fs i)) K) ∧
      Tendsto (fun i => ∫ z in K, |pot (Fs i) z - pot F z|) atTop (𝓝 0) := by
    intro K hK
    obtain ⟨ρ, h1, hs⟩ := big K hK
    obtain ⟨a, b, c⟩ := OMA.P264533.l1 n d Fs F hd hc hF ρ h1
    have a' : IntegrableOn (pot F) K := IntegrableOn.mono_set a hs
    have b' : ∀ᶠ i in atTop, IntegrableOn (pot (Fs i)) K :=
      b.mono fun i hi => IntegrableOn.mono_set hi hs
    refine ⟨a', b', ?_⟩
    refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun _ => abs_nonneg _)
      ?_ c
    filter_upwards [b] with i hi
    exact setIntegral_mono_set (hi.sub a).abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hs)
  refine ⟨loc, fun g hg hgs => ?_⟩
  set K := tsupport g with hK
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgs
  obtain ⟨a, b, c⟩ := loc K hgs
  have zero : ∀ (f : (Fin n → ℂ) → ℝ), ∫ z, g z * f z = ∫ z in K, g z * f z := by
    intro f
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have ig : ∀ f : (Fin n → ℂ) → ℝ, IntegrableOn f K → IntegrableOn (fun z => g z * f z) K :=
    fun f hf => Integrable.bdd_mul hf hg.aestronglyMeasurable (Eventually.of_forall hM)
  rw [zero]
  simp_rw [zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    (g := fun i => M * ∫ z in K, |pot (Fs i) z - pot F z|) ?_ (by simpa using c.const_mul M)
  filter_upwards [b] with i hi
  rw [← integral_sub (ig _ hi) (ig _ a), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.sub a).abs.const_mul M)
    (Eventually.of_forall fun z => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs (pot (Fs i) z - pot F z)]
  exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
