import OMAStatements.S_mo_249388

open OMA.S_mo_249388 Filter Topology Set
open scoped ContDiff Manifold

namespace OMA.P_mo_249388

theorem frontier_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (hc : Continuous Φ) (X : E → E) (h : ∀ p, Φ p = 1 → 0 < fderiv ℝ Φ p (X p)) :
    frontier {p | Φ p < 1} = {p | Φ p = 1} := by
  apply Subset.antisymm
  · exact frontier_lt_subset_eq hc continuous_const
  · intro p hp
    have hp1 : Φ p = 1 := hp
    have ho : IsOpen {p | Φ p < 1} := isOpen_lt hc continuous_const
    rw [ho.frontier_eq]
    refine ⟨?_, fun h1 => absurd hp1 (ne_of_lt h1)⟩
    by_contra hcl
    have h2 : ∀ᶠ q in 𝓝 p, Φ p ≤ Φ q := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with q hq
      rw [hp1]
      by_contra hq2
      exact hq (subset_closure (lt_of_not_ge hq2))
    have h3 : IsLocalMin Φ p := h2
    have h4 := h p hp1
    rw [h3.fderiv_eq_zero] at h4
    simp at h4

/-- a smooth monotone majorant of a monotone function on the half-line -/
theorem majorant (m : ℝ → ℝ) (hm : Monotone m) :
    ∃ ρ h : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, HasDerivAt ρ (h s) s) ∧ (∀ s, 0 ≤ h s) ∧
      ∀ s, 0 ≤ s → m s ≤ ρ s ∧ 1 ≤ ρ s := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ)
    (t := fun x : ℝ => Ici (max (m (x + 1)) 0)) (fun x => convex_Ici _) (by
      intro x
      refine ⟨max (m (x + 2)) 0, ?_⟩
      filter_upwards [Iio_mem_nhds (show x < x + 1 by linarith)] with y hy
      have hy' : y < x + 1 := hy
      exact max_le_max (hm (by linarith)) le_rfl)
  have hgs : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.contMDiff.contDiff
  have hgc : Continuous (g : ℝ → ℝ) := hgs.continuous
  have hg0 : ∀ x, 0 ≤ g x := fun x => (le_max_right _ _).trans (hg x)
  have hg1 : ∀ x, m (x + 1) ≤ g x := fun x => (le_max_left _ _).trans (hg x)
  have hint : ∀ a b : ℝ, IntervalIntegrable (g : ℝ → ℝ) MeasureTheory.volume a b :=
    fun a b => hgc.intervalIntegrable a b
  have hder : ∀ s, HasDerivAt (fun s : ℝ => max (m 1) 1 + ∫ x in (0 : ℝ)..s, g x) (g s) s := by
    intro s
    exact (intervalIntegral.integral_hasDerivAt_right (hint 0 s)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add _
  refine ⟨fun s => max (m 1) 1 + ∫ x in (0 : ℝ)..s, g x, g, ?_, hder, hg0, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hder s).differentiableAt, ?_⟩
    have : deriv (fun s : ℝ => max (m 1) 1 + ∫ x in (0 : ℝ)..s, g x) = g :=
      funext fun s => (hder s).deriv
    rw [this]
    exact hgs
  · intro s hs
    have hI : 0 ≤ ∫ x in (0 : ℝ)..s, g x :=
      intervalIntegral.integral_nonneg hs fun x _ => hg0 x
    refine ⟨?_, by linarith [le_max_right (m 1) 1]⟩
    by_cases h1 : s ≤ 1
    · linarith [le_max_left (m 1) 1, hm h1]
    · have h1' : 1 < s := lt_of_not_ge h1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 (s - 1))
        (hint (s - 1) s)
      have h2 : 0 ≤ ∫ x in (0 : ℝ)..(s - 1), g x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => hg0 x
      have h3 : ∫ _x in (s - 1)..s, m s ≤ ∫ x in (s - 1)..s, g x := by
        apply intervalIntegral.integral_mono_on (by linarith) (by simp) (hint _ _)
        intro x hx
        exact (hm (by linarith [hx.1])).trans (hg1 x)
      rw [intervalIntegral.integral_const] at h3
      have h4 : (s - (s - 1)) • m s = m s := by
        rw [sub_sub_cancel, one_smul]
      rw [h4] at h3
      linarith [le_max_right (m 1) 1]

section Singular

noncomputable def φ₁ (p : ℝ × ℝ × ℝ) : ℝ := p.2.1 ^ 2 + p.2.2 ^ 2
noncomputable def φ₂ (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - p.1) ^ 2 + (p.2.2 - p.1 ^ 2 / 2) ^ 2 + expNegInvGlue p.1
noncomputable def N (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
noncomputable def X₀ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2)

theorem φ₁_nonneg (p) : 0 ≤ φ₁ p := by unfold φ₁; positivity
theorem φ₂_nonneg (p) : 0 ≤ φ₂ p := by
  unfold φ₂
  have := expNegInvGlue.nonneg p.1
  positivity
theorem N_nonneg (p) : 0 ≤ N p := by unfold N; positivity

theorem smooth₁ : ContDiff ℝ ∞ φ₁ := by unfold φ₁; fun_prop
theorem smoothN : ContDiff ℝ ∞ N := by unfold N; fun_prop
theorem smooth₂ : ContDiff ℝ ∞ φ₂ := by
  unfold φ₂
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => expNegInvGlue p.1) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp contDiff_fst
  exact ContDiff.add (by fun_prop) h

theorem zero_mem (p) (h : φ₁ p * φ₂ p = 0) : p ∈ Λ := by
  obtain ⟨x, y, z⟩ := p
  rcases mul_eq_zero.1 h with h | h
  · left
    simp only [φ₁] at h
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    exact ⟨x, by rw [hy, hz]⟩
  · simp only [φ₂] at h
    have hg := expNegInvGlue.nonneg x
    have hg0 : expNegInvGlue x = 0 := by
      nlinarith [sq_nonneg (y - x), sq_nonneg (z - x ^ 2 / 2)]
    have hx : x ≤ 0 := expNegInvGlue.zero_iff_nonpos.1 hg0
    have h1 : (y - x) ^ 2 = 0 := by nlinarith [sq_nonneg (y - x), sq_nonneg (z - x ^ 2 / 2)]
    have h2 : (z - x ^ 2 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (y - x), sq_nonneg (z - x ^ 2 / 2)]
    have hy : y = x := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      linarith
    have hz : z = x ^ 2 / 2 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      linarith
    rcases hx.lt_or_eq with hx | hx
    · right
      exact ⟨x, hx, by rw [hy, hz]⟩
    · left
      refine ⟨0, ?_⟩
      rw [hy, hz, hx]
      norm_num

theorem mem_zero (p) (h : p ∈ Λ) : φ₁ p * φ₂ p = 0 := by
  rcases h with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
  · simp [φ₁]
  · have : φ₂ (t, t, t ^ 2 / 2) = 0 := by
      simp [φ₂, expNegInvGlue.zero_of_nonpos ht.le]
    rw [this, mul_zero]

theorem glue_deriv (x : ℝ) : 0 ≤ x * deriv expNegInvGlue x := by
  rcases lt_or_ge x 0 with hx | hx
  · have : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]
    simp
  · exact mul_nonneg hx expNegInvGlue.monotone.deriv_nonneg

theorem contact₀ : IsContactField α₃ X₀ := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let M : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hM : X₀ = M := by
    funext p
    simp [M, X₀]
  have hα : ∀ p, HasFDerivAt α₃ (-L) p := by
    intro p
    have h := (L.hasFDerivAt (x := p)).const_sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    exact h
  refine ⟨?_, fun _ => 2, ?_⟩
  · rw [hM]
    exact M.contDiff
  · intro p v
    unfold lieForm
    rw [(hα p).fderiv, hM, M.fderiv]
    simp [L, M, α₃]
    ring

theorem singular (W : Set (ℝ × ℝ × ℝ)) (hW : IsOpen W) (hΛ : Λ ⊆ W) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ Λ ⊆ U ∧ U ⊆ W ∧ HasSmoothConvexBoundary α₃ U ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ p ∈ U, (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ∈ U := by
  have hψc : Continuous fun p => φ₁ p * φ₂ p := smooth₁.continuous.mul smooth₂.continuous
  have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p, p ∉ W → N p ≤ k → 1 ≤ φ₁ p * φ₂ p * M := by
    intro k
    have hK : IsCompact ({p | N p ≤ k} ∩ Wᶜ) := by
      apply IsCompact.inter_right _ hW.isClosed_compl
      apply Metric.isCompact_of_isClosed_isBounded
        (isClosed_le smoothN.continuous continuous_const)
      apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := k + 1)).subset
      rintro ⟨x, y, z⟩ hp
      have hp' : x ^ 2 + y ^ 2 + z ^ 2 ≤ k := hp
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs]
      refine max_le ?_ (max_le ?_ ?_) <;> apply abs_le_of_sq_le_sq _ (by positivity) <;>
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    rcases ({p | N p ≤ k} ∩ Wᶜ).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, fun p hp hN => ?_⟩
      have : p ∈ ({p | N p ≤ k} ∩ Wᶜ) := ⟨hN, hp⟩
      rw [he] at this
      exact absurd this (notMem_empty p)
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hψc.continuousOn
      have hpos : 0 < φ₁ q * φ₂ q := by
        apply lt_of_le_of_ne (mul_nonneg (φ₁_nonneg q) (φ₂_nonneg q))
        intro h0
        exact hq.2 (hΛ (zero_mem q h0.symm))
      refine ⟨(φ₁ q * φ₂ q)⁻¹, by positivity, fun p hp hN => ?_⟩
      have h1 : φ₁ q * φ₂ q ≤ φ₁ p * φ₂ p := hmin (show p ∈ _ from ⟨hN, hp⟩)
      rw [← div_eq_mul_inv, one_le_div hpos]
      exact h1
  choose M hM0 hM1 using hM
  let m : ℝ → ℝ := fun s => ∑ i ∈ Finset.range (⌈s⌉₊ + 1), M i
  have hm : Monotone m := by
    intro s t hst
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono
      have := Nat.ceil_mono hst
      omega
    · intro i _ _
      exact hM0 i
  have hmM : ∀ s, M ⌈s⌉₊ ≤ m s := fun s =>
    Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_range.2 (Nat.lt_succ_self _))
  obtain ⟨ρ, h, hρs, hρd, hh, hρ⟩ := majorant m hm
  have hρmono : Monotone ρ := monotone_of_deriv_nonneg
    (fun s => (hρd s).differentiableAt) (fun s => by rw [(hρd s).deriv]; exact hh s)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p => φ₁ p * φ₂ p * ρ (N p)
  have hΦs : ContDiff ℝ ∞ Φ := (smooth₁.mul smooth₂).mul (hρs.comp smoothN)
  have hρ1 : ∀ p, 1 ≤ ρ (N p) := fun p => (hρ _ (N_nonneg p)).2
  have hder : ∀ p, Φ p = 1 → 0 < fderiv ℝ Φ p (X₀ p) := by
    rintro ⟨x, y, z⟩ hp
    set q : ℝ × ℝ × ℝ := (x, y, z) with hq
    have hline : HasDerivAt (fun t : ℝ => q + t • X₀ q) (X₀ q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X₀ q)).const_add q
    have h0 : q + (0 : ℝ) • X₀ q = q := by simp
    have hcomp : ∀ f : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
        HasDerivAt (fun t : ℝ => f (q + t • X₀ q)) (fderiv ℝ f q (X₀ q)) 0 := by
      intro f hf
      have h1 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • X₀ q) := by
        rw [h0]
        exact (hf.differentiable (by simp) q).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    have hx : HasDerivAt (fun t : ℝ => x + t * x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add x
    have hy : HasDerivAt (fun t : ℝ => y + t * y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add y
    have hz : HasDerivAt (fun t : ℝ => z + t * (2 * z)) (2 * z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * z)).const_add z
    have d1 : fderiv ℝ φ₁ q (X₀ q) = 2 * y ^ 2 + 4 * z ^ 2 := by
      refine (hcomp φ₁ smooth₁).unique ?_
      have := (hy.pow 2).add (hz.pow 2)
      refine this.congr_deriv ?_
      simp
      ring
    have d2 : fderiv ℝ φ₂ q (X₀ q)
        = 2 * (y - x) ^ 2 + 4 * (z - x ^ 2 / 2) ^ 2 + x * deriv expNegInvGlue x := by
      refine (hcomp φ₂ smooth₂).unique ?_
      have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue x) (x + 0 * x) := by
        rw [zero_mul, add_zero]
        exact ((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
      have h3 := HasDerivAt.comp (0 : ℝ) hg hx
      have := (((hy.sub hx).pow 2).add ((hz.sub ((hx.pow 2).div_const 2)).pow 2)).add h3
      refine this.congr_deriv ?_
      simp
      ring
    have dN : fderiv ℝ N q (X₀ q) = 2 * x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 := by
      refine (hcomp N smoothN).unique ?_
      have := ((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)
      refine this.congr_deriv ?_
      simp
      ring
    have dρ : fderiv ℝ (fun p => ρ (N p)) q (X₀ q) = h (N q) * fderiv ℝ N q (X₀ q) := by
      have h1 := HasDerivAt.comp_hasFDerivAt q (hρd (N q))
        (smoothN.differentiable (by simp) q).hasFDerivAt
      have h2 : fderiv ℝ (fun p => ρ (N p)) q = h (N q) • fderiv ℝ N q := h1.fderiv
      rw [h2]
      simp
    have dΦ : fderiv ℝ Φ q (X₀ q) = (fderiv ℝ φ₁ q (X₀ q) * φ₂ q + φ₁ q * fderiv ℝ φ₂ q (X₀ q))
        * ρ (N q) + φ₁ q * φ₂ q * fderiv ℝ (fun p => ρ (N p)) q (X₀ q) := by
      refine (hcomp Φ hΦs).unique ?_
      have e := ((hcomp φ₁ smooth₁).mul (hcomp φ₂ smooth₂)).mul
        (hcomp (fun p => ρ (N p)) (hρs.comp smoothN))
      refine e.congr_deriv ?_
      simp
    have hp' : φ₁ q * φ₂ q * ρ (N q) = 1 := hp
    have p1 : 0 < φ₁ q := by
      apply lt_of_le_of_ne (φ₁_nonneg q)
      intro h0
      rw [← h0] at hp'
      simp at hp'
    have p2 : 0 < φ₂ q := by
      apply lt_of_le_of_ne (φ₂_nonneg q)
      intro h0
      rw [← h0] at hp'
      simp at hp'
    have p3 : 0 < ρ (N q) := lt_of_lt_of_le one_pos (hρ1 q)
    have e1 : 0 < fderiv ℝ φ₁ q (X₀ q) := by
      have : φ₁ q = y ^ 2 + z ^ 2 := rfl
      rw [d1]
      nlinarith [sq_nonneg y, sq_nonneg z]
    have e2 : 0 ≤ fderiv ℝ φ₂ q (X₀ q) := by
      rw [d2]
      have := glue_deriv x
      positivity
    have e3 : 0 ≤ fderiv ℝ (fun p => ρ (N p)) q (X₀ q) := by
      rw [dρ, dN]
      have := hh (N q)
      positivity
    rw [dΦ]
    have a1 := mul_pos (mul_pos e1 p2) p3
    have a2 := mul_nonneg (mul_nonneg p1.le e2) p3.le
    have a3 := mul_nonneg (mul_pos p1 p2).le e3
    linarith [a1, a2, a3, add_mul (fderiv ℝ φ₁ q (X₀ q) * φ₂ q)
      (φ₁ q * fderiv ℝ φ₂ q (X₀ q)) (ρ (N q))]
  have hfr := frontier_eq Φ hΦs.continuous X₀ hder
  refine ⟨{p | Φ p < 1}, isOpen_lt hΦs.continuous continuous_const, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change φ₁ p * φ₂ p * ρ (N p) < 1
    rw [mem_zero p hp, zero_mul]
    exact one_pos
  · intro p hp
    by_contra hpW
    have h1 := hM1 ⌈N p⌉₊ p hpW (Nat.le_ceil _)
    have h2 : M ⌈N p⌉₊ ≤ ρ (N p) := (hmM _).trans (hρ _ (N_nonneg p)).1
    have h3 : φ₁ p * φ₂ p * M ⌈N p⌉₊ ≤ Φ p :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (φ₁_nonneg p) (φ₂_nonneg p))
    have h4 : Φ p < 1 := hp
    linarith
  · refine ⟨X₀, Φ, contact₀, hΦs, rfl, hfr, ?_⟩
    intro p hp
    rw [hfr] at hp
    exact hder p hp
  · rintro s hs0 hs1 ⟨x, y, z⟩ hp
    have hp' : Φ (x, y, z) < 1 := hp
    refine lt_of_le_of_lt ?_ hp'
    have s2 : s ^ 2 ≤ 1 := by nlinarith
    have s2' : 0 ≤ s ^ 2 := sq_nonneg s
    have s4 : (s ^ 2) ^ 2 ≤ 1 := by nlinarith
    have a1 : φ₁ (s * x, s * y, s ^ 2 * z) ≤ φ₁ (x, y, z) := by
      simp only [φ₁]
      nlinarith [mul_nonneg (sub_nonneg.2 s2) (sq_nonneg y),
        mul_nonneg (sub_nonneg.2 s4) (sq_nonneg z)]
    have a2 : φ₂ (s * x, s * y, s ^ 2 * z) ≤ φ₂ (x, y, z) := by
      simp only [φ₂]
      have hg : expNegInvGlue (s * x) ≤ expNegInvGlue x := by
        rcases le_total 0 x with hx | hx
        · exact expNegInvGlue.monotone (by nlinarith)
        · rw [expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs0 hx)]
          exact expNegInvGlue.nonneg x
      nlinarith [mul_nonneg (sub_nonneg.2 s2) (sq_nonneg (y - x)),
        mul_nonneg (sub_nonneg.2 s4) (sq_nonneg (z - x ^ 2 / 2))]
    have a3 : N (s * x, s * y, s ^ 2 * z) ≤ N (x, y, z) := by
      simp only [N]
      nlinarith [mul_nonneg (sub_nonneg.2 s2) (sq_nonneg x),
        mul_nonneg (sub_nonneg.2 s2) (sq_nonneg y),
        mul_nonneg (sub_nonneg.2 s4) (sq_nonneg z)]
    exact mul_le_mul (mul_le_mul a1 a2 (φ₂_nonneg _) (φ₁_nonneg _)) (hρmono a3)
      (zero_le_one.trans (hρ1 _)) (mul_nonneg (φ₁_nonneg _) (φ₂_nonneg _))

end Singular

section Smooth

variable (n : ℕ)

noncomputable def XJ (p : Jet n) : Jet n := (0, p.2.1, p.2.2)

theorem contactJ : IsContactField (αJ n) (XJ n) := by
  let π (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let L : Jet n →L[ℝ] (Jet n →L[ℝ] ℝ) :=
    ∑ i, (((π i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).smulRight
        ((π i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
  let M : Jet n →L[ℝ] Jet n := (0 : Jet n →L[ℝ] (Fin n → ℝ)).prod
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
  have hM : XJ n = M := by
    funext p
    simp [M, XJ]
  have hα : ∀ p, HasFDerivAt (αJ n) (-L) p := by
    intro p
    have h := (L.hasFDerivAt (x := p)).const_sub
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    ext v <;> simp [αJ, L, π]
  refine ⟨?_, fun _ => 1, ?_⟩
  · rw [hM]
    exact M.contDiff
  · intro p v
    unfold lieForm
    rw [(hα p).fderiv, hM, M.fderiv]
    simp [L, M, αJ, π]
    ring

theorem smooth (r : ℝ) (hr : 0 < r) : HasSmoothConvexBoundary (αJ n) (tube n r) := by
  let Φ : Jet n → ℝ := fun p => (p.2.2 ^ 2 + ∑ i, p.2.1 i ^ 2) / r
  have hΦs : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ (fun p : Jet n => p.2.2 ^ 2) := by fun_prop
    have h2 : ContDiff ℝ ∞ (fun p : Jet n => ∑ i, p.2.1 i ^ 2) := by
      apply ContDiff.sum
      intro i _
      have : ContDiff ℝ ∞ (fun p : Jet n => p.2.1 i) :=
        (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
      exact this.pow 2
    exact (h1.add h2).div_const r
  have hU : tube n r = {p | Φ p < 1} := by
    ext p
    change _ < r ↔ _ / r < 1
    rw [div_lt_one hr]
  have hder : ∀ p, Φ p = 1 → 0 < fderiv ℝ Φ p (XJ n p) := by
    intro p hp
    have hline : HasDerivAt (fun t : ℝ => p + t • XJ n p) (XJ n p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (XJ n p)).const_add p
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ p) (p + (0 : ℝ) • XJ n p) := by
      rw [zero_smul, add_zero]
      exact (hΦs.differentiable (by simp) p).hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hline
    have h3 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * Φ p) (2 * Φ p) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (Φ p)
      refine this.congr_deriv ?_
      simp
    have h4 : (Φ ∘ fun t : ℝ => p + t • XJ n p) = fun t : ℝ => (1 + t) ^ 2 * Φ p := by
      funext t
      simp only [Function.comp, Φ, XJ, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : ∑ i, (p.2.1 i + t * p.2.1 i) ^ 2 = (1 + t) ^ 2 * ∑ i, p.2.1 i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      ring
    rw [h4] at h2
    rw [h2.unique h3, hp]
    norm_num
  have hfr := frontier_eq Φ hΦs.continuous (XJ n) hder
  rw [hU]
  refine ⟨XJ n, Φ, contactJ n, hΦs, rfl, hfr, ?_⟩
  intro p hp
  rw [hfr] at hp
  exact hder p hp

theorem torus (W : Set (Jet n)) (hW : IsOpen W) (h0 : ∀ x, ((x, 0, 0) : Jet n) ∈ W)
    (hper : ∀ (k : Fin n → ℤ) (p : Jet n), p ∈ W → (p.1 + (fun i => (k i : ℝ)), p.2) ∈ W) :
    ∃ r : ℝ, 0 < r ∧ tube n r ⊆ W := by
  let K : Set (Jet n) := (fun x : Fin n → ℝ => ((x, 0, 0) : Jet n)) '' (Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKW : K ⊆ W := by
    rintro _ ⟨x, _, rfl⟩
    exact h0 x
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨δ ^ 2, by positivity, ?_⟩
  rintro ⟨x, y, z⟩ hp
  have hp' : z ^ 2 + ∑ i, y i ^ 2 < δ ^ 2 := hp
  have hsum : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : |z| < δ := abs_lt_of_sq_lt_sq (by linarith) hδ.le
  have hy : ‖y‖ < δ := by
    rw [pi_norm_lt_iff hδ]
    intro i
    have : y i ^ 2 ≤ ∑ i, y i ^ 2 :=
      Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg z]) hδ.le
  have hmem : ((fun i => Int.fract (x i), y, z) : Jet n) ∈ W := by
    apply hsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(fun i => Int.fract (x i), 0, 0), ⟨fun i => Int.fract (x i), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · intro i
      exact Int.fract_nonneg _
    · intro i
      exact (Int.fract_lt_one _).le
    · rw [Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self, dist_zero_right, Real.norm_eq_abs]
      exact max_lt hδ (max_lt hy hz)
  have := hper (fun i => ⌊x i⌋) _ hmem
  have hx : (fun i => Int.fract (x i)) + (fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by
    funext i
    exact Int.fract_add_floor (x i)
  rw [hx] at this
  exact this

end Smooth

end OMA.P_mo_249388

theorem OMA.solution : type_of% @OMA.S_mo_249388.main :=
  ⟨OMA.P_mo_249388.singular, OMA.P_mo_249388.smooth, OMA.P_mo_249388.torus⟩
