import OMAStatements.S_mo_14755
import Mathlib

open OMA.S_mo_14755 Filter Topology
open scoped Manifold ContDiff

lemma smooth_part {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (D : SmoothDivisor (M := M) I ι) (m n : ℤ)
    (hmn : Even (m - n)) : D.PowersIso m n := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (s := (Set.univ : Set M)) isClosed_univ
    D.U D.isOpen_U (fun x _ => Set.mem_iUnion.2 (D.cover x))
  let L : ι → M → ℝ := fun i x => ∑ᶠ k, ρ k x • Real.log (D.g i k x)
  have hL : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (L i) (D.U i) := by
    intro i x hx
    refine ContMDiffAt.contMDiffWithinAt (ρ.contMDiffAt_finsum fun k hk => ?_)
    have hxk : x ∈ D.U i ∩ D.U k := ⟨hx, hρ k hk⟩
    have hg := (D.smooth_g i k).contMDiffAt (((D.isOpen_U i).inter (D.isOpen_U k)).mem_nhds hxk)
    exact (Real.contDiffAt_log.2 (D.g_ne i k x hxk)).contMDiffAt.comp x hg
  have hLij : ∀ i j, ∀ x ∈ D.U i ∩ D.U j, L i x = Real.log (D.g i j x) + L j x := by
    intro i j x hx
    have h1 : ∑ᶠ k, ρ k x = 1 := ρ.sum_eq_one (Set.mem_univ x)
    have hfin : (Function.support fun k => ρ k x).Finite := ρ.locallyFinite.point_finite x
    have e : Real.log (D.g i j x) = ∑ᶠ k, ρ k x • Real.log (D.g i j x) := by
      rw [← finsum_smul, h1, one_smul]
    rw [e]
    simp only [L]
    rw [← finsum_add_distrib]
    · refine finsum_congr fun k => ?_
      by_cases hk : ρ k x = 0
      · simp [hk]
      · have hxk : x ∈ D.U k := hρ k (subset_tsupport _ hk)
        rw [← D.cocycle i j k x ⟨hx, hxk⟩, Real.log_mul (D.g_ne i j x hx) (D.g_ne j k x ⟨hx.2, hxk⟩),
          smul_add]
    · exact hfin.subset fun k hk h0 => hk (by simp [h0])
    · exact hfin.subset fun k hk h0 => hk (by simp [h0])
  refine ⟨fun i x => Real.exp ((m - n : ℤ) * L i x), fun i => ?_, fun i x _ => (Real.exp_pos _).ne', ?_⟩
  · have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => Real.exp ((m - n : ℤ) * t)) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff
    exact this.comp_contMDiffOn (hL i)
  · intro i j x hx
    have hg := D.g_ne i j x hx
    show Real.exp _ * _ = _ * Real.exp _
    rw [hLij i j x hx, mul_add, Real.exp_add]
    have : Real.exp ((m - n : ℤ) * Real.log (D.g i j x)) = D.g i j x ^ (m - n) := by
      rw [← Real.log_abs, mul_comm, Real.exp_mul, Real.exp_log (abs_pos.2 hg), Real.rpow_intCast,
        hmn.zpow_abs]
    rw [this, zpow_sub₀ hg]
    field_simp

lemma same_sign {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ x, h x ≠ 0) (a b : ℝ) : 0 < h a * h b := by
  by_contra hcon
  have hle : h a * h b ≤ 0 := not_lt.1 hcon
  have : (0 : ℝ) ∈ Set.range h := by
    rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨b, h2⟩ ⟨a, h1⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨a, h1⟩ ⟨b, h2⟩
  obtain ⟨x, hx⟩ := this
  exact hn x hx

lemma real_part (m n : ℤ) : RealPointPowersIso m n ↔ Even (m - n) := by
  constructor
  · rintro ⟨h₀, h₁, c₀, c₁, n₀, n₁, h⟩
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have e1 := h 1 one_ne_zero
    have e2 := h (-1) (by norm_num)
    simp only [one_zpow, mul_one, one_mul, inv_one] at e1
    have hq : ((-1 : ℝ)⁻¹) = -1 := by norm_num
    rw [hq] at e2
    have p0 := same_sign c₀.continuous n₀ 1 (-1)
    have p1 := same_sign c₁.continuous n₁ 1 (-1)
    have e3 : ((-1 : ℝ)) ^ m = - (-1) ^ n := by
      have : m = (m - n) + n := by ring
      rw [this, zpow_add₀ (by norm_num), hodd.neg_one_zpow]; ring
    rw [e3] at e2
    have hz : ((-1 : ℝ)) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    have e4 : h₀ (-1) = - h₁ (-1) := by
      apply mul_right_cancel₀ hz
      linarith
    rw [e1, e4] at p0
    linarith
  · rintro ⟨k, hk⟩
    have pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
    have cd : ∀ k : ℤ, ContDiff ℝ ∞ (fun x : ℝ => (1 + x ^ 2) ^ k) := by
      intro k
      have hb : ContDiff ℝ ∞ (fun x : ℝ => 1 + x ^ 2) := by fun_prop
      cases k with
      | ofNat k => simpa using hb.pow k
      | negSucc k =>
        simp only [zpow_negSucc]
        exact (hb.pow _).inv fun x => (pow_pos (pos x) _).ne'
    refine ⟨fun x => (1 + x ^ 2) ^ k, fun x => (1 + x ^ 2) ^ k, cd k, cd k,
      fun x => (zpow_pos (pos x) k).ne', fun x => (zpow_pos (pos x) k).ne', fun x hx => ?_⟩
    have e : (1 + x ^ 2 : ℝ) = x ^ 2 * (1 + x⁻¹ ^ 2) := by field_simp; ring
    have hm : m = 2 * k + n := by omega
    show (1 + x ^ 2) ^ k * x ^ n = x ^ m * (1 + x⁻¹ ^ 2) ^ k
    rw [e, mul_zpow, hm, zpow_add₀ hx, zpow_mul]
    norm_cast
    ring

lemma no_pos {h₀ h₁ : ℂ → ℂ} (d₀ : Differentiable ℂ h₀) (d₁ : Differentiable ℂ h₁) (n₀ : ∀ z, h₀ z ≠ 0)
    (d : ℕ) (hd : d ≠ 0) (h : ∀ z : ℂ, z ≠ 0 → h₀ z * z ^ d = h₁ z⁻¹) : False := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have ht : Tendsto h₀ (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => h₁ z⁻¹ * (z⁻¹) ^ d) (cocompact ℂ) (𝓝 (h₁ 0 * 0 ^ d)) :=
      ((d₁.continuous.tendsto 0).comp hinv).mul (hinv.pow d)
    rw [zero_pow hd, mul_zero] at h1
    refine h1.congr' ?_
    have : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      exact (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [this] with z hz
    rw [← h z hz, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  exact n₀ 0 (d₀.apply_eq_of_tendsto_cocompact 0 ht)

lemma complex_part (m n : ℤ) : ComplexPointPowersIso m n ↔ m = n := by
  constructor
  · rintro ⟨h₀, h₁, d₀, d₁, n₀, n₁, h⟩
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
      refine no_pos d₀ d₁ n₀ d (by omega) fun z hz => ?_
      have e := h z hz
      have : n = m + d := by omega
      rw [this, zpow_add₀ hz, zpow_natCast] at e
      have hz' : z ^ m ≠ 0 := zpow_ne_zero _ hz
      apply mul_left_cancel₀ hz'
      linear_combination e
    · exact heq
    · exfalso
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hgt.le)
      refine no_pos (h₀ := fun z => (h₀ z)⁻¹) (h₁ := fun z => (h₁ z)⁻¹) (d₀.inv n₀) (d₁.inv n₁)
        (fun z => inv_ne_zero (n₀ z)) d (by omega) fun z hz => ?_
      have e := h z hz
      have : m = n + d := by omega
      rw [this, zpow_add₀ hz, zpow_natCast] at e
      have hz' : z ^ n ≠ 0 := zpow_ne_zero _ hz
      have e2 : h₀ z = z ^ d * h₁ z⁻¹ := by
        apply mul_right_cancel₀ hz'
        linear_combination e
      have := n₁ z⁻¹
      have hzd : z ^ d ≠ 0 := pow_ne_zero _ hz
      show (h₀ z)⁻¹ * z ^ d = (h₁ z⁻¹)⁻¹
      rw [e2]
      field_simp
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => 1, differentiable_const _, differentiable_const _, fun _ => one_ne_zero,
      fun _ => one_ne_zero, fun z _ => by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_14755.main :=
  ⟨fun _ _ _ _ _ _ _ _ I _ _ _ _ _ D m n h => smooth_part I D m n h, real_part, complex_part⟩
