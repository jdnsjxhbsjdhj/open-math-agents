import OMAStatements.S_mo_343510

/-!
# Disproof of MO 343510 (Atkinson-Mingo theorem for σ-unital C*-algebras)

We disprove the inclusion `F_A ⊆ F'_A` for `σ`-unital complex C*-algebras `A` using the
commutative separable `σ`-unital C*-algebra `A = C₀(ℂ, ℂ)`. Identifying the standard Hilbert
`A`-module `H_A` isometrically with `C₀(ℂ, ℓ²(ℕ, ℂ))`, consider the diagonal bounded
(adjointable) operator `F ∈ B(H_A)` multiplying coordinate `0` by `z / √(1 + ‖z‖²)` and fixing
all coordinates `n + 1`. Its adjoint `G = F*` multiplies coordinate `0` by `conj z / √(1 + ‖z‖²)`
and fixes `n + 1`, so `F G - I = G F - I = -θ_{ξ, ξ} ∈ K(H_A)` where `ξ₀(z) = (1 + ‖z‖²)^{-1/2}`
belongs to `C₀(ℂ, ℂ)` and `ξ_{n+1} = 0`; thus `F ∈ F_A`.

However, no compact perturbation `T = F + K` (`K ∈ K(H_A)`) even has closed image in `H_A`
(so in particular `F ∉ F'_A`). Indeed, every `K ∈ K(H_A)` acts fiberwise via a norm-continuous
family `z ↦ K_z ∈ B(ℓ²)` vanishing at infinity and uniformly approximated on `ℂ` by its upper-left
`N × N` compressions `P_N K_z P_N`. If `im T` were closed, Banach's open mapping theorem combined
with localized bump functions would yield a uniform bound `‖v‖ ≤ C ‖T_z v‖` for all `z ∈ ℂ` and
`v ∈ (ker T_z)ᗮ`, making `{ z ∈ ℂ | ker T_z = ⊥ }` clopen in `ℂ` and nonempty (as `T_z` is bounded
below near infinity), hence all of `ℂ`. Choosing `N ≥ 1` with `sup_z ‖K_z - P_N K_z P_N‖ ≤ 1/(2C)`
and large `R ≥ 2` would then produce a continuous nonvanishing homotopy of `N × N` determinants on
`[0, 1] × [0, 2π]` from a constant loop to `(R / √(1 + R²)) e^{i θ}`, contradicting invariance of
the discrete `Complex.log` winding number.
-/

namespace MO343510Proof

open OMA.S_mo_343510 Filter Topology
open scoped BigOperators ZeroAtInfty ComplexConjugate ENNReal

/-! ## Section 1. The commutative σ-unital C*-algebra `A0 = C₀(ℂ, ℂ)` -/

abbrev A0 : Type := C₀(ℂ, ℂ)

@[simp]
lemma a0_sum_apply {ι : Type*} (t : Finset ι) (g : ι → A0) (z : ℂ) :
    (∑ i ∈ t, g i) z = ∑ i ∈ t, g i z := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert i u hi ih => simp [Finset.sum_insert hi, ih]

lemma tendsto_cocompact_of_eq_zero_outside {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (R : ℝ) (hR : ∀ z : ℂ, R < ‖z‖ → f z = 0) :
    Tendsto f (cocompact ℂ) (𝓝 0) := by
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  refine Filter.mem_of_superset (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact ?_
  intro z hz
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  simp [hR z hz, hε]

noncomputable def mkA0OfCompact (f : ℂ → ℝ) (hf : Continuous f) (R : ℝ)
    (hR : ∀ z : ℂ, R < ‖z‖ → f z = 0) : A0 :=
  ⟨⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp hf⟩,
    tendsto_cocompact_of_eq_zero_outside R fun z hz => by simp [hR z hz]⟩

@[simp]
lemma mkA0OfCompact_apply (f : ℂ → ℝ) (hf : Continuous f) (R : ℝ)
    (hR : ∀ z : ℂ, R < ‖z‖ → f z = 0) (z : ℂ) :
    mkA0OfCompact f hf R hR z = (f z : ℂ) := rfl

lemma c0_norm_coe_le {E : Type*} [NormedAddCommGroup E] (f : C₀(ℂ, E)) (z : ℂ) :
    ‖f z‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f.toBCF z

lemma a0_norm_le_iff (a : A0) {c : ℝ} (hc : 0 ≤ c) :
    ‖a‖ ≤ c ↔ ∀ z : ℂ, ‖a z‖ ≤ c :=
  BoundedContinuousFunction.norm_le (f := a.toBCF) hc

noncomputable def cutoff (n : ℕ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖z‖))

lemma continuous_cutoff (n : ℕ) : Continuous (cutoff n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

lemma cutoff_nonneg (n : ℕ) (z : ℂ) : 0 ≤ cutoff n z := le_max_left _ _

lemma cutoff_le_one (n : ℕ) (z : ℂ) : cutoff n z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_one {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (n : ℝ)) : cutoff n z = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutoff_eq_zero {n : ℕ} {z : ℂ} (hz : (n : ℝ) + 1 < ‖z‖) : cutoff n z = 0 := by
  unfold cutoff
  rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

lemma cutoff_mono (n : ℕ) (z : ℂ) : cutoff n z ≤ cutoff (n + 1) z := by
  unfold cutoff
  push_cast
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

noncomputable def approxUnit (n : ℕ) : A0 :=
  mkA0OfCompact (cutoff n) (continuous_cutoff n) ((n : ℝ) + 1) (fun _ hz => cutoff_eq_zero hz)

theorem isSigmaUnital_A0 : IsSigmaUnital A0 := by
  refine ⟨approxUnit, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨mkA0OfCompact (fun z => Real.sqrt (cutoff n z))
      (Real.continuous_sqrt.comp (continuous_cutoff n)) ((n : ℝ) + 1)
      (fun z hz => by simp [cutoff_eq_zero hz]), ?_⟩
    ext z
    simp only [approxUnit, ZeroAtInftyContinuousMap.mul_apply,
      ZeroAtInftyContinuousMap.star_apply, mkA0OfCompact_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (cutoff_nonneg n z)]
  · intro n
    refine ⟨mkA0OfCompact (fun z => Real.sqrt (cutoff (n + 1) z - cutoff n z))
      (Real.continuous_sqrt.comp ((continuous_cutoff (n + 1)).sub (continuous_cutoff n)))
      (((n + 1 : ℕ) : ℝ) + 1)
      (fun z hz => by
        rw [cutoff_eq_zero hz, cutoff_eq_zero (by push_cast at hz; linarith), sub_self,
          Real.sqrt_zero]), ?_⟩
    ext z
    have hnn : 0 ≤ cutoff (n + 1) z - cutoff n z := sub_nonneg.mpr (cutoff_mono n z)
    simp only [approxUnit, ZeroAtInftyContinuousMap.sub_apply,
      ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
      mkA0OfCompact_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hnn, Complex.ofReal_sub]
  · intro n
    rw [a0_norm_le_iff _ zero_le_one]
    intro z
    simp only [approxUnit, mkA0OfCompact_apply, Complex.norm_real,
      Real.norm_of_nonneg (cutoff_nonneg n z)]
    exact cutoff_le_one n z
  · intro a
    have hL : Tendsto (fun n => approxUnit n * a) atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmem : { w : ℂ | ‖w‖ < ε / 2 } ∈ 𝓝 (0 : ℂ) := by
        simpa [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : ℂ) (half_pos hε)
      obtain ⟨K, hK, hKa⟩ := Filter.mem_cocompact.mp (zero_at_infty a hmem)
      obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      refine ⟨Nat.ceil (max 0 R), fun n hn => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((a0_norm_le_iff _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
      intro z
      simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.mul_apply,
        approxUnit, mkA0OfCompact_apply]
      by_cases hz : ‖z‖ ≤ (n : ℝ)
      · rw [cutoff_eq_one hz, Complex.ofReal_one, one_mul, sub_self, norm_zero]
        exact (half_pos hε).le
      · have hzR : R < ‖z‖ := by
          have h1 : R ≤ (Nat.ceil (max 0 R) : ℝ) :=
            (le_max_right 0 R).trans (Nat.le_ceil _)
          have h2 : (Nat.ceil (max 0 R) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hzK : z ∉ K := fun h => by
          have := Metric.mem_closedBall.mp (hKR h)
          rw [dist_zero_right] at this
          linarith
        have haz : ‖a z‖ < ε / 2 := hKa hzK
        have hsub : ((cutoff n z : ℂ) * a z) - a z = ((cutoff n z - 1 : ℝ) : ℂ) * a z := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |cutoff n z - 1| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [cutoff_nonneg n z], by linarith [cutoff_le_one n z]⟩
        exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans haz.le
    refine ⟨hL, hL.congr fun n => ?_⟩
    ext z
    simp [mul_comm]

/-! ## Section 2. Isometric equivalence `StdHilbertMod A0 ≃ C₀(ℂ, ℓ²(ℕ, ℂ))` -/

abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2
abbrev E0 : Type := C₀(ℂ, L2)

lemma e0_norm_le_iff (f : E0) {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ z : ℂ, ‖f z‖ ≤ c :=
  BoundedContinuousFunction.norm_le (f := f.toBCF) hc

lemma l2_hasSum_norm_sq (v : L2) : HasSum (fun n : ℕ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) v
  have hr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hr] at h
  simpa only [Real.rpow_two] using h

lemma l2_hasSum_inner (u v : L2) : HasSum (fun n : ℕ => star (u n) * v n) (inner ℂ u v) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) u v
  exact h.congr_fun fun n => by simp [RCLike.inner_apply, mul_comm]

lemma l2_norm_apply_le (v : L2) (n : ℕ) : ‖v n‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v n

noncomputable def l2SingleCLM (n : ℕ) : ℂ →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun c => lp.single 2 n c
      map_add' := fun a b => by ext k; simp [lp.single_apply, Pi.single_apply]
      map_smul' := fun r a => by ext k; simp [lp.single_apply, Pi.single_apply] }
    1 (fun c => by simp [lp.norm_single])

@[simp]
lemma l2SingleCLM_apply (n : ℕ) (c : ℂ) : l2SingleCLM n c = lp.single 2 n c := rfl

noncomputable def l2ProjCLM (n : ℕ) : L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => v n
      map_add' := fun u v => rfl
      map_smul' := fun r v => rfl }
    1 (fun v => by change ‖v n‖ ≤ 1 * ‖v‖; rw [one_mul]; exact l2_norm_apply_le v n)

@[simp]
lemma l2ProjCLM_apply (n : ℕ) (v : L2) : l2ProjCLM n v = v n := rfl

lemma star_mul_self_complex (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Uniform convergence on `ℂ` of an antitone sequence of nonnegative continuous functions
bounded by a function vanishing at infinity and tending to `0` pointwise (Dini on `C₀(ℂ)`). -/
lemma uniform_tendsto_zero_of_antitone (g : ℕ → ℂ → ℝ)
    (hcont : ∀ N, Continuous (g N))
    (hnn : ∀ N z, 0 ≤ g N z)
    (hanti : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ z, g M z ≤ g N z)
    (hpt : ∀ z, Tendsto (fun N => g N z) atTop (𝓝 0))
    (hvan : ∀ δ : ℝ, 0 < δ → ∃ K : Set ℂ, IsCompact K ∧ ∀ z, z ∉ K → g 0 z < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℂ, g N z ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, hKout⟩ := hvan ε hε
  have hopen : ∀ z ∈ K, ∃ N : ℕ, g N z < ε := by
    intro z _
    have := (Metric.tendsto_atTop.mp (hpt z)) ε hε
    obtain ⟨N, hN⟩ := this
    refine ⟨N, ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn N z)] at h1
    exact h1
  choose Nz hNz using fun z : K => hopen z.1 z.2
  have hU : ∀ x : K, IsOpen { w : ℂ | g (Nz x) w < ε } :=
    fun x => isOpen_lt (hcont (Nz x)) continuous_const
  have hcov : K ⊆ ⋃ x : K, { w : ℂ | g (Nz x) w < ε } :=
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hNz ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ hU hcov
  refine ⟨F.sup Nz, fun N hN z => ?_⟩
  by_cases hz : z ∈ K
  · obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF hz)
    exact (hanti ((Finset.le_sup hxF).trans hN) z).trans (le_of_lt hzx)
  · exact (hanti (Nat.zero_le N) z).trans (le_of_lt (hKout z hz))

noncomputable def coordA0 (f : E0) (n : ℕ) : A0 :=
  ⟨⟨fun z => (f z) n,
    continuous_iff_continuousAt.mpr fun z =>
      Metric.continuousAt_iff.mpr fun ε hε => by
        obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
        refine ⟨δ, hδ, fun {w} hw => lt_of_le_of_lt ?_ (h hw)⟩
        simpa [dist_eq_norm] using l2_norm_apply_le (f w - f z) n⟩,
    by
      rw [Metric.nhds_basis_ball.tendsto_right_iff]
      intro ε hε
      have hmem := zero_at_infty f (Metric.ball_mem_nhds (0 : L2) hε)
      refine Filter.mem_of_superset hmem fun z hz => ?_
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz ⊢
      exact lt_of_le_of_lt (l2_norm_apply_le (f z) n) hz⟩

noncomputable def normSqA0 (f : E0) : A0 :=
  ⟨⟨fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_norm.comp f.continuous).pow 2)⟩,
    by
      have h1 : Tendsto (fun z : ℂ => ‖f z‖) (cocompact ℂ) (𝓝 0) := by
        exact ((norm_zero (E := L2)) ▸ (continuous_norm.tendsto (0 : L2)).comp (zero_at_infty f))
      have h2 : Tendsto (fun z : ℂ => ‖f z‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
        simpa using h1.pow 2
      exact ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h2).congr fun _ => by simp⟩

lemma tendsto_partial_sq_fromE0 (f : E0) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, star (coordA0 f n) * coordA0 f n)
      atTop (𝓝 (normSqA0 f)) := by
  let g : ℕ → ℂ → ℝ := fun N z => ‖f z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(f z) n‖ ^ 2
  have hcont : ∀ N, Continuous (g N) := fun N =>
    ((continuous_norm.comp f.continuous).pow 2).sub
      (continuous_finsetSum _ fun n _ =>
        (continuous_norm.comp (coordA0 f n).continuous).pow 2)
  have hnn : ∀ N z, 0 ≤ g N z := fun N z =>
    sub_nonneg.mpr
      (Summable.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _) (l2_hasSum_norm_sq (f z)).summable |>.trans (l2_hasSum_norm_sq (f z)).tsum_eq.le)
  have hanti : ∀ ⦃N M : ℕ⦄, N ≤ M → ∀ z, g M z ≤ g N z := fun N M hNM z =>
    sub_le_sub_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ => sq_nonneg _) _
  have hpt : ∀ z, Tendsto (fun N => g N z) atTop (𝓝 0) := fun z => by
    have := (tendsto_const_nhds (x := ‖f z‖ ^ 2)).sub (l2_hasSum_norm_sq (f z)).tendsto_sum_nat
    rw [sub_self] at this
    exact this
  have hvan : ∀ δ : ℝ, 0 < δ → ∃ K : Set ℂ, IsCompact K ∧ ∀ z, z ∉ K → g 0 z < δ := by
    intro δ hδ
    have hmem := zero_at_infty f (Metric.ball_mem_nhds (0 : L2) (Real.sqrt_pos.mpr hδ))
    obtain ⟨K, hK, hKf⟩ := Filter.mem_cocompact.mp hmem
    refine ⟨K, hK, fun z hz => ?_⟩
    have hfz : ‖f z‖ < Real.sqrt δ := by
      simpa [Metric.mem_ball, dist_zero_right] using hKf hz
    simp only [g, Finset.range_zero, Finset.sum_empty, sub_zero]
    calc ‖f z‖ ^ 2 < (Real.sqrt δ) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (f z), Real.sqrt_pos.mpr hδ]) hfz
      _ = δ := Real.sq_sqrt hδ.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := uniform_tendsto_zero_of_antitone g hcont hnn hanti hpt hvan (ε / 2)
    (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((a0_norm_le_iff _ (half_pos hε).le).mpr fun z => ?_) (half_lt_self hε)
  have hval : ((∑ n ∈ Finset.range N, star (coordA0 f n) * coordA0 f n) - normSqA0 f) z =
      -((g N z : ℝ) : ℂ) := by
    simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
      ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply, coordA0,
      ZeroAtInftyContinuousMap.coe_mk, star_mul_self_complex,
      normSqA0, g, Complex.ofReal_sub, Complex.ofReal_sum]
    ring
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hnn N z)]
  exact hN₀ N hN z

noncomputable def fromE0 (f : E0) : StdHilbertMod A0 :=
  ⟨coordA0 f, normSqA0 f, tendsto_partial_sq_fromE0 f⟩

lemma eval_tendsto (a : ℕ → A0) (s : A0) (h : Tendsto a atTop (𝓝 s)) (z : ℂ) :
    Tendsto (fun N => a N z) atTop (𝓝 (s z)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun N hN => lt_of_le_of_lt ?_ (hN₀ N hN)⟩
  simpa [dist_eq_norm] using c0_norm_coe_le (a N - s) z

lemma memℓp_of_std (x : StdHilbertMod A0) (z : ℂ) :
    Memℓp (fun n => x.1 n z) 2 := by
  obtain ⟨s, hs⟩ := x.2
  have hev := eval_tendsto _ _ hs z
  have hre : Tendsto (fun N => ∑ n ∈ Finset.range N, ‖x.1 n z‖ ^ 2) atTop (𝓝 (s z).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hev
    refine h1.congr fun N => ?_
    simp only [Function.comp_apply, a0_sum_apply, ZeroAtInftyContinuousMap.mul_apply,
      ZeroAtInftyContinuousMap.star_apply, star_mul_self_complex, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have hsum : Summable (fun n => ‖x.1 n z‖ ^ 2) :=
    summable_of_sum_range_le (fun n => sq_nonneg _) fun N =>
      ge_of_tendsto hre (Filter.eventually_atTop.mpr ⟨N, fun M hM =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun _ _ _ => sq_nonneg _⟩)
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa using hsum

noncomputable def toE0Fun (x : StdHilbertMod A0) (z : ℂ) : L2 :=
  ⟨fun n => x.1 n z, memℓp_of_std x z⟩

lemma toE0Fun_norm_sq_eq (x : StdHilbertMod A0) {s : A0}
    (hs : Tendsto (fun N => ∑ n ∈ Finset.range N, star (x.1 n) * x.1 n) atTop (𝓝 s))
    (z : ℂ) :
    (((‖toE0Fun x z‖ ^ 2 : ℝ) : ℂ)) = s z := by
  have hev := eval_tendsto _ _ hs z
  have h1 : Tendsto (fun N => (((∑ n ∈ Finset.range N, ‖x.1 n z‖ ^ 2 : ℝ)) : ℂ))
      atTop (𝓝 (s z)) := hev.congr fun N => by
    simp only [a0_sum_apply, ZeroAtInftyContinuousMap.mul_apply,
      ZeroAtInftyContinuousMap.star_apply, star_mul_self_complex, Complex.ofReal_sum]
  have h2 : Tendsto (fun N => (((∑ n ∈ Finset.range N, ‖x.1 n z‖ ^ 2 : ℝ)) : ℂ))
      atTop (𝓝 (((‖toE0Fun x z‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (l2_hasSum_norm_sq (toE0Fun x z)).tendsto_sum_nat
  exact tendsto_nhds_unique h2 h1

noncomputable def truncL2 (N : ℕ) (v : L2) : L2 :=
  ∑ n ∈ Finset.range N, lp.single 2 n (v n)

lemma truncL2_apply (N : ℕ) (v : L2) (k : ℕ) :
    truncL2 N v k = if k < N then v k else 0 := by
  unfold truncL2
  have : (∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ => ℂ) 2 n (v n)) k =
      ∑ n ∈ Finset.range N, (lp.single (E := fun _ : ℕ => ℂ) 2 n (v n)) k :=
    map_sum (l2ProjCLM k)
      (fun n => lp.single (E := fun _ : ℕ => ℂ) 2 n (v n)) (Finset.range N)
  rw [this]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hk : k < N
  · rw [if_pos hk, Finset.sum_eq_single k (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun b hb => if_neg (fun h : k = b => hk (h.symm ▸ Finset.mem_range.mp hb))

lemma norm_sub_truncL2_sq (N : ℕ) (v : L2) :
    ‖v - truncL2 N v‖ ^ 2 = ‖v‖ ^ 2 - ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
  have h1 := l2_hasSum_norm_sq v
  have h2 := l2_hasSum_norm_sq (v - truncL2 N v)
  have h3 : HasSum (fun n : ℕ => if n < N then ‖v n‖ ^ 2 else 0)
      (∑ n ∈ Finset.range N, ‖v n‖ ^ 2) := by
    have hh := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (f := fun n : ℕ => if n < N then ‖v n‖ ^ 2 else 0)
      (s := Finset.range N) (fun b hb => if_neg (fun h => hb (Finset.mem_range.mpr h)))
    rwa [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))] at hh
  have hsum : ∀ n : ℕ, ‖(v - truncL2 N v) n‖ ^ 2 +
      (if n < N then ‖v n‖ ^ 2 else 0) = ‖v n‖ ^ 2 := by
    intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, truncL2_apply]
    split_ifs <;> simp
  have hadd := (h2.add h3)
  simp only [hsum] at hadd
  linarith [hadd.unique h1]

noncomputable def toE0 (x : StdHilbertMod A0) : E0 := by
  refine ⟨⟨toE0Fun x, ?_⟩, ?_⟩
  · have ⟨s, hs⟩ := x.2
    have hcontN : ∀ N : ℕ, Continuous (fun z : ℂ => truncL2 N (toE0Fun x z)) := fun N => by
      refine continuous_finsetSum _ fun n _ => ?_
      have hlip : Continuous (lp.single (E := fun _ : ℕ => ℂ) 2 n) :=
        (l2SingleCLM n).continuous
      exact hlip.comp (x.1 n).continuous
    have hunif : TendstoUniformly (fun N z => truncL2 N (toE0Fun x z)) (toE0Fun x) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs (ε ^ 2) (sq_pos_of_pos hε)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN z => ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖toE0Fun x z - truncL2 N (toE0Fun x z)‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_truncL2_sq]
        have hdiff : (((‖toE0Fun x z‖ ^ 2 -
            ∑ n ∈ Finset.range N, ‖(toE0Fun x z) n‖ ^ 2 : ℝ)) : ℂ) =
            (s - ∑ n ∈ Finset.range N, star (x.1 n) * x.1 n) z := by
          simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
            ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
            star_mul_self_complex, ← toE0Fun_norm_sq_eq x hs z, toE0Fun,
            Complex.ofReal_sub, Complex.ofReal_sum]
        have hnn : 0 ≤ ‖toE0Fun x z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0Fun x z) n‖ ^ 2 := by
          rw [← norm_sub_truncL2_sq]; exact sq_nonneg _
        have hle : ‖toE0Fun x z - truncL2 N (toE0Fun x z)‖ ^ 2 ≤
            ‖s - ∑ n ∈ Finset.range N, star (x.1 n) * x.1 n‖ := by
          rw [norm_sub_truncL2_sq]
          have := c0_norm_coe_le
            (s - ∑ n ∈ Finset.range N, star (x.1 n) * x.1 n) z
          rw [← hdiff, Complex.norm_real, Real.norm_of_nonneg hnn] at this
          exact this
        have hlt := hN₀ N hN
        rw [dist_comm, dist_eq_norm] at hlt
        rw [norm_sub_truncL2_sq] at hle; exact lt_of_le_of_lt hle hlt
      by_contra hge; nlinarith [norm_nonneg (toE0Fun x z - truncL2 N (toE0Fun x z))]
    exact hunif.continuous (Filter.Eventually.of_forall hcontN).frequently
  · have ⟨s, hs⟩ := x.2
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hmem := zero_at_infty s (Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hε))
    refine Filter.mem_of_superset hmem fun z hz => ?_
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [← toE0Fun_norm_sq_eq x hs z, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)] at hz
    change ‖toE0Fun x z‖ < ε; by_contra hge; nlinarith [norm_nonneg (toE0Fun x z)]

@[simp]
lemma toE0_apply (x : StdHilbertMod A0) (z : ℂ) (n : ℕ) :
    (toE0 x z) n = x.1 n z := rfl

@[simp]
lemma toE0_fromE0 (f : E0) : toE0 (fromE0 f) = f := by
  ext z n; rfl

@[simp]
lemma fromE0_toE0 (x : StdHilbertMod A0) : fromE0 (toE0 x) = x := by
  apply Subtype.ext; ext n z; rfl

@[simp]
lemma toE0_hZero : toE0 (hZero : StdHilbertMod A0) = 0 := by
  ext z n; rfl

noncomputable def innerA0 (f g : E0) : A0 :=
  ⟨⟨fun z => inner ℂ (f z) (g z), (@continuous_inner ℂ L2 _ _).comp (f.continuous.prodMk g.continuous)⟩,
    by
      rw [Metric.nhds_basis_ball.tendsto_right_iff]
      intro ε hε
      have hmem := zero_at_infty f
        (Metric.ball_mem_nhds (0 : L2) (div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg g)
          zero_lt_one)))
      refine Filter.mem_of_superset hmem fun z hz => ?_
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz ⊢
      calc ‖inner ℂ (f z) (g z)‖ ≤ ‖f z‖ * ‖g z‖ := norm_inner_le_norm _ _
        _ ≤ ‖f z‖ * (‖g‖ + 1) := mul_le_mul_of_nonneg_left
            ((c0_norm_coe_le g z).trans (by linarith)) (norm_nonneg _)
        _ < (ε / (‖g‖ + 1)) * (‖g‖ + 1) :=
            mul_lt_mul_of_pos_right hz (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)⟩

lemma hInner_eq_innerA0 (x y : StdHilbertMod A0) :
    hInner x y = innerA0 (toE0 x) (toE0 y) := by
  suffices h : Tendsto (fun N => ∑ n ∈ Finset.range N, star (x.1 n) * y.1 n)
      atTop (𝓝 (innerA0 (toE0 x) (toE0 y))) from h.limUnder_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htx := tendsto_partial_sq_fromE0 (toE0 x)
  have hty := tendsto_partial_sq_fromE0 (toE0 y)
  obtain ⟨Nx, hNx⟩ := Metric.tendsto_atTop.mp htx (ε / 2) (half_pos hε)
  obtain ⟨Ny, hNy⟩ := Metric.tendsto_atTop.mp hty (ε / 2) (half_pos hε)
  refine ⟨max Nx Ny, fun N hN => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((a0_norm_le_iff _ (half_pos hε).le).mpr fun z => ?_) (half_lt_self hε)
  have hdiff : ((∑ n ∈ Finset.range N, star (x.1 n) * y.1 n) - innerA0 (toE0 x) (toE0 y)) z =
      -inner ℂ (toE0 x z - truncL2 N (toE0 x z)) (toE0 y z - truncL2 N (toE0 y z)) := by
    have h1 := l2_hasSum_inner (toE0 x z) (toE0 y z)
    have h2 := l2_hasSum_inner (toE0 x z - truncL2 N (toE0 x z))
      (toE0 y z - truncL2 N (toE0 y z))
    have h3 : HasSum (fun n : ℕ => if n < N then star (x.1 n z) * y.1 n z else 0)
        (∑ n ∈ Finset.range N, star (x.1 n z) * y.1 n z) := by
      have hh := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
        (f := fun n : ℕ => if n < N then star (x.1 n z) * y.1 n z else 0)
        (s := Finset.range N) (fun b hb => if_neg (fun h => hb (Finset.mem_range.mpr h)))
      rwa [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))] at hh
    have hpt : ∀ n : ℕ,
        star ((toE0 x z - truncL2 N (toE0 x z)) n) * (toE0 y z - truncL2 N (toE0 y z)) n +
        (if n < N then star (x.1 n z) * y.1 n z else 0) =
        star ((toE0 x z) n) * (toE0 y z) n := by
      intro n
      simp only [lp.coeFn_sub, Pi.sub_apply, truncL2_apply, toE0_apply]
      split_ifs <;> simp
    have hadd := h2.add h3
    simp only [hpt] at hadd
    have heq := hadd.unique h1
    simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
      ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply, innerA0,
      ZeroAtInftyContinuousMap.coe_mk]
    change (∑ n ∈ Finset.range N, star (x.1 n z) * y.1 n z) - inner ℂ (toE0 x z) (toE0 y z) = _
    rw [← heq]; ring
  rw [hdiff, norm_neg]
  have hbx : ‖toE0 x z - truncL2 N (toE0 x z)‖ ^ 2 ≤ ε / 2 := by
    rw [norm_sub_truncL2_sq]
    have hle := c0_norm_coe_le
      ((∑ n ∈ Finset.range N, star (coordA0 (toE0 x) n) * coordA0 (toE0 x) n) -
        normSqA0 (toE0 x)) z
    have hnn : 0 ≤ ‖toE0 x z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 x z) n‖ ^ 2 := by
      rw [← norm_sub_truncL2_sq]; exact sq_nonneg _
    have hval : ‖((∑ n ∈ Finset.range N, star (coordA0 (toE0 x) n) * coordA0 (toE0 x) n) -
        normSqA0 (toE0 x)) z‖ = ‖toE0 x z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 x z) n‖ ^ 2 := by
      have : ((∑ n ∈ Finset.range N, star (coordA0 (toE0 x) n) * coordA0 (toE0 x) n) -
          normSqA0 (toE0 x)) z =
          -(((‖toE0 x z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 x z) n‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
          ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
          star_mul_self_complex, coordA0, normSqA0, ZeroAtInftyContinuousMap.coe_mk,
          Complex.ofReal_sub, Complex.ofReal_sum]; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hval] at hle
    have hlt := hNx N ((le_max_left _ _).trans hN)
    rw [dist_eq_norm] at hlt
    exact hle.trans hlt.le
  have hby : ‖toE0 y z - truncL2 N (toE0 y z)‖ ^ 2 ≤ ε / 2 := by
    rw [norm_sub_truncL2_sq]
    have hle := c0_norm_coe_le
      ((∑ n ∈ Finset.range N, star (coordA0 (toE0 y) n) * coordA0 (toE0 y) n) -
        normSqA0 (toE0 y)) z
    have hnn : 0 ≤ ‖toE0 y z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 y z) n‖ ^ 2 := by
      rw [← norm_sub_truncL2_sq]; exact sq_nonneg _
    have hval : ‖((∑ n ∈ Finset.range N, star (coordA0 (toE0 y) n) * coordA0 (toE0 y) n) -
        normSqA0 (toE0 y)) z‖ = ‖toE0 y z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 y z) n‖ ^ 2 := by
      have : ((∑ n ∈ Finset.range N, star (coordA0 (toE0 y) n) * coordA0 (toE0 y) n) -
          normSqA0 (toE0 y)) z =
          -(((‖toE0 y z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(toE0 y z) n‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
          ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
          star_mul_self_complex, coordA0, normSqA0, ZeroAtInftyContinuousMap.coe_mk,
          Complex.ofReal_sub, Complex.ofReal_sum]; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hval] at hle
    have hlt := hNy N ((le_max_right _ _).trans hN)
    rw [dist_eq_norm] at hlt
    exact hle.trans hlt.le
  calc ‖inner ℂ (toE0 x z - truncL2 N (toE0 x z)) (toE0 y z - truncL2 N (toE0 y z))‖
      ≤ ‖toE0 x z - truncL2 N (toE0 x z)‖ * ‖toE0 y z - truncL2 N (toE0 y z)‖ :=
        norm_inner_le_norm _ _
    _ ≤ Real.sqrt (ε / 2) * Real.sqrt (ε / 2) :=
        mul_le_mul (Real.le_sqrt_of_sq_le hbx) (Real.le_sqrt_of_sq_le hby)
          (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ε / 2 := Real.mul_self_sqrt (half_pos hε).le

lemma hInner_apply (x y : StdHilbertMod A0) (z : ℂ) :
    hInner x y z = inner ℂ (toE0 x z) (toE0 y z) := by
  rw [hInner_eq_innerA0]; rfl

lemma norm_normSqA0 (f : E0) : ‖normSqA0 f‖ = ‖f‖ ^ 2 := by
  apply le_antisymm
  · rw [a0_norm_le_iff _ (sq_nonneg ‖f‖)]
    intro z
    simp only [normSqA0, ZeroAtInftyContinuousMap.coe_mk,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (c0_norm_coe_le f z) 2
  · have hsqrt : ‖f‖ ≤ Real.sqrt ‖normSqA0 f‖ := by
      rw [e0_norm_le_iff _ (Real.sqrt_nonneg _)]
      intro z
      refine Real.le_sqrt_of_sq_le ?_
      have := c0_norm_coe_le (normSqA0 f) z
      simpa [normSqA0, Real.norm_of_nonneg (sq_nonneg _)] using this
    calc ‖f‖ ^ 2 ≤ (Real.sqrt ‖normSqA0 f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
      _ = ‖normSqA0 f‖ := Real.sq_sqrt (norm_nonneg _)

lemma hNorm_eq (x : StdHilbertMod A0) : hNorm x = ‖toE0 x‖ := by
  unfold hNorm
  have heq : hInner x x = normSqA0 (toE0 x) := by
    ext z
    simp [hInner_apply, normSqA0, inner_self_eq_norm_sq_to_K]
  rw [heq, norm_normSqA0, Real.sqrt_sq (norm_nonneg _)]

lemma hDist_eq (x y : StdHilbertMod A0) : hDist x y = ‖toE0 x - toE0 y‖ := by
  unfold hDist
  have ht : Tendsto (fun N => ∑ n ∈ Finset.range N,
      star (x.1 n - y.1 n) * (x.1 n - y.1 n)) atTop (𝓝 (normSqA0 (toE0 x - toE0 y))) := by
    refine (tendsto_partial_sq_fromE0 (toE0 x - toE0 y)).congr fun N => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    have : coordA0 (toE0 x - toE0 y) n = x.1 n - y.1 n := by ext z; rfl
    rw [this]
  rw [ht.limUnder_eq, norm_normSqA0, Real.sqrt_sq (norm_nonneg _)]

/-! ## Section 3. Localized bumps and fiberwise realization of compact operators -/

noncomputable def tentBump (z₀ : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  max 0 (1 - ‖z - z₀‖ / r)

lemma continuous_tentBump (z₀ : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (tentBump z₀ r) :=
  continuous_const.max
    (continuous_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const r))
  |> fun h => let _ := hr; h

lemma tentBump_nonneg (z₀ : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ tentBump z₀ r z := le_max_left _ _

lemma tentBump_le_one (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : tentBump z₀ r z ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (z - z₀)) hr.le])

@[simp]
lemma tentBump_self (z₀ : ℂ) (r : ℝ) : tentBump z₀ r z₀ = 1 := by
  simp [tentBump]

lemma tentBump_eq_zero_of_lt {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r < ‖z - z₀‖) :
    tentBump z₀ r z = 0 := by
  unfold tentBump
  have : 1 < ‖z - z₀‖ / r := (one_lt_div hr).mpr hz
  exact max_eq_left (by linarith)

noncomputable def bumpVec (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (v : L2) : E0 :=
  ⟨⟨fun z => (tentBump z₀ r z : ℂ) • v,
    (Complex.continuous_ofReal.comp (continuous_tentBump z₀ hr)).smul continuous_const⟩,
    tendsto_cocompact_of_eq_zero_outside (‖z₀‖ + r) fun z hz => by
      have : r < ‖z - z₀‖ := by
        have htri := norm_sub_norm_le z z₀
        linarith
      simp [tentBump_eq_zero_of_lt hr this]⟩

@[simp]
lemma bumpVec_apply (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (v : L2) (z : ℂ) :
    bumpVec z₀ hr v z = (tentBump z₀ r z : ℂ) • v := rfl

lemma bumpVec_norm_le (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (v : L2) :
    ‖bumpVec z₀ hr v‖ ≤ ‖v‖ := by
  rw [e0_norm_le_iff _ (norm_nonneg v)]
  intro z
  rw [bumpVec_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (tentBump_nonneg z₀ r z)]
  exact mul_le_of_le_one_left (norm_nonneg v) (tentBump_le_one z₀ hr z)

/-- Finite-coordinate orthogonal projection `P_N : L2 →L[ℂ] L2` keeping coordinates `< N`. -/
noncomputable def projN (N : ℕ) : L2 →L[ℂ] L2 :=
  ∑ n ∈ Finset.range N,
    (l2SingleCLM n).comp (l2ProjCLM n)

lemma projN_eq_truncL2 (N : ℕ) (v : L2) : projN N v = truncL2 N v := by
  simp [projN, truncL2]

lemma norm_projN_le (N : ℕ) (v : L2) : ‖projN N v‖ ≤ ‖v‖ := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg v) ?_
  have h1 := norm_sub_truncL2_sq N v
  have h2 : ‖projN N v‖ ^ 2 = ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
    have hs := l2_hasSum_norm_sq (projN N v)
    have ht : HasSum (fun n : ℕ => if n < N then ‖v n‖ ^ 2 else 0)
        (∑ n ∈ Finset.range N, ‖v n‖ ^ 2) := by
      have hh := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
        (f := fun n : ℕ => if n < N then ‖v n‖ ^ 2 else 0)
        (s := Finset.range N) (fun b hb => if_neg (fun h => hb (Finset.mem_range.mpr h)))
      rwa [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))] at hh
    have heq : (fun n : ℕ => ‖(projN N v) n‖ ^ 2) =
        (fun n : ℕ => if n < N then ‖v n‖ ^ 2 else 0) := by
      ext n; rw [projN_eq_truncL2, truncL2_apply]; split_ifs <;> simp
    rw [heq] at hs
    exact hs.unique ht
  linarith [sq_nonneg ‖v - truncL2 N v‖]

lemma opNorm_projN_le (N : ℕ) : ‖projN N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using norm_projN_le N v

/-- Rank-one operator `v ↦ ⟨y, v⟩ x` on `L2`. -/
noncomputable def rankOneL2 (x y : L2) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.smulRight (innerSL ℂ y) x)

@[simp]
lemma rankOneL2_apply (x y v : L2) : rankOneL2 x y v = inner ℂ y v • x := rfl

lemma norm_rankOneL2_le (x y : L2) : ‖rankOneL2 x y‖ ≤ ‖x‖ * ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun v => by
    rw [rankOneL2_apply, norm_smul]
    calc ‖inner ℂ y v‖ * ‖x‖ ≤ (‖y‖ * ‖v‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm y v) (norm_nonneg x)
      _ = ‖x‖ * ‖y‖ * ‖v‖ := by ring

lemma continuous_rankOneL2 : Continuous (fun p : L2 × L2 => rankOneL2 p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖x₀‖ + ‖y₀‖ + 2
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {p} hp => ?_⟩
  have hpx : ‖p.1 - x₀‖ < min 1 (ε / M) :=
    lt_of_le_of_lt (norm_fst_le (p - (x₀, y₀))) (by simpa [dist_eq_norm] using hp)
  have hpy : ‖p.2 - y₀‖ < min 1 (ε / M) :=
    lt_of_le_of_lt (norm_snd_le (p - (x₀, y₀))) (by simpa [dist_eq_norm] using hp)
  have hdecomp : rankOneL2 p.1 p.2 - rankOneL2 x₀ y₀ =
      rankOneL2 (p.1 - x₀) p.2 + rankOneL2 x₀ (p.2 - y₀) := by
    refine ContinuousLinearMap.ext fun v => by simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, rankOneL2_apply, inner_sub_left, smul_sub, sub_smul]; abel
  have hp2 : ‖p.2‖ ≤ ‖y₀‖ + 1 := by
    have := norm_sub_norm_le p.2 y₀
    linarith [lt_of_lt_of_le hpy (min_le_left _ _)]
  rw [dist_eq_norm, hdecomp]
  calc ‖rankOneL2 (p.1 - x₀) p.2 + rankOneL2 x₀ (p.2 - y₀)‖
      ≤ ‖rankOneL2 (p.1 - x₀) p.2‖ + ‖rankOneL2 x₀ (p.2 - y₀)‖ := norm_add_le _ _
    _ ≤ ‖p.1 - x₀‖ * ‖p.2‖ + ‖x₀‖ * ‖p.2 - y₀‖ :=
        add_le_add (norm_rankOneL2_le _ _) (norm_rankOneL2_le _ _)
    _ ≤ (ε / M) * (‖y₀‖ + 1) + ‖x₀‖ * (ε / M) :=
        add_le_add
          (mul_le_mul (le_of_lt (lt_of_lt_of_le hpx (min_le_right _ _))) hp2
            (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hpy (min_le_right _ _)))
            (norm_nonneg _))
    _ = (ε / M) * (‖x₀‖ + ‖y₀‖ + 1) := by ring
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

lemma projN_comp_rankOneL2_comp_projN (N : ℕ) (x y : L2) :
    (projN N).comp ((rankOneL2 x y).comp (projN N)) =
      rankOneL2 (projN N x) (projN N y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, rankOneL2_apply, map_smul]
  suffices h : inner ℂ y (projN N v) = inner ℂ (projN N y) v by rw [h]
  have h1 := l2_hasSum_inner y (projN N v)
  have h2 := l2_hasSum_inner (projN N y) v
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [projN_eq_truncL2, projN_eq_truncL2, truncL2_apply, truncL2_apply]
  by_cases hn : n < N
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn, star_zero, zero_mul, mul_zero]

lemma c0_projN_tail_uniform (f : E0) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℂ, ‖f z - projN N (f z)‖ ≤ η := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_partial_sq_fromE0 f)
    (η ^ 2) (sq_pos_of_pos hη)
  refine ⟨N₀, fun N hN z => ?_⟩
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hη.le ?_
  rw [projN_eq_truncL2, norm_sub_truncL2_sq]
  have hnn : 0 ≤ ‖f z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(f z) n‖ ^ 2 := by
    rw [← norm_sub_truncL2_sq]; exact sq_nonneg _
  have hle := c0_norm_coe_le
    ((∑ n ∈ Finset.range N, star (coordA0 f n) * coordA0 f n) - normSqA0 f) z
  have hval : ((∑ n ∈ Finset.range N, star (coordA0 f n) * coordA0 f n) - normSqA0 f) z =
      -(((‖f z‖ ^ 2 - ∑ n ∈ Finset.range N, ‖(f z) n‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [ZeroAtInftyContinuousMap.sub_apply, a0_sum_apply,
      ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply,
      star_mul_self_complex, coordA0, normSqA0, ZeroAtInftyContinuousMap.coe_mk,
      Complex.ofReal_sub, Complex.ofReal_sum]; ring
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn] at hle
  have hlt := hN₀ N hN
  rw [dist_eq_norm] at hlt
  exact hle.trans hlt.le

lemma continuous_clm_add {f g : ℂ → (L2 →L[ℂ] L2)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : ℂ => f z + g z) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuous_iff.mp hf z₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hg₂⟩ := Metric.continuous_iff.mp hg z₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
  have h1 := hf₁ z (lt_of_lt_of_le hz (min_le_left _ _))
  have h2 := hg₂ z (lt_of_lt_of_le hz (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hsub : (f z + g z) - (f z₀ + g z₀) = (f z - f z₀) + (g z - g z₀) := by abel
  rw [hsub]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

lemma continuous_rankOneL2_single (f g : E0) :
    Continuous (fun z : ℂ => rankOneL2 (f z) (g z)) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  let M : ℝ := ‖f z₀‖ + ‖g z₀‖ + 2
  have hM : 0 < M := by positivity
  let η : ℝ := min 1 (ε / (2 * M))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuous_iff.mp (map_continuous f) z₀ η hη
  obtain ⟨δ₂, hδ₂, hg₂⟩ := Metric.continuous_iff.mp (map_continuous g) z₀ η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
  have h1 := hf₁ z (lt_of_lt_of_le hz (min_le_left _ _))
  have h2 := hg₂ z (lt_of_lt_of_le hz (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  have hdec : rankOneL2 (f z) (g z) - rankOneL2 (f z₀) (g z₀) =
      rankOneL2 (f z - f z₀) (g z) + rankOneL2 (f z₀) (g z - g z₀) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      rankOneL2_apply, inner_sub_left, smul_sub, sub_smul]
    abel
  have hgz : ‖g z‖ ≤ ‖g z₀‖ + 1 := by
    have : ‖g z‖ ≤ ‖g z - g z₀‖ + ‖g z₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g z - g z₀) (g z₀)
    linarith [h2.le.trans (min_le_left 1 (ε / (2 * M)))]
  have hηle : η ≤ ε / (2 * M) := min_le_right _ _
  rw [hdec]
  calc ‖rankOneL2 (f z - f z₀) (g z) + rankOneL2 (f z₀) (g z - g z₀)‖
      ≤ ‖f z - f z₀‖ * ‖g z‖ + ‖f z₀‖ * ‖g z - g z₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_rankOneL2_le _ _) (norm_rankOneL2_le _ _))
    _ ≤ η * (‖g z₀‖ + 1) + η * ‖f z₀‖ :=
        add_le_add (mul_le_mul h1.le hgz (norm_nonneg _) hη.le)
          (by rw [mul_comm η]; exact mul_le_mul_of_nonneg_left h2.le (norm_nonneg _))
    _ = η * ((‖g z₀‖ + 1) + ‖f z₀‖) := by ring
    _ ≤ η * M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) hη.le
    _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right hηle hM.le
    _ = ε / 2 := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hM.ne']
    _ < ε := half_lt_self hε

lemma continuous_rankOneL2_sum {m : ℕ} (f g : Fin m → E0) :
    Continuous (fun z : ℂ => ∑ i : Fin m, rankOneL2 (f i z) (g i z)) := by
  suffices ∀ s : Finset (Fin m),
      Continuous (fun z : ℂ => ∑ i ∈ s, rankOneL2 (f i z) (g i z)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : ℂ => (0 : L2 →L[ℂ] L2)))
  | @insert a s has ih =>
    simpa only [Finset.sum_insert has] using
      continuous_clm_add (continuous_rankOneL2_single (f a) (g a)) ih

lemma rankOneL2_trunc_diff_le {N : ℕ} {u v : L2} {Mu Mv η : ℝ} (hη : 0 ≤ η)
    (hu : ‖u - projN N u‖ ≤ η) (hv : ‖v - projN N v‖ ≤ η)
    (huN : ‖projN N u‖ ≤ Mu) (hvN : ‖v‖ ≤ Mv) :
    ‖rankOneL2 u v - rankOneL2 (projN N u) (projN N v)‖ ≤ η * (Mu + Mv) := by
  have hdec : rankOneL2 u v - rankOneL2 (projN N u) (projN N v) =
      rankOneL2 (u - projN N u) v + rankOneL2 (projN N u) (v - projN N v) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      rankOneL2_apply, inner_sub_left, smul_sub, sub_smul]
    abel
  rw [hdec]
  calc ‖rankOneL2 (u - projN N u) v + rankOneL2 (projN N u) (v - projN N v)‖
      ≤ ‖u - projN N u‖ * ‖v‖ + ‖projN N u‖ * ‖v - projN N v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_rankOneL2_le _ _) (norm_rankOneL2_le _ _))
    _ ≤ η * Mv + Mu * η :=
        add_le_add (mul_le_mul hu hvN (norm_nonneg _) hη)
          (mul_le_mul huN hv (norm_nonneg _) (huN.trans' (norm_nonneg _)))
    _ = η * (Mu + Mv) := by ring

lemma sum_rankOneL2_sub_projN {m : ℕ} (N : ℕ) (u w : Fin m → L2) :
    (∑ i : Fin m, rankOneL2 (u i) (w i)) -
      (projN N).comp ((∑ i : Fin m, rankOneL2 (u i) (w i)).comp (projN N)) =
    ∑ i : Fin m, (rankOneL2 (u i) (w i) - rankOneL2 (projN N (u i)) (projN N (w i))) := by
  have hcomp : (projN N).comp ((∑ i : Fin m, rankOneL2 (u i) (w i)).comp (projN N)) =
      ∑ i : Fin m, rankOneL2 (projN N (u i)) (projN N (w i)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : (∑ i : Fin m, rankOneL2 (u i) (w i)) (projN N v) =
        ∑ i : Fin m, rankOneL2 (u i) (w i) (projN N v) :=
      map_sum (ContinuousLinearMap.apply ℂ L2 (projN N v)) _ Finset.univ
    have h2 : (∑ i : Fin m, rankOneL2 (projN N (u i)) (projN N (w i))) v =
        ∑ i : Fin m, rankOneL2 (projN N (u i)) (projN N (w i)) v :=
      map_sum (ContinuousLinearMap.apply ℂ L2 v) _ Finset.univ
    change projN N ((∑ i : Fin m, rankOneL2 (u i) (w i)) (projN N v)) = _
    rw [h1, map_sum, h2]
    exact Finset.sum_congr rfl fun i _ =>
      DFunLike.congr_fun (projN_comp_rankOneL2_comp_projN N (u i) (w i)) v
  rw [hcomp, ← Finset.sum_sub_distrib]

lemma finiteRank_fiber (R : BoundedOp A0) (hR : IsFiniteRankOp R) :
    ∃ Φ : ℂ → (L2 →L[ℂ] L2),
      Continuous Φ ∧
      (∀ (f : E0) (z : ℂ), toE0 (R.toFun (fromE0 f)) z = Φ z (f z)) ∧
      Tendsto (fun z => ‖Φ z‖) (cocompact ℂ) (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧
        ∀ z : ℂ, ‖Φ z - (projN N).comp ((Φ z).comp (projN N))‖ ≤ δ) := by
  obtain ⟨m, x, y, hxy⟩ := hR
  let Φ : ℂ → (L2 →L[ℂ] L2) := fun z => ∑ i : Fin m, rankOneL2 (toE0 (x i) z) (toE0 (y i) z)
  refine ⟨Φ, continuous_rankOneL2_sum (fun i => toE0 (x i)) (fun i => toE0 (y i)), ?_, ?_, ?_⟩
  · intro f z
    refine lp.ext (funext fun n => ?_)
    have happ : (Φ z) (f z) = ∑ i : Fin m, rankOneL2 (toE0 (x i) z) (toE0 (y i) z) (f z) :=
      map_sum (ContinuousLinearMap.apply ℂ L2 (f z))
        (fun i : Fin m => rankOneL2 (toE0 (x i) z) (toE0 (y i) z)) Finset.univ
    have hsum : (∑ i : Fin m, rankOneL2 (toE0 (x i) z) (toE0 (y i) z) (f z)) n =
        ∑ i : Fin m, (rankOneL2 (toE0 (x i) z) (toE0 (y i) z) (f z)) n :=
      map_sum (l2ProjCLM n)
        (fun i : Fin m => rankOneL2 (toE0 (x i) z) (toE0 (y i) z) (f z)) Finset.univ
    rw [toE0_apply, hxy, a0_sum_apply, happ, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ZeroAtInftyContinuousMap.mul_apply, hInner_apply, toE0_fromE0, rankOneL2_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  · have hterm : ∀ i : Fin m,
        Tendsto (fun z : ℂ => ‖toE0 (x i) z‖ * ‖toE0 (y i) z‖) (cocompact ℂ) (𝓝 0) := by
      intro i
      have hx : Tendsto (fun z : ℂ => ‖toE0 (x i) z‖) (cocompact ℂ) (𝓝 0) :=
        (norm_zero (E := L2)) ▸
          (continuous_norm.tendsto (0 : L2)).comp (zero_at_infty (toE0 (x i)))
      have hy : Tendsto (fun z : ℂ => ‖toE0 (y i) z‖) (cocompact ℂ) (𝓝 0) :=
        (norm_zero (E := L2)) ▸
          (continuous_norm.tendsto (0 : L2)).comp (zero_at_infty (toE0 (y i)))
      have hxy0 := hx.mul hy
      rwa [zero_mul] at hxy0
    have hsum : Tendsto (fun z : ℂ => ∑ i : Fin m, ‖toE0 (x i) z‖ * ‖toE0 (y i) z‖)
        (cocompact ℂ) (𝓝 0) := by
      have hs0 := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun i _ => hterm i)
      rwa [Finset.sum_const_zero] at hs0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hsum
    exact (norm_sum_le Finset.univ
      (fun i : Fin m => rankOneL2 (toE0 (x i) z) (toE0 (y i) z))).trans
      (Finset.sum_le_sum fun i _ => norm_rankOneL2_le _ _)
  · intro δ hδ
    let B : ℝ := (m : ℝ) + 1
    have hB : 0 < B := by positivity
    have hpair : ∀ i : Fin m, ∃ Ni : ℕ, ∀ N ≥ Ni, ∀ z : ℂ,
        ‖rankOneL2 (toE0 (x i) z) (toE0 (y i) z) -
          rankOneL2 (projN N (toE0 (x i) z)) (projN N (toE0 (y i) z))‖ ≤ δ / B := by
      intro i
      let Mi : ℝ := ‖toE0 (x i)‖ + ‖toE0 (y i)‖ + 1
      have hMi : 0 < Mi := by positivity
      have hη : 0 < δ / (B * Mi) := div_pos hδ (mul_pos hB hMi)
      obtain ⟨N1, hN1⟩ := c0_projN_tail_uniform (toE0 (x i)) hη
      obtain ⟨N2, hN2⟩ := c0_projN_tail_uniform (toE0 (y i)) hη
      refine ⟨max N1 N2, fun N hN z => ?_⟩
      calc ‖rankOneL2 (toE0 (x i) z) (toE0 (y i) z) -
              rankOneL2 (projN N (toE0 (x i) z)) (projN N (toE0 (y i) z))‖
          ≤ (δ / (B * Mi)) * (‖toE0 (x i)‖ + ‖toE0 (y i)‖) :=
            rankOneL2_trunc_diff_le hη.le
              (hN1 N ((le_max_left _ _).trans hN) z)
              (hN2 N ((le_max_right _ _).trans hN) z)
              ((norm_projN_le N _).trans (c0_norm_coe_le _ z))
              (c0_norm_coe_le _ z)
        _ ≤ (δ / (B * Mi)) * Mi := mul_le_mul_of_nonneg_left (by dsimp [Mi]; linarith) hη.le
        _ = δ / B := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hMi.ne']
    choose Ni hNi using hpair
    let N : ℕ := max 1 (Finset.univ.sup Ni)
    refine ⟨N, le_max_left _ _, fun z => ?_⟩
    rw [sum_rankOneL2_sub_projN N (fun i => toE0 (x i) z) (fun i => toE0 (y i) z)]
    calc ‖∑ i : Fin m, (rankOneL2 (toE0 (x i) z) (toE0 (y i) z) -
            rankOneL2 (projN N (toE0 (x i) z)) (projN N (toE0 (y i) z)))‖
        ≤ ∑ _i : Fin m, (δ / B) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            hNi i N ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) z)
      _ = (m : ℝ) * (δ / B) := by simp
      _ ≤ B * (δ / B) := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (div_pos hδ hB).le
      _ = δ := mul_div_cancel₀ δ hB.ne'

lemma norm_sub_projN_sandwich_le (N : ℕ) (A B : L2 →L[ℂ] L2) {ε η : ℝ}
    (hAB : ‖A - B‖ ≤ ε) (hB : ‖B - (projN N).comp (B.comp (projN N))‖ ≤ η) :
    ‖A - (projN N).comp (A.comp (projN N))‖ ≤ (ε + ε) + η := by
  let D : L2 →L[ℂ] L2 := A - B
  have hsplit : A - (projN N).comp (A.comp (projN N)) =
      D - (projN N).comp (D.comp (projN N)) +
      (B - (projN N).comp (B.comp (projN N))) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [D, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hcomp : ‖(projN N).comp (D.comp (projN N))‖ ≤ ‖D‖ := by
    calc ‖(projN N).comp (D.comp (projN N))‖
        ≤ ‖projN N‖ * ‖D.comp (projN N)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖D‖ * ‖projN N‖) := mul_le_mul (opNorm_projN_le N)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖D‖ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (opNorm_projN_le N) (norm_nonneg D)) zero_le_one
      _ = ‖D‖ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hAB (hcomp.trans hAB))) hB)

/-- Every compact operator `K ∈ K(H_{A0})` acts fiberwise by a norm-continuous family
`z ↦ K_z ∈ L2 →L[ℂ] L2` vanishing at infinity and uniformly approximated by `P_N K_z P_N`. -/
lemma compact_fiber (K : BoundedOp A0) (hK : IsCompactOp K) :
    ∃ Ψ : ℂ → (L2 →L[ℂ] L2),
      Continuous Ψ ∧
      (∀ (f : E0) (z : ℂ), toE0 (K.toFun (fromE0 f)) z = Ψ z (f z)) ∧
      Tendsto (fun z => ‖Ψ z‖) (cocompact ℂ) (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧
        ∀ z : ℂ, ‖Ψ z - (projN N).comp ((Ψ z).comp (projN N))‖ ≤ δ) := by
  have hseq : ∀ k : ℕ, ∃ (R : BoundedOp A0) (c : ℝ),
      IsFiniteRankOp R ∧ 0 ≤ c ∧ c < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ∀ w : StdHilbertMod A0, hDist (K.toFun w) (R.toFun w) ≤ c * hNorm w :=
    fun k => hK _ (by positivity)
  choose R c hR hc0 hck hdist using hseq
  choose Φ hΦcont hΦact hΦvan hΦtrunc using fun k => finiteRank_fiber (R k) (hR k)
  have hpt_diff : ∀ (k : ℕ) (z : ℂ) (v : L2),
      ‖toE0 (K.toFun (fromE0 (bumpVec z zero_lt_one v))) z - Φ k z v‖ ≤
        (1 / ((k : ℝ) + 1)) * ‖v‖ := by
    intro k z v
    let b := bumpVec z zero_lt_one v
    have h1 := hdist k (fromE0 b)
    rw [hDist_eq, hNorm_eq, toE0_fromE0] at h1
    have h2 := c0_norm_coe_le
      (toE0 (K.toFun (fromE0 b)) - toE0 ((R k).toFun (fromE0 b))) z
    have hbz : b z = v := by simp [b]
    simp only [ZeroAtInftyContinuousMap.sub_apply, hΦact k b z, hbz] at h2
    calc ‖toE0 (K.toFun (fromE0 b)) z - Φ k z v‖
        ≤ c k * ‖b‖ := h2.trans h1
      _ ≤ c k * ‖v‖ := mul_le_mul_of_nonneg_left (bumpVec_norm_le z zero_lt_one v) (hc0 k)
      _ ≤ (1 / ((k : ℝ) + 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hck k).le (norm_nonneg v)
  have hcauchy : ∀ z : ℂ, CauchySeq (fun k => Φ k z) := by
    intro z
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have h1m : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hm' : 2 / ε < (m : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hm)
      have := (div_lt_iff₀ hε).mp hm'
      linarith
    have h1n : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hn' : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
      have := (div_lt_iff₀ hε).mp hn'
      linarith
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
        (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))) fun v => ?_) (by linarith)
    let u0 := toE0 (K.toFun (fromE0 (bumpVec z zero_lt_one v))) z
    have htri : ‖(Φ m z - Φ n z) v‖ ≤ ‖u0 - Φ m z v‖ + ‖u0 - Φ n z v‖ := by
      have h1 : (Φ m z - Φ n z) v = (u0 - Φ n z v) - (u0 - Φ m z v) := by
        simp only [FunLike.coe_sub, Pi.sub_apply]; abel
      rw [h1]; exact (norm_sub_le _ _).trans (by rw [add_comm])
    rw [add_mul]
    linarith [hpt_diff m z v, hpt_diff n z v]
  have hlim : ∀ z : ℂ, ∃ L : L2 →L[ℂ] L2, Tendsto (fun k => Φ k z) atTop (𝓝 L) :=
    fun z => cauchySeq_tendsto_of_complete (hcauchy z)
  choose Ψ hΨ using hlim
  have happrox : ∀ (k : ℕ) (z : ℂ), ‖Ψ z - Φ k z‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hmv : ∀ m : ℕ, ‖Φ m z v - Φ k z v‖ ≤
        (1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1)) * ‖v‖ := fun m => by
      let u0 := toE0 (K.toFun (fromE0 (bumpVec z zero_lt_one v))) z
      have htri : ‖Φ m z v - Φ k z v‖ ≤ ‖u0 - Φ m z v‖ + ‖u0 - Φ k z v‖ := by
        have h1 : Φ m z v - Φ k z v = (u0 - Φ k z v) - (u0 - Φ m z v) := by abel
        rw [h1]; exact (norm_sub_le _ _).trans (by rw [add_comm])
      rw [add_mul]
      linarith [hpt_diff m z v, hpt_diff k z v]
    have ht1 : Tendsto (fun m => ‖Φ m z v - Φ k z v‖) atTop (𝓝 ‖Ψ z v - Φ k z v‖) := by
      have hev : Tendsto (fun m => Φ m z v) atTop (𝓝 (Ψ z v)) :=
        ((ContinuousLinearMap.apply ℂ L2 v).continuous.tendsto (Ψ z)).comp (hΨ z)
      exact (hev.sub tendsto_const_nhds).norm
    have ht2 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1) + 1 / ((k : ℝ) + 1)) * ‖v‖)
        atTop (𝓝 ((1 / ((k : ℝ) + 1)) * ‖v‖)) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (h0.add (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1)))).mul
        (tendsto_const_nhds (x := ‖v‖))
      rwa [zero_add] at h1
    exact le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hmv)
  have hunif : TendstoUniformly Φ Ψ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk z => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (happrox k z) ?_
    rw [div_lt_iff₀ (by positivity)]
    have hk' : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₀ (Nat.cast_le.mpr hk)
    have := (div_lt_iff₀ hε).mp hk'
    linarith
  refine ⟨Ψ, hunif.continuous (Filter.Eventually.of_forall hΦcont).frequently, ?_, ?_, ?_⟩
  · intro f z
    have hfk : ∀ k : ℕ, ‖toE0 (K.toFun (fromE0 f)) z - Φ k z (f z)‖ ≤
        (1 / ((k : ℝ) + 1)) * ‖f‖ := fun k => by
      have h1 := hdist k (fromE0 f)
      rw [hDist_eq, hNorm_eq, toE0_fromE0] at h1
      have h2 := c0_norm_coe_le
        (toE0 (K.toFun (fromE0 f)) - toE0 ((R k).toFun (fromE0 f))) z
      simp only [ZeroAtInftyContinuousMap.sub_apply, hΦact k f z] at h2
      exact (h2.trans h1).trans
        (mul_le_mul_of_nonneg_right (hck k).le (norm_nonneg f))
    have ht1 : Tendsto (fun k => Φ k z (f z)) atTop (𝓝 (toE0 (K.toFun (fromE0 f)) z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (‖f‖ / ε)
      refine ⟨k₀, fun k hk => ?_⟩
      rw [dist_comm, dist_eq_norm]
      refine lt_of_le_of_lt (hfk k) ?_
      have hk' : ‖f‖ / ε < (k : ℝ) + 1 := by
        linarith [lt_of_lt_of_le hk₀ (Nat.cast_le.mpr hk)]
      have hmul := (div_lt_iff₀ hε).mp hk'
      rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    have ht2 : Tendsto (fun k => Φ k z (f z)) atTop (𝓝 (Ψ z (f z))) :=
      ((ContinuousLinearMap.apply ℂ L2 (f z)).continuous.tendsto (Ψ z)).comp (hΨ z)
    exact tendsto_nhds_unique ht1 ht2
  · rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have h1k : 1 / ((k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hk
      linarith
    have hmem := (hΦvan k) (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
    refine Filter.mem_of_superset hmem fun z hz => ?_
    have hz0 : dist ‖Φ k z‖ 0 < ε / 2 := hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hz0
    show dist ‖Ψ z‖ 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have htri : ‖Ψ z‖ ≤ ‖Ψ z - Φ k z‖ + ‖Φ k z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Ψ z - Φ k z) (Φ k z)
    calc ‖Ψ z‖ ≤ ‖Ψ z - Φ k z‖ + ‖Φ k z‖ := htri
      _ ≤ 1 / ((k : ℝ) + 1) + ‖Φ k z‖ := add_le_add (happrox k z) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add h1k hz0
      _ = ε := add_halves ε
  · intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
    have h1k : 1 / ((k : ℝ) + 1) ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    obtain ⟨N, hN1, hN⟩ := hΦtrunc k (δ / 2) (half_pos hδ)
    refine ⟨N, hN1, fun z => ?_⟩
    exact (norm_sub_projN_sandwich_le N (Ψ z) (Φ k z)
      ((happrox k z).trans h1k) (hN z)).trans (by linarith)

/-! ## Section 4. The counterexample Fredholm operator `F0 ∈ F_{A0}` -/

noncomputable def denom (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

lemma denom_pos (z : ℂ) : 0 < denom z := Real.sqrt_pos.mpr (by positivity)

lemma one_le_denom (z : ℂ) : 1 ≤ denom z := by
  unfold denom
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z‖])

lemma continuous_denom : Continuous denom :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

noncomputable def sym (z : ℂ) : ℂ := z / (denom z : ℂ)

lemma continuous_sym : Continuous sym :=
  continuous_id.div (Complex.continuous_ofReal.comp continuous_denom) fun z =>
    Complex.ofReal_ne_zero.mpr (denom_pos z).ne'

lemma norm_sym (z : ℂ) : ‖sym z‖ = ‖z‖ / denom z := by
  simp [sym, abs_of_pos (denom_pos z)]

lemma norm_sym_le_one (z : ℂ) : ‖sym z‖ ≤ 1 := by
  rw [norm_sym, div_le_one (denom_pos z)]
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma norm_sym_ge_three_fourths {z : ℂ} (hz : 2 ≤ ‖z‖) : (3 : ℝ) / 4 ≤ ‖sym z‖ := by
  rw [norm_sym, div_le_div_iff₀ (by norm_num) (denom_pos z)]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  have hdsq : (denom z) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : 4 ≤ ‖z‖ ^ 2 := by nlinarith
  calc (3 * denom z) ^ 2 = 9 * (1 + ‖z‖ ^ 2) := by rw [mul_pow, hdsq]; norm_num
    _ ≤ 16 * ‖z‖ ^ 2 := by linarith
    _ = (‖z‖ * 4) ^ 2 := by ring

lemma sym_mul_star (z : ℂ) : sym z * star (sym z) = 1 - (((denom z)⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hd : (denom z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denom_pos z).ne'
  have hdsq : (denom z) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_comm, star_mul_self_complex, norm_sym, div_pow, inv_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub]
  congr 1
  rw [hdsq]
  field_simp
  ring

/-- Multiply coordinate `0` of `v : L2` by `w : ℂ` and leave coordinates `n + 1` unchanged. -/
noncomputable def diag0 (w : ℂ) : L2 →L[ℂ] L2 :=
  ContinuousLinearMap.id ℂ L2 +
    ((w - 1) • (l2SingleCLM 0).comp (l2ProjCLM 0))

lemma diag0_apply_zero (w : ℂ) (v : L2) : diag0 w v 0 = w * v 0 := by
  change v 0 + (w - 1) * (lp.single (E := fun _ : ℕ => ℂ) 2 0 (v 0)) 0 = w * v 0
  simp only [lp.single_apply, Pi.single_eq_same]; ring

lemma diag0_apply_succ (w : ℂ) (v : L2) (n : ℕ) : diag0 w v (n + 1) = v (n + 1) := by
  change v (n + 1) + (w - 1) * (lp.single (E := fun _ : ℕ => ℂ) 2 0 (v 0)) (n + 1) = v (n + 1)
  simp only [lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero, add_zero]

lemma diag0_sub (w₁ w₂ : ℂ) :
    diag0 w₁ - diag0 w₂ =
      (w₁ - w₂) • (l2SingleCLM 0).comp (l2ProjCLM 0) := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun n => ?_)
  cases n with
  | zero => simp [diag0_apply_zero]; ring
  | succ k => simp [diag0_apply_succ]

lemma norm_diag0_sub_le (w₁ w₂ : ℂ) : ‖diag0 w₁ - diag0 w₂‖ ≤ ‖w₁ - w₂‖ := by
  rw [diag0_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    l2ProjCLM_apply, l2SingleCLM_apply, norm_smul]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact mul_le_mul_of_nonneg_left (l2_norm_apply_le v 0) (norm_nonneg _)

lemma norm_diag0_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (v : L2) : ‖diag0 w v‖ ≤ ‖v‖ := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg v) ?_
  exact le_of_tendsto_of_tendsto (l2_hasSum_norm_sq (diag0 w v)).tendsto_sum_nat
    (l2_hasSum_norm_sq v).tendsto_sum_nat
    (Filter.Eventually.of_forall fun N => Finset.sum_le_sum fun n _ => by
  cases n with
  | zero =>
    rw [diag0_apply_zero, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg (v 0)) hw) 2
  | succ k => rw [diag0_apply_succ])

lemma norm_diag0_ge {w : ℂ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : c ≤ ‖w‖) (v : L2) :
    c * ‖v‖ ≤ ‖diag0 w v‖ := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) ?_
  rw [mul_pow]
  have h1 := (l2_hasSum_norm_sq v).mul_left (c ^ 2)
  have h2 := l2_hasSum_norm_sq (diag0 w v)
  exact le_of_tendsto_of_tendsto h1.tendsto_sum_nat h2.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N => Finset.sum_le_sum fun n _ => by
      cases n with
      | zero =>
        rw [diag0_apply_zero, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hw 2) (sq_nonneg _)
      | succ k =>
        rw [diag0_apply_succ]
        have hc2 : c ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hc2)

lemma inner_diag0 (w : ℂ) (u v : L2) :
    inner ℂ (diag0 w u) v = inner ℂ u (diag0 (star w) v) := by
  refine (l2_hasSum_inner (diag0 w u) v).unique
    ((l2_hasSum_inner u (diag0 (star w) v)).congr_fun fun n => ?_)
  cases n with
  | zero => simp [diag0_apply_zero]; ring
  | succ k => simp [diag0_apply_succ]

lemma projN_diag0_comm {N : ℕ} (w : ℂ) (v : L2) :
    projN N (diag0 w v) = diag0 w (projN N v) := by
  ext n
  cases n with
  | zero =>
    simp only [projN_eq_truncL2, truncL2_apply, diag0_apply_zero]
    split_ifs <;> simp
  | succ k =>
    simp only [projN_eq_truncL2, truncL2_apply, diag0_apply_succ]

noncomputable def Fz (z : ℂ) : L2 →L[ℂ] L2 := diag0 (sym z)

lemma continuous_Fz : Continuous Fz := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp continuous_sym.continuousAt ε hε
  refine ⟨δ, hδ, fun {z} hz => lt_of_le_of_lt ?_ (h hz)⟩
  simpa [Fz, dist_eq_norm] using norm_diag0_sub_le (sym z) (sym z₀)

noncomputable def applyDiagSymbol (φ : ℂ → ℂ) (hφ : Continuous φ) (hb : ∀ z, ‖φ z‖ ≤ 1)
    (f : E0) : E0 :=
  ⟨⟨fun z => diag0 (φ z) (f z), by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := ‖f z₀‖ + 1
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hφ.continuousAt (ε / (2 * M))
      (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2)
      (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {z} hz => ?_⟩
    rw [dist_eq_norm]
    have hsplit : diag0 (φ z) (f z) - diag0 (φ z₀) (f z₀) =
        diag0 (φ z) (f z - f z₀) + (diag0 (φ z) - diag0 (φ z₀)) (f z₀) := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
    rw [hsplit]
    have ht1 : ‖diag0 (φ z) (f z - f z₀)‖ < ε / 2 :=
      lt_of_le_of_lt (norm_diag0_le_one (hb z) _)
        (by simpa [dist_eq_norm] using h₂ (lt_of_lt_of_le hz (min_le_right _ _)))
    have ht2 : ‖(diag0 (φ z) - diag0 (φ z₀)) (f z₀)‖ < ε / 2 := by
      have hφz : ‖φ z - φ z₀‖ < ε / (2 * M) := by
        simpa [dist_eq_norm] using h₁ (lt_of_lt_of_le hz (min_le_left _ _))
      calc ‖(diag0 (φ z) - diag0 (φ z₀)) (f z₀)‖
          ≤ ‖diag0 (φ z) - diag0 (φ z₀)‖ * ‖f z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖φ z - φ z₀‖ * ‖f z₀‖ :=
            mul_le_mul_of_nonneg_right (norm_diag0_sub_le _ _) (norm_nonneg _)
        _ ≤ (ε / (2 * M)) * ‖f z₀‖ :=
            mul_le_mul_of_nonneg_right hφz.le (norm_nonneg _)
        _ < (ε / (2 * M)) * M :=
            mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (by positivity)
        _ = ε / 2 := by have hMne : M ≠ 0 := (by positivity : 0 < M).ne'; field_simp
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)⟩,
    by
      rw [Metric.nhds_basis_ball.tendsto_right_iff]
      intro ε hε
      refine Filter.mem_of_superset (zero_at_infty f (Metric.ball_mem_nhds 0 hε)) fun z hz => ?_
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz ⊢
      exact lt_of_le_of_lt (norm_diag0_le_one (hb z) (f z)) hz⟩

noncomputable def F0 : BoundedOp A0 where
  toFun x := fromE0 (applyDiagSymbol sym continuous_sym norm_sym_le_one (toE0 x))
  adj y := fromE0 (applyDiagSymbol (fun z => star (sym z)) (continuous_star.comp continuous_sym)
    (fun z => by simpa using norm_sym_le_one z) (toE0 y))
  isAdjoint x y := by
    ext z
    simp only [hInner_apply, toE0_fromE0, applyDiagSymbol, ZeroAtInftyContinuousMap.coe_mk,
      ]
    exact inner_diag0 (sym z) (toE0 x z) (toE0 y z)

noncomputable def G0 : BoundedOp A0 where
  toFun := F0.adj
  adj := F0.toFun
  isAdjoint x y := by
    have h := congr_arg star (F0.isAdjoint y x)
    ext z
    have hz := congr_arg (fun a : A0 => a z) h
    simp only [ZeroAtInftyContinuousMap.star_apply, hInner_apply, RCLike.star_def,
      inner_conj_symm] at hz
    rw [hInner_apply, hInner_apply]; exact hz.symm

noncomputable def defectVec : E0 :=
  ⟨⟨fun z => lp.single 2 0 (((denom z)⁻¹ : ℝ) : ℂ),
    (l2SingleCLM 0).continuous.comp
      (Complex.continuous_ofReal.comp (continuous_denom.inv₀ fun z => (denom_pos z).ne'))⟩,
    by
      rw [Metric.nhds_basis_ball.tendsto_right_iff]
      intro ε hε
      refine Filter.mem_of_superset
        (isCompact_closedBall (0 : ℂ) ε⁻¹).compl_mem_cocompact fun z hz => ?_
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hgoal : ∀ u : L2, ‖u‖ < ε → u ∈ Metric.ball (0 : L2) ε := fun u hu => by
        rwa [Metric.mem_ball, dist_zero_right]
      apply hgoal
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (denom_pos z).le), inv_lt_comm₀ (denom_pos z) hε]
      refine lt_trans hz ?_
      exact lt_of_le_of_lt (le_abs_self ‖z‖)
        (Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith))⟩

noncomputable def defectOp : BoundedOp A0 where
  toFun x := fromE0
    ⟨⟨fun z => (-inner ℂ (defectVec z) (toE0 x z)) • defectVec z,
      (((@continuous_inner ℂ L2 _ _).comp (defectVec.continuous.prodMk (toE0 x).continuous)).neg).smul
        defectVec.continuous⟩,
      by
        rw [Metric.nhds_basis_ball.tendsto_right_iff]
        intro ε hε
        have hM : 0 < ‖toE0 x‖ + 1 := by positivity
        have hmem := zero_at_infty defectVec
          (Metric.ball_mem_nhds 0 (Real.sqrt_pos.mpr (div_pos hε hM)))
        refine Filter.mem_of_superset hmem fun z hz => ?_
        have hz' : dist (defectVec z) 0 < _ := hz
        rw [dist_zero_right] at hz'
        show dist ((-inner ℂ (defectVec z) _) • defectVec z) 0 < ε
        rw [dist_zero_right, norm_smul, norm_neg]
        calc ‖inner ℂ (defectVec z) (toE0 x z)‖ * ‖defectVec z‖
            ≤ (‖defectVec z‖ * ‖toE0 x z‖) * ‖defectVec z‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖defectVec z‖ ^ 2 * ‖toE0 x z‖ := by ring
          _ ≤ ‖defectVec z‖ ^ 2 * (‖toE0 x‖ + 1) :=
              mul_le_mul_of_nonneg_left
                ((c0_norm_coe_le _ z).trans (by linarith))
                (sq_nonneg _)
          _ < (ε / (‖toE0 x‖ + 1)) * (‖toE0 x‖ + 1) := by
              refine mul_lt_mul_of_pos_right ?_ hM
              calc ‖defectVec z‖ ^ 2 < (Real.sqrt (ε / (‖toE0 x‖ + 1))) ^ 2 :=
                    sq_lt_sq' (by linarith [norm_nonneg (defectVec z),
                      Real.sqrt_pos.mpr (div_pos hε hM)]) hz'
                _ = ε / (‖toE0 x‖ + 1) := Real.sq_sqrt (div_pos hε hM).le
          _ = ε := div_mul_cancel₀ ε hM.ne'⟩
  adj y := fromE0
    ⟨⟨fun z => (-inner ℂ (defectVec z) (toE0 y z)) • defectVec z,
      (((@continuous_inner ℂ L2 _ _).comp (defectVec.continuous.prodMk (toE0 y).continuous)).neg).smul
        defectVec.continuous⟩,
      by
        rw [Metric.nhds_basis_ball.tendsto_right_iff]
        intro ε hε
        have hM : 0 < ‖toE0 y‖ + 1 := by positivity
        have hmem := zero_at_infty defectVec
          (Metric.ball_mem_nhds 0 (Real.sqrt_pos.mpr (div_pos hε hM)))
        refine Filter.mem_of_superset hmem fun z hz => ?_
        have hz' : dist (defectVec z) 0 < _ := hz
        rw [dist_zero_right] at hz'
        show dist ((-inner ℂ (defectVec z) _) • defectVec z) 0 < ε
        rw [dist_zero_right, norm_smul, norm_neg]
        calc ‖inner ℂ (defectVec z) (toE0 y z)‖ * ‖defectVec z‖
            ≤ ‖defectVec z‖ ^ 2 * (‖toE0 y‖ + 1) := by
              have h1 : ‖inner ℂ (defectVec z) (toE0 y z)‖ ≤ ‖defectVec z‖ * ‖toE0 y z‖ :=
                norm_inner_le_norm (defectVec z) (toE0 y z)
              have h2 : ‖toE0 y z‖ ≤ ‖toE0 y‖ + 1 :=
                (c0_norm_coe_le _ z).trans (by linarith)
              nlinarith [norm_nonneg (defectVec z)]
          _ < (ε / (‖toE0 y‖ + 1)) * (‖toE0 y‖ + 1) := by
              refine mul_lt_mul_of_pos_right ?_ hM
              calc ‖defectVec z‖ ^ 2 < (Real.sqrt (ε / (‖toE0 y‖ + 1))) ^ 2 :=
                    sq_lt_sq' (by linarith [norm_nonneg (defectVec z),
                      Real.sqrt_pos.mpr (div_pos hε hM)]) hz'
                _ = ε / (‖toE0 y‖ + 1) := Real.sq_sqrt (div_pos hε hM).le
          _ = ε := div_mul_cancel₀ ε hM.ne'⟩
  isAdjoint x y := by
    ext z
    simp only [hInner_apply, toE0_fromE0, ZeroAtInftyContinuousMap.coe_mk,
      inner_smul_left, inner_smul_right, map_neg, inner_conj_symm, neg_mul]
    ring

lemma isCompactOp_defectOp : IsCompactOp defectOp := by
  intro ε hε
  refine ⟨defectOp, 0, ?_, le_rfl, hε, fun w => by simp [hDist_eq]⟩
  refine ⟨1, fun _ => fromE0 (-defectVec), fun _ => fromE0 defectVec, fun w n => ?_⟩
  ext z
  change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z) n =
    (∑ _i : Fin 1, (fromE0 (-defectVec)).1 n * hInner (fromE0 defectVec) w) z
  rw [Finset.univ_unique, Finset.sum_singleton, ZeroAtInftyContinuousMap.mul_apply,
    hInner_apply, toE0_fromE0]
  change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z) n =
    (-(defectVec z) n) * inner ℂ (defectVec z) (toE0 w z)
  ring

lemma defectVec_zero (z : ℂ) : (defectVec z : ℕ → ℂ) 0 = (((denom z)⁻¹ : ℝ) : ℂ) :=
  Pi.single_eq_same (M := fun _ : ℕ => ℂ) 0 (((denom z)⁻¹ : ℝ) : ℂ)

lemma defectVec_succ (z : ℂ) (m : ℕ) : (defectVec z : ℕ → ℂ) (m + 1) = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ℕ => ℂ) (Nat.succ_ne_zero m) (((denom z)⁻¹ : ℝ) : ℂ)

lemma inner_defectVec (z : ℂ) (v : L2) :
    inner ℂ (defectVec z) v = (((denom z)⁻¹ : ℝ) : ℂ) * v 0 := by
  have hs := l2_hasSum_inner (defectVec z) v
  have h0 : HasSum (fun k : ℕ => if k = 0 then (((denom z)⁻¹ : ℝ) : ℂ) * v 0 else 0)
      ((((denom z)⁻¹ : ℝ) : ℂ) * v 0) := by
    simpa using hasSum_ite_eq (0 : ℕ) ((((denom z)⁻¹ : ℝ) : ℂ) * v 0)
  refine hs.unique (h0.congr_fun fun k => ?_)
  cases k with
  | zero =>
    rw [if_pos rfl]
    change star ((defectVec z : ℕ → ℂ) 0) * v 0 = (((denom z)⁻¹ : ℝ) : ℂ) * v 0
    rw [defectVec_zero, Complex.star_def, Complex.conj_ofReal]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    change star ((defectVec z : ℕ → ℂ) (m + 1)) * v (m + 1) = 0
    rw [defectVec_succ, star_zero, zero_mul]

theorem isFredholmOp_F0 : IsFredholmOp F0 := by
  refine ⟨G0, defectOp, defectOp, isCompactOp_defectOp, isCompactOp_defectOp, ?_, ?_⟩
  · intro w n
    ext z
    have hinner : inner ℂ (defectVec z) (toE0 w z) = (((denom z)⁻¹ : ℝ) : ℂ) * (toE0 w z) 0 :=
      inner_defectVec z (toE0 w z)
    cases n with
    | zero =>
      rw [ZeroAtInftyContinuousMap.sub_apply]
      have hl : (F0.toFun (G0.toFun w)).1 0 z = sym z * (star (sym z) * w.1 0 z) := by
        have h1 : (F0.toFun (G0.toFun w)).1 0 z = sym z * (G0.toFun w).1 0 z :=
          diag0_apply_zero (sym z) (toE0 (G0.toFun w) z)
        have h2 : (G0.toFun w).1 0 z = star (sym z) * w.1 0 z :=
          diag0_apply_zero (star (sym z)) (toE0 w z)
        rw [h1, h2]
      have hr : (defectOp.toFun w).1 0 z =
          (-inner ℂ (defectVec z) (toE0 w z)) * (((denom z)⁻¹ : ℝ) : ℂ) := by
        change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z : ℕ → ℂ) 0 = _
        rw [defectVec_zero]
      rw [hl, hr, hinner]
      have hid := sym_mul_star z
      calc sym z * (star (sym z) * w.1 0 z) - w.1 0 z
          = (sym z * star (sym z) - 1) * w.1 0 z := by ring
        _ = -((((denom z)⁻¹ : ℝ) : ℂ) * w.1 0 z) * (((denom z)⁻¹ : ℝ) : ℂ) := by
            rw [hid]; push_cast; ring
    | succ k =>
      rw [ZeroAtInftyContinuousMap.sub_apply]
      have hl : (F0.toFun (G0.toFun w)).1 (k + 1) z = w.1 (k + 1) z :=
        (diag0_apply_succ (sym z) (toE0 (G0.toFun w) z) k).trans
          (diag0_apply_succ (star (sym z)) (toE0 w z) k)
      have hr : (defectOp.toFun w).1 (k + 1) z = 0 := by
        change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z : ℕ → ℂ) (k + 1) = 0
        rw [defectVec_succ, mul_zero]
      rw [hl, hr, sub_self]
  · intro w n
    ext z
    have hinner : inner ℂ (defectVec z) (toE0 w z) = (((denom z)⁻¹ : ℝ) : ℂ) * (toE0 w z) 0 :=
      inner_defectVec z (toE0 w z)
    cases n with
    | zero =>
      rw [ZeroAtInftyContinuousMap.sub_apply]
      have hl : (G0.toFun (F0.toFun w)).1 0 z = star (sym z) * (sym z * w.1 0 z) := by
        have h1 : (G0.toFun (F0.toFun w)).1 0 z = star (sym z) * (F0.toFun w).1 0 z :=
          diag0_apply_zero (star (sym z)) (toE0 (F0.toFun w) z)
        have h2 : (F0.toFun w).1 0 z = sym z * w.1 0 z :=
          diag0_apply_zero (sym z) (toE0 w z)
        rw [h1, h2]
      have hr : (defectOp.toFun w).1 0 z =
          (-inner ℂ (defectVec z) (toE0 w z)) * (((denom z)⁻¹ : ℝ) : ℂ) := by
        change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z : ℕ → ℂ) 0 = _
        rw [defectVec_zero]
      rw [hl, hr, hinner]
      have hid := sym_mul_star z
      calc star (sym z) * (sym z * w.1 0 z) - w.1 0 z
          = (sym z * star (sym z) - 1) * w.1 0 z := by ring
        _ = -((((denom z)⁻¹ : ℝ) : ℂ) * w.1 0 z) * (((denom z)⁻¹ : ℝ) : ℂ) := by
            rw [hid]; push_cast; ring
    | succ k =>
      rw [ZeroAtInftyContinuousMap.sub_apply]
      have hl : (G0.toFun (F0.toFun w)).1 (k + 1) z = w.1 (k + 1) z :=
        (diag0_apply_succ (star (sym z)) (toE0 (F0.toFun w) z) k).trans
          (diag0_apply_succ (sym z) (toE0 w z) k)
      have hr : (defectOp.toFun w).1 (k + 1) z = 0 := by
        change (-inner ℂ (defectVec z) (toE0 w z)) * (defectVec z : ℕ → ℂ) (k + 1) = 0
        rw [defectVec_succ, mul_zero]
      rw [hl, hr, sub_self]

/-! ## Section 5. Discrete `Complex.log` winding number invariance -/

lemma log_mul_of_close {u v : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) (hv : ‖v - 1‖ ≤ 1 / 2)
    (huv : ‖u * v - 1‖ ≤ 1 / 2) :
    Complex.log (u * v) = Complex.log u + Complex.log v := by
  have hpos : ∀ {w : ℂ}, ‖w - 1‖ ≤ 1 / 2 → 0 < w.re ∧ w ≠ 0 := fun {w} hw => by
    have hre : |(w - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm (w - 1)).trans hw
    rw [abs_le] at hre
    simp only [Complex.sub_re, Complex.one_re] at hre
    exact ⟨by linarith, fun h0 => by rw [h0, Complex.zero_re] at hre; linarith⟩
  have ⟨hure, hu0⟩ := hpos hu
  have ⟨hvre, hv0⟩ := hpos hv
  have ⟨huvre, huv0⟩ := hpos huv
  have hexp : Complex.exp (Complex.log u + Complex.log v) =
      Complex.exp (Complex.log (u * v)) := by
    rw [Complex.exp_add, Complex.exp_log hu0, Complex.exp_log hv0, Complex.exp_log huv0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have harg : ∀ {w : ℂ}, 0 < w.re → |w.arg| < Real.pi / 2 := fun {w} hw =>
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have him := congr_arg Complex.im hk
  have him' : u.arg + v.arg = (u * v).arg + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.log_im, mul_assoc] using him
  have hk2 : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    have h1 : |(k : ℝ) * (2 * Real.pi)| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have h2 : (k : ℝ) * (2 * Real.pi) = u.arg + v.arg - (u * v).arg := by linarith [him']
    rw [← h1, h2]
    have hu' := harg hure
    have hv' := harg hvre
    have huv' := harg huvre
    rw [abs_lt] at hu' hv' huv' ⊢
    constructor <;> linarith [Real.pi_pos]
  have hklt : |(k : ℝ)| < 1 := by
    exact (mul_lt_iff_lt_one_left (mul_pos two_pos Real.pi_pos)).mp hk2
  have hk0 : k = 0 := by
    by_contra hknz
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hknz
    have h1r : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    linarith
  simp [hk0] at hk
  exact hk.symm

lemma no_nonvanishing_homotopy_const_to_winding (H : ℝ × ℝ → ℂ)
    (hcont : Continuous H)
    (hnz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), H (t, θ) ≠ 0)
    (hper : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 2 * Real.pi) = H (t, 0))
    (h0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), H (0, θ) = H (0, 0))
    {c : ℝ} (hc : 0 < c)
    (h1 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      H (1, θ) = (c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : False := by
  let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)
  have hQcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQne : Q.Nonempty := ⟨(0, 0), ⟨by norm_num, ⟨le_rfl, (mul_pos two_pos Real.pi_pos).le⟩⟩⟩
  obtain ⟨p₀, hp₀, hpmin⟩ := hQcomp.exists_isMinOn hQne (continuous_norm.comp hcont).continuousOn
  let m : ℝ := ‖H p₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hnz p₀.1 hp₀.1 p₀.2 hp₀.2)
  have hmle : ∀ p ∈ Q, m ≤ ‖H p‖ := fun p hp => isMinOn_iff.mp hpmin p hp
  have huc := Metric.uniformContinuousOn_iff.mp (hQcomp.uniformContinuousOn_of_continuous hcont.continuousOn)
    (m / 4) (by positivity)
  obtain ⟨δ, hδ, hδH⟩ := huc
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * Real.pi + 1) / δ)
  let M : ℕ := max 5 M₀
  have hMpos : 0 < M := by positivity
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hstep : (2 * Real.pi) / (M : ℝ) < δ := by
    have h1 : (2 * Real.pi + 1) / δ < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_lt_iff₀ hMR]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  let pt : ℕ → ℕ → ℝ × ℝ := fun j k => ((j : ℝ) / (M : ℝ), 2 * Real.pi * (k : ℝ) / (M : ℝ))
  have hptQ : ∀ {j k : ℕ}, j ≤ M → k ≤ M → pt j k ∈ Q := fun {j k} hj hk => by
    refine ⟨⟨by positivity, (div_le_one hMR).mpr (Nat.cast_le.mpr hj)⟩,
      ⟨by positivity, ?_⟩⟩
    dsimp only [pt]
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hMR).mpr (Nat.cast_le.mpr hk))
  have hclose : ∀ {j₁ k₁ j₂ k₂ : ℕ}, j₁ ≤ M → k₁ ≤ M → j₂ ≤ M → k₂ ≤ M →
      (j₂ = j₁ ∨ j₂ = j₁ + 1) → (k₂ = k₁ ∨ k₂ = k₁ + 1) →
      ‖H (pt j₂ k₂) / H (pt j₁ k₁) - 1‖ ≤ 1 / 2 := by
    intro j₁ k₁ j₂ k₂ hj1 hk1 hj2 hk2 hdj hdk
    have hp1 := hptQ hj1 hk1
    have hp2 := hptQ hj2 hk2
    have hd1 : dist (pt j₁ k₁).1 (pt j₂ k₂).1 < δ := by
      rcases hdj with rfl | rfl
      · rw [dist_self]; exact hδ
      · dsimp [pt]
        have : (j₁ : ℝ) / (M : ℝ) - (((j₁ + 1 : ℕ) : ℝ) / (M : ℝ)) = -(1 / (M : ℝ)) := by
          push_cast; ring
        rw [Real.dist_eq, this, abs_neg, abs_of_pos (by positivity)]
        refine lt_trans ?_ hstep
        exact div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) hMR
    have hd2 : dist (pt j₁ k₁).2 (pt j₂ k₂).2 < δ := by
      rcases hdk with rfl | rfl
      · rw [dist_self]; exact hδ
      · dsimp [pt]
        have : 2 * Real.pi * (k₁ : ℝ) / (M : ℝ) -
            2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ) / (M : ℝ) = -(2 * Real.pi / (M : ℝ)) := by
          push_cast; ring
        rw [Real.dist_eq, this, abs_neg, abs_of_pos (by positivity)]
        exact hstep
    have hd : dist (pt j₂ k₂) (pt j₁ k₁) < δ := by
      rw [dist_comm, Prod.dist_eq]
      exact max_lt hd1 hd2
    have hH : ‖H (pt j₂ k₂) - H (pt j₁ k₁)‖ < m / 4 := by
      simpa [dist_eq_norm] using hδH (pt j₂ k₂) hp2 (pt j₁ k₁) hp1 hd
    have hnz1 : H (pt j₁ k₁) ≠ 0 := hnz _ hp1.1 _ hp1.2
    have hdiv : H (pt j₂ k₂) / H (pt j₁ k₁) - 1 =
        (H (pt j₂ k₂) - H (pt j₁ k₁)) / H (pt j₁ k₁) := by field_simp
    rw [hdiv, norm_div]
    have hm1 : m ≤ ‖H (pt j₁ k₁)‖ := hmle _ hp1
    calc ‖H (pt j₂ k₂) - H (pt j₁ k₁)‖ / ‖H (pt j₁ k₁)‖
        ≤ (m / 4) / m := div_le_div₀ (by positivity) hH.le hm hm1
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  let W : ℕ → ℂ := fun j =>
    ∑ k ∈ Finset.range M, Complex.log (H (pt j (k + 1)) / H (pt j k))
  have hWstep : ∀ j < M, W (j + 1) = W j := by
    intro j hj
    have hplaq : ∀ k < M,
        Complex.log (H (pt (j + 1) (k + 1)) / H (pt (j + 1) k)) -
          Complex.log (H (pt j (k + 1)) / H (pt j k)) =
        Complex.log (H (pt (j + 1) (k + 1)) / H (pt j (k + 1))) -
          Complex.log (H (pt (j + 1) k) / H (pt j k)) := by
      intro k hk
      have hnz_a := hnz _ (hptQ hj.le hk.le).1 _ (hptQ hj.le hk.le).2
      have hnz_b := hnz _ (hptQ hj.le hk).1 _ (hptQ hj.le hk).2
      have hnz_c := hnz _ (hptQ hj hk.le).1 _ (hptQ hj hk.le).2
      have hm1 : (H (pt j (k + 1)) / H (pt j k)) * (H (pt (j + 1) (k + 1)) / H (pt j (k + 1))) =
          H (pt (j + 1) (k + 1)) / H (pt j k) := by field_simp
      have hm2 : (H (pt (j + 1) k) / H (pt j k)) *
          (H (pt (j + 1) (k + 1)) / H (pt (j + 1) k)) =
          H (pt (j + 1) (k + 1)) / H (pt j k) := by field_simp
      have hl1 := log_mul_of_close
        (hclose hj.le hk.le hj.le hk (Or.inl rfl) (Or.inr rfl))
        (hclose hj.le hk hj hk (Or.inr rfl) (Or.inl rfl))
        (hm1.symm ▸ hclose hj.le hk.le hj hk (Or.inr rfl) (Or.inr rfl))
      have hl2 := log_mul_of_close
        (hclose hj.le hk.le hj hk.le (Or.inr rfl) (Or.inl rfl))
        (hclose hj hk.le hj hk (Or.inl rfl) (Or.inr rfl))
        (hm2.symm ▸ hclose hj.le hk.le hj hk (Or.inr rfl) (Or.inr rfl))
      rw [hm1] at hl1
      rw [hm2] at hl2
      linear_combination hl1 - hl2
    have hsub : W (j + 1) - W j =
        Complex.log (H (pt (j + 1) M) / H (pt j M)) -
          Complex.log (H (pt (j + 1) 0) / H (pt j 0)) := by
      dsimp only [W]
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl (fun k hk => hplaq k (Finset.mem_range.mp hk))]
      exact Finset.sum_range_sub (fun k => Complex.log (H (pt (j + 1) k) / H (pt j k))) M
    have h0sub : W (j + 1) - W j = 0 := by
      rw [hsub]
      have hp1 : H (pt (j + 1) M) = H (pt (j + 1) 0) := by
        simpa [pt, mul_div_cancel_right₀ _ hMR.ne'] using hper _ (hptQ hj le_rfl).1
      have hp2 : H (pt j M) = H (pt j 0) := by
        simpa [pt, mul_div_cancel_right₀ _ hMR.ne'] using hper _ (hptQ hj.le le_rfl).1
      rw [hp1, hp2, sub_self]
    exact sub_eq_zero.mp h0sub
  have hW_eq : ∀ j ≤ M, W j = W 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ i ih => rw [hWstep i (Nat.lt_of_succ_le hj), ih (Nat.le_of_succ_le hj)]
  have hW0 : W 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
    have ha : H (pt 0 (k + 1)) = H (0, 0) := by
      simpa [pt] using h0 _ (hptQ (Nat.zero_le M) hkM).2
    have hb : H (pt 0 k) = H (0, 0) := by
      simpa [pt] using h0 _ (hptQ (Nat.zero_le M) (Nat.le_of_succ_le hkM)).2
    have hnz0 : H (0, 0) ≠ 0 := hnz 0 (by norm_num) 0 ⟨le_rfl, (mul_pos two_pos Real.pi_pos).le⟩
    rw [ha, hb, div_self hnz0, Complex.log_one]
  have hWM : W M = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    have hterm : ∀ k ∈ Finset.range M,
        Complex.log (H (pt M (k + 1)) / H (pt M k)) =
          (((2 * Real.pi / (M : ℝ) : ℝ)) : ℂ) * Complex.I := by
      intro k hk
      have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
      have hkM' : k ≤ M := Nat.le_of_succ_le hkM
      have ha : H (pt M (k + 1)) =
          (c : ℂ) * Complex.exp ((((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (M : ℝ) : ℝ)) : ℂ) *
            Complex.I) := by
        simpa [pt, div_self hMR.ne'] using h1 _ (hptQ le_rfl hkM).2
      have hb : H (pt M k) =
          (c : ℂ) * Complex.exp ((((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ)) : ℂ) *
            Complex.I) := by
        simpa [pt, div_self hMR.ne'] using h1 _ (hptQ le_rfl hkM').2
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hquot : H (pt M (k + 1)) / H (pt M k) =
          Complex.exp ((((2 * Real.pi / (M : ℝ) : ℝ)) : ℂ) * Complex.I) := by
        rw [ha, hb, mul_div_mul_left _ _ hc0, ← Complex.exp_sub]
        congr 1
        push_cast
        ring
      rw [hquot]
      have hM5 : (5 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left 5 M₀)
      refine Complex.log_exp ?_ ?_
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, zero_mul, add_zero]
        exact lt_trans (neg_lt_zero.mpr Real.pi_pos) (by positivity)
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, zero_mul, add_zero]
        rw [div_le_iff₀ hMR]
        nlinarith [Real.pi_pos]
    dsimp only [W]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    push_cast
    field_simp
  have hcontra : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← hWM, hW_eq M le_rfl, hW0]
  have him := congr_arg Complex.im hcontra
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero, Complex.zero_im] at him
  linarith [Real.pi_pos]

/-! ## Section 6. No compact perturbation of `F0` has closed image -/

noncomputable def embedFin (N : ℕ) (w : Fin N → ℂ) : L2 :=
  ∑ i : Fin N, lp.single 2 i.1 (w i)

lemma embedFin_apply (N : ℕ) (w : Fin N → ℂ) (k : ℕ) :
    embedFin N w k = if h : k < N then w ⟨k, h⟩ else 0 := by
  unfold embedFin
  have hsum : (∑ i : Fin N, lp.single (E := fun _ : ℕ => ℂ) 2 i.1 (w i)) k =
      ∑ i : Fin N, (lp.single (E := fun _ : ℕ => ℂ) 2 i.1 (w i)) k := by
    exact map_sum (l2ProjCLM k)
      (fun i : Fin N => lp.single (E := fun _ : ℕ => ℂ) 2 i.1 (w i)) Finset.univ
  rw [hsum]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hk : k < N
  · rw [dif_pos hk]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)
      (fun j _ hj => if_neg fun h : k = j.1 => hj (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · rw [dif_neg hk]
    exact Finset.sum_eq_zero fun j _ => if_neg fun h : k = j.1 => hk (h.symm ▸ j.2)

lemma projN_embedFin (N : ℕ) (w : Fin N → ℂ) : projN N (embedFin N w) = embedFin N w := by
  ext k
  rw [projN_eq_truncL2, truncL2_apply, embedFin_apply]
  by_cases hk : k < N <;> simp [hk]

noncomputable def truncMat (N : ℕ) (L : L2 →L[ℂ] L2) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (L (lp.single 2 j.1 1)) i.1

lemma projN_apply_embedFin_eq_zero_of_mulVec {N : ℕ} (L : L2 →L[ℂ] L2) (w : Fin N → ℂ)
    (hw : Matrix.mulVec (truncMat N L) w = 0) :
    projN N (L (embedFin N w)) = 0 := by
  have hexp : L (embedFin N w) = ∑ j : Fin N, w j • L (lp.single 2 j.1 1) := by
    unfold embedFin
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : lp.single (E := fun _ : ℕ => ℂ) 2 j.1 (w j) =
        w j • lp.single (E := fun _ : ℕ => ℂ) 2 j.1 1 := by
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [this, map_smul]
  ext k
  rw [projN_eq_truncL2, truncL2_apply, lp.coeFn_zero, Pi.zero_apply]
  split_ifs with hk
  · have hcoord := congr_fun hw ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, truncMat, Pi.zero_apply] at hcoord
    rw [hexp]
    have hs : (∑ j : Fin N, w j • L (lp.single 2 j.1 1)) k =
        ∑ j : Fin N, (L (lp.single 2 j.1 1)) k * w j := by
      have := map_sum (l2ProjCLM k)
        (fun j : Fin N => w j • L (lp.single 2 j.1 1)) Finset.univ
      refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
      simp only [l2ProjCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hs, hcoord]
  · rfl

lemma continuous_det_truncMat (N : ℕ) {X : Type*} [TopologicalSpace X]
    (Φ : X → (L2 →L[ℂ] L2)) (hΦ : Continuous Φ) :
    Continuous (fun x => Matrix.det (truncMat N (Φ x))) := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have h1 : Continuous (fun x => Φ x (lp.single 2 j.1 1)) :=
    ((ContinuousLinearMap.apply ℂ L2 (lp.single 2 j.1 1)).continuous).comp hΦ
  exact (l2ProjCLM i.1).continuous.comp h1

lemma det_truncMat_diag0 (N : ℕ) (hN : 1 ≤ N) (w : ℂ) :
    Matrix.det (truncMat N (diag0 w)) = w := by
  have hdiag : truncMat N (diag0 w) =
      Matrix.diagonal (fun i : Fin N => if i.1 = 0 then w else 1) := by
    ext i j
    simp only [truncMat, Matrix.diagonal_apply]
    cases hi : i.1 with
    | zero =>
      rw [diag0_apply_zero, lp.single_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : j.1 ≠ 0 := fun h => hij (Fin.ext (hi.trans h.symm))
        simp [hij, hne.symm]
    | succ k =>
      rw [diag0_apply_succ, lp.single_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : j.1 ≠ k + 1 := fun h => hij (Fin.ext (hi.trans h.symm))
        simp [hij, hne.symm]
  rw [hdiag, Matrix.det_diagonal]
  let i0 : Fin N := ⟨0, hN⟩
  rw [Finset.prod_eq_single i0
    (fun j _ hj => if_neg fun h : j.1 = 0 => hj (Fin.ext h))
    (fun h => absurd (Finset.mem_univ i0) h)]
  simp [i0]

lemma exists_preimage_bound_of_surjective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : E0 →L[ℂ] F) (hsurj : Function.Surjective L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ y : F, ∃ x : E0, L x = y ∧ ‖x‖ ≤ C₀ * ‖y‖ := by
  have hU : IsOpen (L '' Metric.ball (0 : E0) 1) :=
    (L.isOpenMap hsurj) _ Metric.isOpen_ball
  have h0U : (0 : F) ∈ L '' Metric.ball (0 : E0) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero L⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨2 / η, div_pos two_pos hη, fun y => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨0, map_zero L, by simp⟩
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let sc : ℂ := ((η / (2 * ‖y‖) : ℝ) : ℂ)
    have hsc_mem : sc • y ∈ Metric.ball (0 : F) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : η / (2 * ‖y‖) * ‖y‖ = η / 2 := by field_simp
      rw [this]; exact half_lt_self hη
    obtain ⟨x₀, hx₀, hx₀y⟩ := hball hsc_mem
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    have hsc_nz : sc ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    refine ⟨sc⁻¹ • x₀, by rw [map_smul, hx₀y, inv_smul_smul₀ hsc_nz], ?_⟩
    have hinv : ‖sc⁻¹‖ = (2 / η) * ‖y‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [norm_smul, hinv]
    exact mul_le_of_le_one_right (by positivity) hx₀.le

lemma det_B1_ne_zero {N : ℕ} {C : ℝ} (hC : 0 < C) {Ψ : ℂ → (L2 →L[ℂ] L2)}
    (hNtrunc : ∀ z : ℂ, ‖Ψ z - (projN N).comp ((Ψ z).comp (projN N))‖ ≤ 1 / (2 * C))
    (hglobal : ∀ (z : ℂ) (v : L2), ‖v‖ ≤ C * ‖(Fz z + Ψ z) v‖) (z : ℂ) :
    Matrix.det (truncMat N (Fz z + (1 : ℂ) • Ψ z)) ≠ 0 := by
  intro hdet
  obtain ⟨w, hwnz, hbw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : L2 := embedFin N w
  have hproj : projN N (Fz z v + Ψ z v) = 0 := by
    have h0 := projN_apply_embedFin_eq_zero_of_mulVec (Fz z + (1 : ℂ) • Ψ z) w hbw
    rwa [one_smul] at h0
  have hcomp : Fz z v + projN N (Ψ z v) = 0 := by
    have hf : projN N (Fz z v) = Fz z v := by
      dsimp only [Fz, v]; rw [projN_diag0_comm, projN_embedFin]
    rwa [map_add, hf] at hproj
  have hTzv : (Fz z + Ψ z) v = (Ψ z - (projN N).comp ((Ψ z).comp (projN N))) v := by
    have h1 : Fz z v = -projN N (Ψ z v) := eq_neg_of_add_eq_zero_left hcomp
    have h2 : ((projN N).comp ((Ψ z).comp (projN N))) v = projN N (Ψ z v) := by
      change projN N (Ψ z (projN N v)) = projN N (Ψ z v)
      rw [projN_embedFin]
    change Fz z v + Ψ z v = Ψ z v - ((projN N).comp ((Ψ z).comp (projN N))) v
    rw [h1, h2]; abel
  have hsmall : ‖(Fz z + Ψ z) v‖ ≤ (1 / (2 * C)) * ‖v‖ := by
    rw [hTzv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hNtrunc z) (norm_nonneg v))
  have hhalf : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
    calc ‖v‖ ≤ C * ((1 / (2 * C)) * ‖v‖) :=
          (hglobal z v).trans (mul_le_mul_of_nonneg_left hsmall hC.le)
      _ = (1 / 2) * ‖v‖ := by field_simp
  have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  apply hwnz
  ext i
  have hi := congr_arg (fun u : L2 => u i.1) hv0
  simpa [v, embedFin_apply, i.2] using hi

lemma det_Bs_ne_zero {N : ℕ} {R : ℝ} (hR2 : 2 ≤ R) {Ψ : ℂ → (L2 →L[ℂ] L2)}
    (hΨR : ∀ z : ℂ, R ≤ ‖z‖ → ‖Ψ z‖ ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = R) :
    Matrix.det (truncMat N (Fz z + (s : ℂ) • Ψ z)) ≠ 0 := by
  intro hdet
  obtain ⟨w, hwnz, hbw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : L2 := embedFin N w
  have hproj : projN N (Fz z v + (s : ℂ) • Ψ z v) = 0 :=
    projN_apply_embedFin_eq_zero_of_mulVec (Fz z + (s : ℂ) • Ψ z) w hbw
  have hFv_eq : Fz z v = -(s : ℂ) • projN N (Ψ z v) := by
    have hf : projN N (Fz z v) = Fz z v := by
      dsimp only [Fz, v]; rw [projN_diag0_comm, projN_embedFin]
    rw [map_add, hf, map_smul] at hproj
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hproj
  have hlow : (3 : ℝ) / 4 * ‖v‖ ≤ ‖Fz z v‖ :=
    norm_diag0_ge (by norm_num) (by norm_num) (norm_sym_ge_three_fourths (hz.symm ▸ hR2)) v
  have hhigh : ‖Fz z v‖ ≤ (1 / 8) * ‖v‖ := by
    rw [hFv_eq, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖projN N (Ψ z v)‖ ≤ 1 * ‖Ψ z v‖ :=
          mul_le_mul hs.2 (norm_projN_le N _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖Ψ z‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ ≤ 1 * ((1 / 8) * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hΨR z (hz.symm ▸ le_rfl)) (norm_nonneg v)) zero_le_one
      _ = (1 / 8) * ‖v‖ := one_mul _
  have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  apply hwnz
  ext i
  have hi := congr_arg (fun u : L2 => u i.1) hv0
  simpa [v, embedFin_apply, i.2] using hi

noncomputable def circlePt (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma continuous_circlePt : Continuous (fun p : ℝ × ℝ => circlePt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

lemma norm_circlePt {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖circlePt r θ‖ = r := by
  simp [circlePt, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I]

lemma circlePt_two_pi (r : ℝ) : circlePt r (2 * Real.pi) = circlePt r 0 := by
  dsimp only [circlePt]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero]

lemma continuous_det_homotopy_aux (R : ℝ) {f : ℝ × ℂ → ℂ} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ =>
      if p.1 ≤ 1 / 2 then f (1, circlePt (2 * p.1 * R) p.2)
      else f (2 - 2 * p.1, circlePt R p.2)) := by
  have hc1 : Continuous (fun p : ℝ × ℝ => circlePt (2 * p.1 * R) p.2) :=
    continuous_circlePt.comp
      (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
  have hc2 : Continuous (fun p : ℝ × ℝ => circlePt R p.2) :=
    continuous_circlePt.comp (continuous_const.prodMk continuous_snd)
  have hg1 : Continuous (fun p : ℝ × ℝ => f (1, circlePt (2 * p.1 * R) p.2)) :=
    hf.comp (continuous_const.prodMk hc1)
  have hg2 : Continuous (fun p : ℝ × ℝ => f (2 - 2 * p.1, circlePt R p.2)) :=
    hf.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk hc2)
  refine Continuous.if_le hg1 hg2 continuous_fst continuous_const ?_
  intro p hp
  have hp1 : p.1 = 1 / 2 := hp
  have h1 : (2 : ℝ) * p.1 * R = R := by rw [hp1]; ring
  have h2 : (2 : ℝ) - 2 * p.1 = 1 := by rw [hp1]; norm_num
  rw [h1, h2]

lemma det_homotopy_contradiction {N : ℕ} (hN1 : 1 ≤ N) {R C : ℝ} (hR2 : 2 ≤ R) (hC : 0 < C)
    {Ψ : ℂ → (L2 →L[ℂ] L2)} (hΨcont : Continuous Ψ)
    (hΨR : ∀ z : ℂ, R ≤ ‖z‖ → ‖Ψ z‖ ≤ 1 / 8)
    (hNtrunc : ∀ z : ℂ, ‖Ψ z - (projN N).comp ((Ψ z).comp (projN N))‖ ≤ 1 / (2 * C))
    (hglobal : ∀ (z : ℂ) (v : L2), ‖v‖ ≤ C * ‖(Fz z + Ψ z) v‖) : False := by
  have hRpos : 0 < R := by linarith
  let f : ℝ × ℂ → ℂ := fun p => Matrix.det (truncMat N (Fz p.2 + (p.1 : ℂ) • Ψ p.2))
  have hf : Continuous f :=
    continuous_det_truncMat N (fun p : ℝ × ℂ => Fz p.2 + (p.1 : ℂ) • Ψ p.2)
      ((continuous_Fz.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).smul (hΨcont.comp continuous_snd)))
  let H : ℝ × ℝ → ℂ := fun p =>
    if p.1 ≤ 1 / 2 then f (1, circlePt (2 * p.1 * R) p.2)
    else f (2 - 2 * p.1, circlePt R p.2)
  refine no_nonvanishing_homotopy_const_to_winding H
    (continuous_det_homotopy_aux R hf) ?_ ?_ ?_
    (c := R / Real.sqrt (1 + R ^ 2)) (div_pos hRpos (Real.sqrt_pos.mpr (by positivity))) ?_
  · intro t ht θ _
    dsimp only [H, f]
    split_ifs with h
    · exact det_B1_ne_zero hC hNtrunc hglobal _
    · exact det_Bs_ne_zero hR2 hΨR ⟨by linarith [ht.2], by linarith [h]⟩ (norm_circlePt hRpos θ)
  · intro t _
    dsimp only [H]
    split_ifs <;> rw [circlePt_two_pi]
  · intro θ _
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h0r : (2 : ℝ) * 0 * R = 0 := by ring
    dsimp only [H]
    rw [if_pos hle, if_pos hle, h0r]
    have hc0 : circlePt 0 θ = circlePt 0 0 := by simp [circlePt]
    rw [hc0]
  · intro θ _
    have hnle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have h0 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    dsimp only [H]
    rw [if_neg hnle, h0]
    have hB0 : f (0, circlePt R θ) = Matrix.det (truncMat N (diag0 (sym (circlePt R θ)))) := by
      dsimp only [f, Fz]; rw [Complex.ofReal_zero, zero_smul, add_zero]
    rw [hB0, det_truncMat_diag0 N hN1, sym, denom, norm_circlePt hRpos θ, Complex.ofReal_div]
    dsimp only [circlePt]
    ring

theorem not_hasClosedImage_of_compact_pert (K T : BoundedOp A0) (hK : IsCompactOp K)
    (hT : ∀ (w : StdHilbertMod A0) (n : ℕ),
      (T.toFun w).1 n = (F0.toFun w).1 n + (K.toFun w).1 n)
    (hclosed : HasClosedImage T) : False := by
  obtain ⟨Ψ, hΨcont, hΨact, hΨvan, hΨtrunc⟩ := compact_fiber K hK
  let Tz : ℂ → (L2 →L[ℂ] L2) := fun z => Fz z + Ψ z
  have hTzcont : Continuous Tz := continuous_Fz.add hΨcont
  have hTact : ∀ (f : E0) (z : ℂ), toE0 (T.toFun (fromE0 f)) z = Tz z (f z) := by
    intro f z
    refine lp.ext (funext fun n => ?_)
    have hn := congr_arg (fun a : A0 => a z) (hT (fromE0 f) n)
    have hFn : (F0.toFun (fromE0 f)).1 n z = (Fz z (f z)) n := rfl
    have hKn : (K.toFun (fromE0 f)).1 n z = (Ψ z (f z)) n := by
      rw [← toE0_apply, hΨact f z]
    change (T.toFun (fromE0 f)).1 n z = (Fz z (f z)) n + (Ψ z (f z)) n
    rw [hn, ZeroAtInftyContinuousMap.add_apply, hFn, hKn]
  let Tlin : E0 →ₗ[ℂ] E0 :=
    { toFun := fun f => toE0 (T.toFun (fromE0 f))
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun z => by
        simp only [ZeroAtInftyContinuousMap.add_apply, hTact, map_add]
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun z => by
        simp only [ZeroAtInftyContinuousMap.smul_apply, hTact, map_smul, RingHom.id_apply] }
  have hTgraph : IsClosed (Tlin.graph : Set (E0 × E0)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro p q hp hq
    change (q.1, q.2) ∈ Tlin.graph
    change q.2 = Tlin q.1
    refine ZeroAtInftyContinuousMap.ext fun z => ?_
    have h1 : Tendsto (fun k => (p k).1 z) atTop (𝓝 (q.1 z)) := by
      have hf : Tendsto (fun k => (p k).1) atTop (𝓝 q.1) := continuous_fst.continuousAt.tendsto.comp hq
      rw [Metric.tendsto_atTop] at hf ⊢
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := hf ε hε
      exact ⟨k₀, fun k hk => lt_of_le_of_lt
        (by simpa [dist_eq_norm] using c0_norm_coe_le ((p k).1 - q.1) z)
        (hk₀ k hk)⟩
    have h2 : Tendsto (fun k => (p k).2 z) atTop (𝓝 (q.2 z)) := by
      have hf : Tendsto (fun k => (p k).2) atTop (𝓝 q.2) := continuous_snd.continuousAt.tendsto.comp hq
      rw [Metric.tendsto_atTop] at hf ⊢
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := hf ε hε
      exact ⟨k₀, fun k hk => lt_of_le_of_lt
        (by simpa [dist_eq_norm] using c0_norm_coe_le ((p k).2 - q.2) z)
        (hk₀ k hk)⟩
    have h3 : Tendsto (fun k => (p k).2 z) atTop (𝓝 (Tz z (q.1 z))) := by
      have := ((Tz z).continuous.tendsto (q.1 z)).comp h1
      refine this.congr fun k => ?_
      have hk : (p k).2 = Tlin (p k).1 := hp k
      rw [hk]; exact (hTact (p k).1 z).symm
    rw [tendsto_nhds_unique h2 h3, ← hTact q.1 z]; rfl
  let Tclm : E0 →L[ℂ] E0 := ⟨Tlin, Tlin.continuous_of_isClosed_graph hTgraph⟩
  have hTclm_apply : ∀ (f : E0) (z : ℂ), Tclm f z = Tz z (f z) := hTact
  let M : Submodule ℂ E0 := LinearMap.range Tclm.toLinearMap
  have hMclosed : IsClosed (M : Set E0) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose f hf using hu
    have hmem : ∀ k, T.toFun (fromE0 (f k)) ∈ Set.range T.toFun := fun k => ⟨_, rfl⟩
    have hdist : Tendsto (fun k => hDist (T.toFun (fromE0 (f k))) (fromE0 y)) atTop (𝓝 0) := by
      have : (fun k => hDist (T.toFun (fromE0 (f k))) (fromE0 y)) = (fun k => ‖u k - y‖) := by
        ext k
        rw [hDist_eq, toE0_fromE0]
        have hfk : toE0 (T.toFun (fromE0 (f k))) = u k := hf k
        rw [hfk]
      rw [this]
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hy
    obtain ⟨w, hw⟩ := hclosed _ _ hmem hdist
    refine ⟨toE0 w, ?_⟩
    change toE0 (T.toFun (fromE0 (toE0 w))) = y
    rw [fromE0_toE0, hw, toE0_fromE0]
  have : CompleteSpace M := hMclosed.completeSpace_coe
  let Tsurj : E0 →L[ℂ] M := Tclm.codRestrict M (fun f => ⟨f, rfl⟩)
  have hsurj : Function.Surjective Tsurj := by
    rintro ⟨y, f, rfl⟩; exact ⟨f, Subtype.ext rfl⟩
  obtain ⟨C₀, _, hopen⟩ := exists_preimage_bound_of_surjective (F := M) Tsurj hsurj
  let C : ℝ := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ (z₀ : ℂ) (v : L2),
      v ∈ (LinearMap.ker (Tz z₀).toLinearMap)ᗮ → ‖v‖ ≤ C * ‖Tz z₀ v‖ := by
    intro z₀ v hv
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (C * (‖v‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨r, hr, hrT⟩ := Metric.continuousAt_iff.mp hTzcont.continuousAt δ hδ
    let b : E0 := bumpVec z₀ (half_pos hr) v
    have hy_norm : ‖Tclm b‖ ≤ ‖Tz z₀ v‖ + δ * ‖v‖ := by
      rw [e0_norm_le_iff _ (by positivity)]
      intro z
      rw [hTclm_apply, bumpVec_apply, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (tentBump_nonneg z₀ (r / 2) z)]
      by_cases hz : r / 2 < ‖z - z₀‖
      · rw [tentBump_eq_zero_of_lt (half_pos hr) hz, zero_mul]; positivity
      · push Not at hz
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (tentBump_le_one z₀ (half_pos hr) z)).trans ?_
        have hdiff : ‖Tz z - Tz z₀‖ < δ := by
          simpa [dist_eq_norm] using hrT (show dist z z₀ < r by rw [dist_eq_norm]; linarith)
        calc ‖Tz z v‖ ≤ ‖Tz z₀ v‖ + ‖(Tz z - Tz z₀) v‖ := by
              have : Tz z v = Tz z₀ v + (Tz z - Tz z₀) v := by
                simp only [FunLike.coe_sub, Pi.sub_apply]; abel
              rw [this]; exact norm_add_le _ _
          _ ≤ ‖Tz z₀ v‖ + ‖Tz z - Tz z₀‖ * ‖v‖ :=
              add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖Tz z₀ v‖ + δ * ‖v‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiff.le (norm_nonneg v))
    obtain ⟨x, hx, hxnorm⟩ := hopen ⟨Tclm b, b, rfl⟩
    have hxz : Tz z₀ (x z₀) = Tz z₀ v := by
      have htx : Tclm x = Tclm b := congr_arg Subtype.val hx
      have hpt := congr_arg (fun f : E0 => f z₀) htx
      rw [hTclm_apply, hTclm_apply] at hpt
      simpa [b] using hpt
    have hker : x z₀ - v ∈ LinearMap.ker (Tz z₀).toLinearMap := by
      simp [LinearMap.mem_ker, map_sub, hxz]
    have horth : inner ℂ v (x z₀ - v) = 0 := inner_eq_zero_symm.mp (hv _ hker)
    have hv_le_xz : ‖v‖ ≤ ‖x z₀‖ := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) ?_
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (x z₀ - v) horth
      simp only [add_sub_cancel] at hpyth
      nlinarith [sq_nonneg ‖x z₀ - v‖]
    calc ‖v‖ ≤ ‖x z₀‖ := hv_le_xz
      _ ≤ ‖x‖ := c0_norm_coe_le x z₀
      _ ≤ C₀ * ‖Tclm b‖ := hxnorm
      _ ≤ C * ‖Tclm b‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ C * (‖Tz z₀ v‖ + δ * ‖v‖) := mul_le_mul_of_nonneg_left hy_norm hC.le
      _ = C * ‖Tz z₀ v‖ + ε * (‖v‖ / (‖v‖ + 1)) := by
          dsimp [δ]
          have h1 : C ≠ 0 := hC.ne'
          have h2 : ‖v‖ + 1 ≠ 0 := by positivity
          field_simp
      _ ≤ C * ‖Tz z₀ v‖ + ε := by
          have : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith [mul_le_of_le_one_right hε.le this]
  -- Clopenness of `S = { z : ℂ | ker (Tz z) = ⊥ }`
  let S : Set ℂ := { z : ℂ | LinearMap.ker (Tz z).toLinearMap = ⊥ }
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z₀ hz₀
    obtain ⟨r, hr, hrT⟩ := Metric.continuousAt_iff.mp hTzcont.continuousAt (1 / (2 * C))
      (by positivity)
    refine ⟨r, hr, fun z hz => ?_⟩
    change LinearMap.ker (Tz z).toLinearMap = ⊥
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv0 : ‖v‖ ≤ C * ‖Tz z₀ v‖ := by
      apply hbound z₀ v
      rw [hz₀]; simp
    have hdiff : ‖Tz z - Tz z₀‖ ≤ 1 / (2 * C) :=
      (by simpa [dist_eq_norm] using hrT hz : ‖Tz z - Tz z₀‖ < 1 / (2 * C)).le
    have hTzv : Tz z v = 0 := hv
    have hTz0v : ‖Tz z₀ v‖ ≤ (1 / (2 * C)) * ‖v‖ := by
      have : Tz z₀ v = -(Tz z - Tz z₀) v := by simp [hTzv]
      rw [this, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg v))
    have hhalf : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
      calc ‖v‖ ≤ C * ((1 / (2 * C)) * ‖v‖) :=
            hv0.trans (mul_le_mul_of_nonneg_left hTz0v hC.le)
        _ = (1 / 2) * ‖v‖ := by field_simp
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z₀ hz₀
    have hne : LinearMap.ker (Tz z₀).toLinearMap ≠ ⊥ := hz₀
    obtain ⟨w, hwker, hwnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r, hr, hrT⟩ := Metric.continuousAt_iff.mp hTzcont.continuousAt (1 / (2 * C))
      (by positivity)
    refine ⟨r, hr, fun z hz hzs => ?_⟩
    have hw_le : ‖w‖ ≤ C * ‖Tz z w‖ := by
      apply hbound z w
      rw [hzs]; simp
    have hdiff : ‖Tz z - Tz z₀‖ ≤ 1 / (2 * C) :=
      (by simpa [dist_eq_norm] using hrT hz : ‖Tz z - Tz z₀‖ < 1 / (2 * C)).le
    have hw0 : Tz z₀ w = 0 := hwker
    have hTzw : ‖Tz z w‖ ≤ (1 / (2 * C)) * ‖w‖ := by
      have : Tz z w = (Tz z - Tz z₀) w := by simp [hw0]
      rw [this]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg w))
    have hhalf : ‖w‖ ≤ (1 / 2) * ‖w‖ := by
      calc ‖w‖ ≤ C * ((1 / (2 * C)) * ‖w‖) :=
            hw_le.trans (mul_le_mul_of_nonneg_left hTzw hC.le)
        _ = (1 / 2) * ‖w‖ := by field_simp
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwnz
    linarith
  -- Choose `R ≥ 2` such that `‖Ψ z‖ ≤ 1/8` whenever `R ≤ ‖z‖`.
  obtain ⟨Kinf, hKinf, hKΨ⟩ := Filter.mem_cocompact.mp
    (hΨvan (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨R₀, hKR₀⟩ := hKinf.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max 2 (R₀ + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hΨR : ∀ z : ℂ, R ≤ ‖z‖ → ‖Ψ z‖ ≤ 1 / 8 := by
    intro z hz
    have hzK : z ∉ Kinf := fun h => by
      have := Metric.mem_closedBall.mp (hKR₀ h)
      rw [dist_zero_right] at this
      have : R₀ + 1 ≤ R := le_max_right _ _
      linarith
    have := hKΨ hzK
    change dist ‖Ψ z‖ 0 < 1 / 8 at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  have hRS : ((R : ℂ)) ∈ S := by
    change LinearMap.ker (Tz (R : ℂ)).toLinearMap = ⊥
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hRnorm : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hRpos]
    have hFv : (3 : ℝ) / 4 * ‖v‖ ≤ ‖Fz (R : ℂ) v‖ :=
      norm_diag0_ge (by norm_num) (by norm_num)
        (norm_sym_ge_three_fourths (hRnorm.symm ▸ hR2)) v
    have hΨv : ‖Ψ (R : ℂ) v‖ ≤ (1 / 8) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hΨR _ (hRnorm.symm ▸ le_rfl)) (norm_nonneg v))
    have hTv : Tz (R : ℂ) v = 0 := hv
    have heq : Fz (R : ℂ) v = -Ψ (R : ℂ) v := eq_neg_of_add_eq_zero_left hTv
    rw [heq, norm_neg] at hFv
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  have hSuniv : S = Set.univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨(R : ℂ), hRS⟩
  have hglobal : ∀ (z : ℂ) (v : L2), ‖v‖ ≤ C * ‖Tz z v‖ := by
    intro z v
    apply hbound z v
    have hz : z ∈ S := hSuniv ▸ Set.mem_univ z
    change v ∈ (LinearMap.ker (Tz z).toLinearMap)ᗮ
    rw [hz]; simp
  obtain ⟨N, hN1, hNtrunc⟩ := hΨtrunc (1 / (2 * C)) (by positivity)
  exact det_homotopy_contradiction hN1 hR2 hC hΨcont hΨR hNtrunc hglobal

end MO343510Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343510.main) := by
  intro hmain
  obtain ⟨K, T, hK, hT, hclosed, _, _⟩ :=
    hmain MO343510Proof.A0 MO343510Proof.isSigmaUnital_A0
      MO343510Proof.F0 MO343510Proof.isFredholmOp_F0
  exact MO343510Proof.not_hasClosedImage_of_compact_pert K T hK hT hclosed
