import OMAStatements.S_saturating_removal_ageing_hazard_monotone

-- Problem: Is mortality always increasing in the saturating-removal model of ageing?
-- Upstream: formal-conjectures statements/saturating-removal-ageing-hazard-monotone.lean:0 (declaration OMA.S_saturating_removal_ageing_hazard_monotone.main)
-- Credit: @nlhoahiep

/-!
The answer is yes: the hazard rate is nondecreasing for all parameters.

1. Discretise with mesh `Δ`: `X (k+1) = m (X k) + k * D + noise`, where
   `m x = x⁺ - Δ * β * x⁺ / (κ + x⁺)`, `D = η * Δ ^ 2`, and the noise is the scaled Brownian increment.
   The reflection sits inside `m`, so the kernels are plain Gaussian densities.
2. Let `μ k` be the sub-density of the chain killed at `c`. By induction on `k` the tilted ratio
   `μ (k+1) x * exp (-D x / v) / μ k x` is nondecreasing in `x`. The step uses total positivity of the
   Gaussian density and that both `m` and `x - m x` are nondecreasing (`ratio`).
3. So the discrete survival probabilities are log-concave (`mass_logconcave`, `mass_cross`).
4. The chain converges to the reflected path, uniformly on compact time intervals, for every `ω`
   (`conv`), and the threshold is reached almost surely (`never_null`).
5. In the limit `S (t+δ) * S s ≤ S (s+δ) * S t` for `s ≤ t` (`cont_cross`), which gives the monotone
   hazard rate (`hazard_mono`).
-/

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA

/-- Symmetrised rearrangement inequality in `ℝ≥0∞`. -/
lemma rearr {a b p q : ℝ≥0∞} (h : b ≤ a) (h' : q ≤ p) : a * q + b * p ≤ a * p + b * q := by
  obtain ⟨r, rfl⟩ := exists_add_of_le h
  obtain ⟨s, rfl⟩ := exists_add_of_le h'
  calc (b + r) * q + b * (q + s) ≤ (b + r) * q + b * (q + s) + r * s := le_self_add
    _ = (b + r) * (q + s) + b * q := by ring

lemma alg_aux {a b p q r s : ℝ≥0∞} (h : p * q ≤ r * s) :
    a * p * (b * q) ≤ b * r * (a * s) := by
  calc _ = a * b * (p * q) := by ring
    _ ≤ a * b * (r * s) := by gcongr
    _ = _ := by ring

/-- Basic composition formula (order two). -/
lemma comp2 {f g p q : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hp : Measurable p)
    (hq : Measurable q) (h1 : ∀ x y, x ≤ y → f y * g x ≤ f x * g y)
    (h2 : ∀ x y, x ≤ y → q x * p y ≤ p x * q y) :
    (∫⁻ x, f x * q x) * (∫⁻ x, g x * p x) ≤ (∫⁻ x, f x * p x) * (∫⁻ x, g x * q x) := by
  have key : ∀ x y, (f x * q x) * (g y * p y) + (f y * q y) * (g x * p x) ≤
      (f x * p x) * (g y * q y) + (f y * p y) * (g x * q x) := by
    intro x y
    rcases le_total x y with h | h
    · have := rearr (h1 x y h) (h2 x y h)
      calc _ = f x * g y * (q x * p y) + f y * g x * (p x * q y) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have := rearr (h1 y x h) (h2 y x h)
      calc _ = f y * g x * (q y * p x) + f x * g y * (p y * q x) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have prod : ∀ {F G : ℝ → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ x, ∫⁻ y, F x * G y = (∫⁻ x, F x) * ∫⁻ y, G y := by
    intro F G hF hG
    simp_rw [lintegral_const_mul _ hG]
    rw [lintegral_mul_const _ hF]
  have prod' : ∀ {F G : ℝ → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ x, ∫⁻ y, F y * G x = (∫⁻ x, F x) * ∫⁻ y, G y := by
    intro F G hF hG
    simp_rw [mul_comm (F _) (G _)]
    rw [prod hG hF, mul_comm]
  have hfq := hf.mul hq
  have hgp := hg.mul hp
  have hfp := hf.mul hp
  have hgq := hg.mul hq
  have hI : ∫⁻ x, ∫⁻ y, ((f x * q x) * (g y * p y) + (f y * q y) * (g x * p x)) ≤
      ∫⁻ x, ∫⁻ y, ((f x * p x) * (g y * q y) + (f y * p y) * (g x * q x)) :=
    lintegral_mono fun x => lintegral_mono fun y => key x y
  have split : ∀ {F G : ℝ → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ x, ∫⁻ y, (F x * G y + F y * G x) = 2 * ((∫⁻ x, F x) * ∫⁻ y, G y) := by
    intro F G hF hG
    have : ∀ x, ∫⁻ y, (F x * G y + F y * G x) = (∫⁻ y, F x * G y) + ∫⁻ y, F y * G x :=
      fun x => lintegral_add_left (hG.const_mul _) _
    simp_rw [this]
    rw [lintegral_add_left, prod hF hG, prod' hF hG, two_mul]
    simp_rw [lintegral_const_mul _ hG]
    exact hF.mul_const _
  have e1 := split hfq hgp
  have e2 := split hfp hgq
  simp only [Pi.mul_apply] at e1 e2
  rw [e1, e2] at hI
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hI

/-- Total positivity of the Gaussian density. -/
lemma gauss_tp2 (v : ℝ≥0) {a a' y y' : ℝ} (ha : a ≤ a') (hy : y ≤ y') :
    gaussianPDF a v y' * gaussianPDF a' v y ≤ gaussianPDF a v y * gaussianPDF a' v y' := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal]
  have hC : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (√(2 * Real.pi * v))⁻¹, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hC hC)
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hy)]

/-- Exponential weight. -/
noncomputable def E (D : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(D * x / v)))

lemma gauss_shift {v : ℝ≥0} (hv : v ≠ 0) (a D y : ℝ) :
    gaussianPDF (a + D) v y * E D v y =
      ENNReal.ofReal (Real.exp (-(D * a / v) - D ^ 2 / (2 * v))) * gaussianPDF a v y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDF, E]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp only [gaussianPDFReal]
  have key : Real.exp (-(y - (a + D)) ^ 2 / (2 * v)) * Real.exp (-(D * y / v)) =
      Real.exp (-(D * a / v) - D ^ 2 / (2 * v)) * Real.exp (-(y - a) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  linear_combination (√(2 * Real.pi * v))⁻¹ * key

section chain
variable (m : ℝ → ℝ) (D : ℝ) (v : ℝ≥0) (c : ℝ)

/-- Indicator of the living region. -/
noncomputable def ind (y : ℝ) : ℝ≥0∞ := (Iio c).indicator 1 y

lemma dens_exists : ∃ f : ℕ → ℝ → ℝ≥0∞, (∀ y, f 0 y = ind c y * gaussianPDF 0 v y) ∧
    ∀ k y, f (k + 1) y = ind c y * ∫⁻ x, f k x * gaussianPDF (m x + (k + 1) * D) v y :=
  ⟨fun n => Nat.rec (fun y => ind c y * gaussianPDF 0 v y)
    (fun k g y => ind c y * ∫⁻ x, g x * gaussianPDF (m x + (k + 1) * D) v y) n,
    fun _ => rfl, fun _ _ => rfl⟩

/-- Sub-density of the killed chain, taken from `dens_exists` so that it never unfolds. -/
noncomputable def dens : ℕ → ℝ → ℝ≥0∞ := (dens_exists m D v c).choose

lemma meas_ind : Measurable (ind c) := measurable_one.indicator measurableSet_Iio

variable {m}

lemma dens_zero (y : ℝ) : dens m D v c 0 y = ind c y * gaussianPDF 0 v y :=
  (dens_exists m D v c).choose_spec.1 y

lemma dens_succ (k : ℕ) (y : ℝ) : dens m D v c (k + 1) y =
    ind c y * ∫⁻ x, dens m D v c k x * gaussianPDF (m x + (k + 1) * D) v y :=
  (dens_exists m D v c).choose_spec.2 k y

lemma meas_G (hm : Measurable m) (a : ℝ) :
    Measurable fun z : ℝ × ℝ => gaussianPDF (m z.1 + a) v z.2 := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

lemma meas_G' (hm : Measurable m) (a : ℝ) :
    Measurable fun z : ℝ × ℝ => gaussianPDF (m z.2 + a) v z.1 := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

lemma meas_Gx (hm : Measurable m) (a y : ℝ) :
    Measurable fun x : ℝ => gaussianPDF (m x + a) v y := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

lemma meas_dens (hm : Measurable m) (k : ℕ) : Measurable (dens m D v c k) := by
  induction k with
  | zero =>
      rw [funext (dens_zero D v c)]
      exact (meas_ind c).mul (measurable_gaussianPDF _ _)
  | succ k ih =>
      have e : dens m D v c (k + 1) = fun y => ind c y *
          ∫⁻ x, dens m D v c k x * gaussianPDF (m x + (k + 1) * D) v y :=
        funext (dens_succ D v c k)
      rw [e]
      refine (meas_ind c).mul ?_
      have : Measurable fun z : ℝ × ℝ =>
          dens m D v c k z.2 * gaussianPDF (m z.2 + (k + 1) * D) v z.1 :=
        (ih.comp measurable_snd).mul (meas_G' v hm _)
      exact this.lintegral_prod_right'

variable {v} {D}

lemma dens_succ_E (hm : Measurable m) (hv : v ≠ 0) (k : ℕ) (y : ℝ) :
    dens m D v c (k + 1) y * E D v y = ind c y * ∫⁻ x, (dens m D v c k x *
      ENNReal.ofReal (Real.exp (-(D * (m x + k * D) / v) - D ^ 2 / (2 * v)))) *
        gaussianPDF (m x + k * D) v y := by
  have hmeas : Measurable fun x => dens m D v c k x * gaussianPDF (m x + (k + 1) * D) v y :=
    (meas_dens D v c hm k).mul (meas_Gx v hm _ y)
  rw [dens_succ, mul_assoc, ← lintegral_mul_const _ hmeas]
  congr 1
  refine lintegral_congr fun x => ?_
  have : m x + (k + 1) * D = (m x + k * D) + D := by ring
  rw [this, mul_assoc, gauss_shift hv, mul_assoc]

/-- The likelihood ratio of consecutive killed laws, tilted by `E`, is nondecreasing. -/
lemma ratio (hm : Measurable m) (hv : v ≠ 0) (hD : 0 ≤ D) (hmono : Monotone m)
    (hm0 : ∀ x, 0 ≤ m x) (hsub : Monotone fun x => x - m x) :
    ∀ k x y, x ≤ y → dens m D v c k y * (dens m D v c (k + 1) x * E D v x) ≤
      dens m D v c k x * (dens m D v c (k + 1) y * E D v y) := by
  intro k
  induction k with
  | zero =>
    intro x y hxy
    rw [dens_succ_E c hm hv, dens_succ_E c hm hv]
    have hW : Measurable fun x => dens m D v c 0 x *
        ENNReal.ofReal (Real.exp (-(D * (m x + (0:ℕ) * D) / v) - D ^ 2 / (2 * v))) :=
      (meas_dens D v c hm 0).mul (by fun_prop)
    have hG : ∀ y, Measurable fun x => gaussianPDF (m x + (0:ℕ) * D) v y := fun y =>
      meas_Gx v hm _ y
    have hWG : ∀ y, Measurable fun u => (dens m D v c 0 u *
        ENNReal.ofReal (Real.exp (-(D * (m u + (0:ℕ) * D) / v) - D ^ 2 / (2 * v)))) *
          gaussianPDF (m u + (0:ℕ) * D) v y := fun y => hW.mul (hG y)
    rw [dens_zero D v c y, dens_zero D v c x]
    calc _ = ind c x * ind c y * (gaussianPDF 0 v y * ∫⁻ u, (dens m D v c 0 u *
        ENNReal.ofReal (Real.exp (-(D * (m u + (0:ℕ) * D) / v) - D ^ 2 / (2 * v)))) *
          gaussianPDF (m u + (0:ℕ) * D) v x) := by ring
      _ ≤ ind c x * ind c y * (gaussianPDF 0 v x * ∫⁻ u, (dens m D v c 0 u *
        ENNReal.ofReal (Real.exp (-(D * (m u + (0:ℕ) * D) / v) - D ^ 2 / (2 * v)))) *
          gaussianPDF (m u + (0:ℕ) * D) v y) := by
          gcongr ind c x * ind c y * ?_
          rw [← lintegral_const_mul _ (hWG x), ← lintegral_const_mul _ (hWG y)]
          refine lintegral_mono fun u => ?_
          have := gauss_tp2 v (a := 0) (a' := m u + (0:ℕ) * D) (by simpa using hm0 u) hxy
          rw [mul_left_comm, mul_left_comm (gaussianPDF 0 v x)]
          gcongr
      _ = _ := by ring
  | succ k ih =>
    intro x y hxy
    rw [dens_succ_E c hm hv, dens_succ_E c hm hv]
    set W : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (Real.exp (-(D * (m x + (k + 1 : ℕ) * D) / v) - D ^ 2 / (2 * v))) with hWdef
    have hWm : Measurable W := by fun_prop
    have hG : ∀ y, Measurable fun x => gaussianPDF (m x + (k + 1 : ℕ) * D) v y := fun y =>
      meas_Gx v hm _ y
    -- the tilted ratio stays monotone
    have h1 : ∀ x y, x ≤ y → dens m D v c k y * (dens m D v c (k + 1) x * W x) ≤
        dens m D v c k x * (dens m D v c (k + 1) y * W y) := by
      intro x y hxy
      set K : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
        (Real.exp (D * (x - m x) / v - D * ((k + 1 : ℕ) * D) / v - D ^ 2 / (2 * v))) with hK
      have hWK : ∀ x, W x = E D v x * K x := by
        intro x
        simp only [hWdef, hK, E]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      have hKm : K x ≤ K y := by
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 _)
        have : x - m x ≤ y - m y := hsub hxy
        gcongr
      rw [hWK, hWK]
      calc _ = dens m D v c k y * (dens m D v c (k + 1) x * E D v x) * K x := by ring
        _ ≤ dens m D v c k x * (dens m D v c (k + 1) y * E D v y) * K y :=
            mul_le_mul' (ih x y hxy) hKm
        _ = _ := by ring
    have h2 : ∀ u w, u ≤ w → gaussianPDF (m u + (k + 1 : ℕ) * D) v y *
        gaussianPDF (m w + (k + 1 : ℕ) * D) v x ≤ gaussianPDF (m u + (k + 1 : ℕ) * D) v x *
        gaussianPDF (m w + (k + 1 : ℕ) * D) v y := by
      intro u w huw
      exact gauss_tp2 v (by linarith [hmono huw]) hxy
    have := comp2 (meas_dens D v c hm k) ((meas_dens D v c hm (k + 1)).mul hWm) (hG x) (hG y)
      h1 h2
    simp only [Pi.mul_apply] at this
    have hd : ∀ y, dens m D v c (k + 1) y = ind c y * ∫⁻ x, dens m D v c k x *
        gaussianPDF (m x + (k + 1 : ℕ) * D) v y := by
      intro y; rw [dens_succ]; push_cast; rfl
    rw [hd y, hd x]
    exact alg_aux this

lemma ratio' (hm : Measurable m) (hv : v ≠ 0) (hD : 0 ≤ D) (hmono : Monotone m)
    (hm0 : ∀ x, 0 ≤ m x) (hsub : Monotone fun x => x - m x) (k : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    dens m D v c k y * dens m D v c (k + 1) x ≤ dens m D v c k x * dens m D v c (k + 1) y := by
  have h := ratio c hm hv hD hmono hm0 hsub k x y hxy
  have hE : E D v y ≤ E D v x := by
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 _)
    gcongr
  have hE0 : E D v x ≠ 0 := by simp [E, Real.exp_pos]
  have hEt : E D v x ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_left hE0 hEt).1 ?_
  calc _ = dens m D v c k y * (dens m D v c (k + 1) x * E D v x) := by ring
    _ ≤ _ := h
    _ ≤ dens m D v c k x * (dens m D v c (k + 1) y * E D v x) := by gcongr
    _ = _ := by ring

end chain
end SRA

end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA

section chain
variable {m : ℝ → ℝ} {D : ℝ} {v : ℝ≥0} (c : ℝ)

/-- Total mass of the killed law. -/
noncomputable def mass (m : ℝ → ℝ) (D : ℝ) (v : ℝ≥0) (c : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, dens m D v c k x

/-- One-step survival probability from mean `a`. -/
noncomputable def H (v : ℝ≥0) (c a : ℝ) : ℝ≥0∞ := ∫⁻ y, ind c y * gaussianPDF a v y

lemma H_eq (hv : v ≠ 0) (a : ℝ) : H v c a = gaussianReal 0 v (Iio (c - a)) := by
  have h1 : H v c a = gaussianReal a v (Iio c) := by
    rw [gaussianReal_apply _ hv, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Iio c <;> simp [ind, hy]
  have h2 : gaussianReal a v = (gaussianReal 0 v).map (· + a) := by
    rw [gaussianReal_map_add_const]; simp
  rw [h1, h2, Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext y
  simp [lt_sub_iff_add_lt]

lemma H_anti (hv : v ≠ 0) : Antitone (H v c) := by
  intro a b hab
  rw [H_eq c hv, H_eq c hv]
  exact measure_mono (Iio_subset_Iio (by linarith))

lemma mass_succ (hm : Measurable m) (k : ℕ) :
    mass m D v c (k + 1) = ∫⁻ x, dens m D v c k x * H v c (m x + (k + 1) * D) := by
  have hd := meas_dens D v c hm k
  have hi := meas_ind c
  have h1 : ∀ y, dens m D v c (k + 1) y =
      ∫⁻ x, ind c y * (dens m D v c k x * gaussianPDF (m x + (k + 1) * D) v y) := by
    intro y
    rw [lintegral_const_mul]
    · rw [dens_succ]
    · exact hd.mul (meas_Gx v hm _ y)
  unfold mass
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    unfold H
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun y => by ring
    · exact hi.mul (measurable_gaussianPDF _ _)
  · refine Measurable.aemeasurable ?_
    exact (hi.comp measurable_fst).mul ((hd.comp measurable_snd).mul (meas_G' v hm _))

lemma mass_logconcave (hm : Measurable m) (hv : v ≠ 0) (hD : 0 ≤ D) (hmono : Monotone m)
    (hm0 : ∀ x, 0 ≤ m x) (hsub : Monotone fun x => x - m x) (k : ℕ) :
    mass m D v c k * mass m D v c (k + 2) ≤ mass m D v c (k + 1) * mass m D v c (k + 1) := by
  have hHm : Measurable fun x => H v c (m x + (k + 1) * D) :=
    (H_anti c hv).measurable.comp (hm.add_const _)
  have hc := comp2 (meas_dens D v c hm k) (meas_dens D v c hm (k + 1)) hHm
    (measurable_const (a := (1:ℝ≥0∞))) (ratio' c hm hv hD hmono hm0 hsub k) (by
      intro x y hxy
      simp only [one_mul, mul_one]
      exact H_anti c hv (by linarith [hmono hxy]))
  simp only [mul_one] at hc
  calc _ ≤ mass m D v c k * ∫⁻ x, dens m D v c (k + 1) x * H v c (m x + (k + 1) * D) := by
        gcongr
        rw [mass_succ c hm (k + 1)]
        refine lintegral_mono fun x => ?_
        gcongr
        apply H_anti c hv
        push_cast
        nlinarith
    _ ≤ _ := hc
    _ = _ := by rw [← mass_succ c hm k]; rfl

lemma mass_anti (hm : Measurable m) (hv : v ≠ 0) (k : ℕ) :
    mass m D v c (k + 1) ≤ mass m D v c k := by
  rw [mass_succ c hm k]
  refine lintegral_mono fun x => ?_
  calc _ ≤ dens m D v c k x * 1 := by
        gcongr
        rw [H_eq c hv]
        exact prob_le_one
    _ = _ := mul_one _

lemma mass_le_one (hm : Measurable m) (hv : v ≠ 0) (k : ℕ) : mass m D v c k ≤ 1 := by
  induction k with
  | zero =>
    have : mass m D v c 0 = H v c 0 := by
      unfold mass H; exact lintegral_congr fun y => dens_zero D v c y
    rw [this]
    rw [H_eq c hv]; exact prob_le_one
  | succ k ih => exact (mass_anti c hm hv k).trans ih

lemma mass_cross_one (hm : Measurable m) (hv : v ≠ 0) (hD : 0 ≤ D) (hmono : Monotone m)
    (hm0 : ∀ x, 0 ≤ m x) (hsub : Monotone fun x => x - m x) (i n : ℕ) :
    mass m D v c (i + n + 1) * mass m D v c i ≤ mass m D v c (i + 1) * mass m D v c (i + n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h0 : mass m D v c (i + n) = 0
    · have h1 : mass m D v c (i + n + 1) = 0 :=
        le_antisymm ((mass_anti c hm hv _).trans h0.le) bot_le
      have h2 : mass m D v c (i + (n + 1) + 1) = 0 :=
        le_antisymm ((mass_anti c hm hv _).trans h1.le) bot_le
      rw [h2, zero_mul]; exact bot_le
    · have hT : mass m D v c (i + n) ≠ ⊤ :=
        ((mass_le_one c hm hv _).trans_lt ENNReal.one_lt_top).ne
      refine (ENNReal.mul_le_mul_iff_right h0 hT).1 ?_
      have hl := mass_logconcave c hm hv hD hmono hm0 hsub (i + n)
      calc mass m D v c (i + n) * (mass m D v c (i + (n + 1) + 1) * mass m D v c i)
          = (mass m D v c (i + n) * mass m D v c (i + n + 2)) * mass m D v c i := by
            rw [mul_assoc]; rfl
        _ ≤ (mass m D v c (i + n + 1) * mass m D v c (i + n + 1)) * mass m D v c i := by gcongr
        _ = mass m D v c (i + n + 1) * (mass m D v c (i + n + 1) * mass m D v c i) := by ring
        _ ≤ mass m D v c (i + n + 1) * (mass m D v c (i + 1) * mass m D v c (i + n)) := by gcongr
        _ = mass m D v c (i + n) * (mass m D v c (i + 1) * mass m D v c (i + (n + 1))) := by
            rw [← add_assoc]; ring

/-- Discrete statement: survival over a further block of `N` steps is less likely later on. -/
lemma mass_cross (hm : Measurable m) (hv : v ≠ 0) (hD : 0 ≤ D) (hmono : Monotone m)
    (hm0 : ∀ x, 0 ≤ m x) (hsub : Monotone fun x => x - m x) {i j : ℕ} (hij : i ≤ j) (N : ℕ) :
    mass m D v c (j + N) * mass m D v c i ≤ mass m D v c (i + N) * mass m D v c j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction N with
  | zero => simp only [add_zero]; rw [mul_comm]
  | succ N ih =>
    by_cases h0 : mass m D v c (i + N) = 0
    · have h1 : mass m D v c (i + n + (N + 1)) = 0 := by
        have hanti : Antitone (mass m D v c) := antitone_nat_of_succ_le (mass_anti c hm hv)
        exact le_antisymm ((hanti (by omega)).trans h0.le) bot_le
      rw [h1, zero_mul]; exact bot_le
    · have hT : mass m D v c (i + N) ≠ ⊤ :=
        ((mass_le_one c hm hv _).trans_lt ENNReal.one_lt_top).ne
      refine (ENNReal.mul_le_mul_iff_right h0 hT).1 ?_
      have h1 := mass_cross_one c hm hv hD hmono hm0 hsub (i + N) n
      have e : i + n + (N + 1) = i + N + n + 1 := by ring
      have e' : i + n + N = i + N + n := by ring
      rw [e'] at ih
      rw [e, ← add_assoc]
      calc _ = (mass m D v c (i + N + n + 1) * mass m D v c (i + N)) * mass m D v c i := by ring
        _ ≤ (mass m D v c (i + N + 1) * mass m D v c (i + N + n)) * mass m D v c i := by gcongr
        _ = mass m D v c (i + N + 1) * (mass m D v c (i + N + n) * mass m D v c i) := by ring
        _ ≤ mass m D v c (i + N + 1) * (mass m D v c (i + N) * mass m D v c (i + n)) := by gcongr
        _ = _ := by ring
end chain
end SRA

end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA

/-- The Euler chain driven by the noise sequence `z`. -/
noncomputable def chain (m : ℝ → ℝ) (D : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => m (chain m D z k) + k * D + z k

lemma chain_congr (m : ℝ → ℝ) (D : ℝ) {z z' : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, z i = z' i) :
    chain m D z k = chain m D z' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chain]
    rw [ih fun i hi => h i (by omega), h k (by omega)]

lemma meas_chain {m : ℝ → ℝ} (hm : Measurable m) (D : ℝ) (k : ℕ) :
    Measurable fun z : ℕ → ℝ => chain m D z k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [chain]
    exact ((hm.comp ih).add_const _).add (measurable_pi_apply k)

lemma lcm2 (r : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    r * ∫⁻ x, f x * g x = ∫⁻ x, r * (f x * g x) :=
  (lintegral_const_mul r (hf.mul hg)).symm

/-- Indicator that the chain stays below `c` at steps `1, …, k + 1`. -/
noncomputable def al (m : ℝ → ℝ) (D c : ℝ) (k : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range (k + 1), ind c (chain m D z (i + 1))

lemma meas_al {m : ℝ → ℝ} (hm : Measurable m) (D c : ℝ) (k : ℕ) : Measurable (al m D c k) := by
  unfold al
  exact Finset.measurable_prod _ fun i _ => (meas_ind c).comp (meas_chain hm D (i + 1))

lemma al_congr (m : ℝ → ℝ) (D c : ℝ) {z z' : ℕ → ℝ} {k : ℕ} (h : ∀ i < k + 1, z i = z' i) :
    al m D c k z = al m D c k z' := by
  unfold al
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [chain_congr m D (k := i + 1) fun j hj => h j (by have := Finset.mem_range.1 hi; omega)]

lemma gauss_int {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (a + z) ∂gaussianReal 0 v = ∫⁻ y, g y * gaussianPDF a v y := by
  have h2 : gaussianReal a v = (gaussianReal 0 v).map (a + ·) := by
    rw [gaussianReal_map_const_add]; simp
  rw [← lintegral_map (f := g) (g := fun z => a + z) hg (by fun_prop), ← h2,
    gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  refine lintegral_congr fun y => ?_
  simp [mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma law_chain {m : ℝ → ℝ} (hm : Measurable m) (hm0 : m 0 = 0) (D c : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable (ξ k)) (hi : iIndepFun ξ P)
    (hl : ∀ k, P.map (ξ k) = gaussianReal 0 v) (k : ℕ) :
    ∀ h : ℝ → ℝ≥0∞, Measurable h →
      ∫⁻ ω, al m D c k (fun i => ξ i ω) * h (chain m D (fun i => ξ i ω) (k + 1)) ∂P =
        ∫⁻ x, dens m D v c k x * h x := by
  have hξ' : Measurable fun ω => fun i => ξ i ω := measurable_pi_lambda _ hξ
  induction k with
  | zero =>
    intro h hh
    have e : ∀ ω, al m D c 0 (fun i => ξ i ω) * h (chain m D (fun i => ξ i ω) (0 + 1)) =
        (fun y => ind c y * h y) (0 + ξ 0 ω) := by
      intro ω
      simp [al, chain, hm0]
    simp_rw [e]
    have hg : Measurable fun y => ind c y * h y := (meas_ind c).mul hh
    have := lintegral_map (μ := P) (f := fun z => (fun y => ind c y * h y) (0 + z)) (g := ξ 0)
      (hg.comp (by fun_prop)) (hξ 0)
    rw [← this, hl 0, gauss_int hv 0 hg]
    refine lintegral_congr fun y => ?_
    rw [dens_zero]; ring
  | succ k ih =>
    intro h hh
    set g : ℝ → ℝ≥0∞ := fun y => ind c y * h y with hgdef
    have hg : Measurable g := (meas_ind c).mul hh
    set U : Ω → ℝ≥0∞ × ℝ := fun ω =>
      (al m D c k (fun i => ξ i ω), chain m D (fun i => ξ i ω) (k + 1)) with hU
    have hUm : Measurable U :=
      ((meas_al hm D c k).comp hξ').prodMk ((meas_chain hm D (k + 1)).comp hξ')
    -- independence of the past and the next noise
    have hind : IndepFun U (ξ (k + 1)) P := by
      have h0 := hi.indepFun_finset (Finset.range (k + 1)) {k + 1} (by simp) hξ
      let ext : (Finset.range (k + 1) → ℝ) → ℕ → ℝ :=
        fun w i => if hi : i ∈ Finset.range (k + 1) then w ⟨i, hi⟩ else 0
      have hext : Measurable ext := by
        refine measurable_pi_lambda _ fun i => ?_
        by_cases hi : i ∈ Finset.range (k + 1)
        · simp only [ext, hi, dif_pos]; exact measurable_pi_apply _
        · simp only [ext, hi, dif_neg, not_false_eq_true]; exact measurable_const
      have h1 := h0.comp (φ := fun w => (al m D c k (ext w), chain m D (ext w) (k + 1)))
        (ψ := fun w => w ⟨k + 1, by simp⟩)
        (((meas_al hm D c k).comp hext).prodMk ((meas_chain hm D (k + 1)).comp hext))
        (measurable_pi_apply (X := fun _ : ({k + 1} : Finset ℕ) => ℝ) ⟨k + 1, by simp⟩)
      have e1 : U = (fun w => (al m D c k (ext w), chain m D (ext w) (k + 1))) ∘
          fun a (i : Finset.range (k + 1)) => ξ i a := by
        funext ω
        have he : ∀ i < k + 1, ξ i ω = ext (fun i : Finset.range (k + 1) => ξ i ω) i := by
          intro i hi
          have hi' : i ∈ Finset.range (k + 1) := Finset.mem_range.2 hi
          simp only [ext, hi', dif_pos]
        simp only [hU, Function.comp]
        rw [al_congr m D c he, chain_congr m D he]
      rw [e1]
      exact h1
    have hmap := hind.map_prod_eq_prod_map_map hUm.aemeasurable (hξ (k + 1)).aemeasurable
    set G : (ℝ≥0∞ × ℝ) × ℝ → ℝ≥0∞ :=
      fun p => p.1.1 * g ((m p.1.2 + (k + 1 : ℕ) * D) + p.2) with hG
    have hGm : Measurable G := by
      refine (measurable_fst.comp measurable_fst).mul (hg.comp ?_)
      exact ((hm.comp (measurable_snd.comp measurable_fst)).add_const _).add measurable_snd
    have e : ∀ ω, al m D c (k + 1) (fun i => ξ i ω) *
        h (chain m D (fun i => ξ i ω) (k + 1 + 1)) = G (U ω, ξ (k + 1) ω) := by
      intro ω
      simp only [hG, hU, hgdef]
      have e2 : al m D c (k + 1) (fun i => ξ i ω) = al m D c k (fun i => ξ i ω) *
          ind c (chain m D (fun i => ξ i ω) (k + 1 + 1)) := by
        unfold al; rw [Finset.prod_range_succ]
      rw [e2, mul_assoc]
      rfl
    simp_rw [e]
    rw [← lintegral_map (μ := P) (f := G) (g := fun ω => (U ω, ξ (k + 1) ω)) hGm
      (hUm.prodMk (hξ (k + 1))), hmap, hl (k + 1), lintegral_prod _ hGm.aemeasurable]
    set h' : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, g y * gaussianPDF (m x + (k + 1) * D) v y with hh'
    have hh'm : Measurable h' := by
      have : Measurable fun z : ℝ × ℝ => g z.2 * gaussianPDF (m z.1 + (k + 1) * D) v z.2 :=
        (hg.comp measurable_snd).mul (meas_G v hm _)
      exact this.lintegral_prod_right'
    have e3 : ∀ p : ℝ≥0∞ × ℝ, ∫⁻ z, G (p, z) ∂gaussianReal 0 v = p.1 * h' p.2 := by
      intro p
      simp only [hG, hh']
      have hgs : Measurable fun z => g (m p.2 + (k + 1 : ℕ) * D + z) :=
        hg.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul _ hgs, gauss_int hv _ hg]
      push_cast
      rfl
    simp_rw [e3]
    have hfin : Measurable fun x : ℝ≥0∞ × ℝ => x.1 * h' x.2 :=
      measurable_fst.mul (hh'm.comp measurable_snd)
    rw [lintegral_map hfin hUm]
    simp only [hU]
    rw [ih h' hh'm]
    -- Tonelli
    have hd := meas_dens D v c hm k
    simp only [hh']
    have e4 : ∀ x, dens m D v c k x * ∫⁻ y, g y * gaussianPDF (m x + (k + 1) * D) v y =
        ∫⁻ y, dens m D v c k x * (g y * gaussianPDF (m x + (k + 1) * D) v y) := by
      intro x
      exact lcm2 _ hg (measurable_gaussianPDF _ _)
    simp_rw [e4]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => ?_
      rw [dens_succ, mul_right_comm, lcm2 _ hd (meas_Gx v hm _ y)]
      refine lintegral_congr fun x => ?_
      simp only [hgdef]
      ring
    · refine Measurable.aemeasurable ?_
      exact (hd.comp measurable_fst).mul ((hg.comp measurable_snd).mul (meas_G v hm _))

/-- The chain stays below `c` up to step `n`. -/
def Alive (m : ℝ → ℝ) (D c : ℝ) (n : ℕ) (z : ℕ → ℝ) : Prop := ∀ i ≤ n, chain m D z i < c

lemma meas_alive {m : ℝ → ℝ} (hm : Measurable m) (D c : ℝ) (n : ℕ) :
    MeasurableSet {z | Alive m D c n z} := by
  have : {z | Alive m D c n z} = ⋂ i, ⋂ _ : i ≤ n, {z | chain m D z i < c} := by
    ext z; simp [Alive]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (meas_chain hm D i) measurable_const

open Classical in
lemma al_eq (m : ℝ → ℝ) (D : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) (z : ℕ → ℝ) :
    al m D c k z = {z | Alive m D c (k + 1) z}.indicator 1 z := by
  by_cases h : Alive m D c (k + 1) z
  · rw [indicator_of_mem (by exact h)]
    unfold al
    refine Finset.prod_eq_one fun i hi => ?_
    have := h (i + 1) (by have := Finset.mem_range.1 hi; omega)
    simp [ind, this]
  · rw [indicator_of_notMem (by exact h)]
    unfold Alive at h
    push Not at h
    obtain ⟨i, hi, hci⟩ := h
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
      cases i with
      | zero => simp only [chain] at hci; linarith
      | succ j => exact ⟨j, rfl⟩
    unfold al
    refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : j < k + 1)) ?_
    simp [ind, hci]

lemma prob_alive {m : ℝ → ℝ} (hm : Measurable m) (hm0 : m 0 = 0) (D : ℝ) {c : ℝ} (hc : 0 < c)
    {v : ℝ≥0} (hv : v ≠ 0) {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) (hi : iIndepFun ξ P)
    (hl : ∀ k, P.map (ξ k) = gaussianReal 0 v) (k : ℕ) :
    NullMeasurableSet {ω | Alive m D c k (fun i => ξ i ω)} P ∧
    P {ω | Alive m D c (k + 1) (fun i => ξ i ω)} = mass m D v c k := by
  set ξ' : ℕ → Ω → ℝ := fun k => (hξ k).mk (ξ k)
  have hξ' : ∀ k, Measurable (ξ' k) := fun k => (hξ k).measurable_mk
  have hae : ∀ k, ξ k =ᵐ[P] ξ' k := fun k => (hξ k).ae_eq_mk
  have hall : ∀ᵐ ω ∂P, ∀ k, ξ k ω = ξ' k ω := ae_all_iff.2 hae
  have hms : ∀ k, MeasurableSet {ω | Alive m D c k (fun i => ξ' i ω)} := fun k =>
    (measurable_pi_lambda _ hξ') (meas_alive hm D c k)
  have hsets : ∀ k, {ω | Alive m D c k (fun i => ξ i ω)} =ᵐ[P]
      {ω | Alive m D c k (fun i => ξ' i ω)} := by
    intro k
    filter_upwards [hall] with ω hω
    have : (fun i => ξ i ω) = fun i => ξ' i ω := funext hω
    show Alive m D c k (fun i => ξ i ω) = Alive m D c k (fun i => ξ' i ω)
    rw [this]
  refine ⟨((hms k).nullMeasurableSet).congr (hsets k).symm, ?_⟩
  rw [measure_congr (hsets (k + 1))]
  have hi' : iIndepFun ξ' P := hi.congr hae
  have hl' : ∀ k, P.map (ξ' k) = gaussianReal 0 v := fun k => by
    rw [← hl k]; exact (Measure.map_congr (hae k)).symm
  have := law_chain hm hm0 D c hv hξ' hi' hl' k (fun _ => 1) measurable_const
  simp only [mul_one] at this
  unfold mass
  rw [← this, ← lintegral_indicator_one (hms (k + 1))]
  refine lintegral_congr fun ω => ?_
  rw [al_eq m D hc]
  rfl

end SRA

end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA

/-- Removal rate. -/
noncomputable def rem (β κ x : ℝ) : ℝ := β * x / (κ + x)

lemma rem_eq {β κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) : rem β κ x = β - β * κ / (κ + x) := by
  unfold rem
  have : κ + x ≠ 0 := by positivity
  field_simp
  ring

lemma rem_lip {β κ x y : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ rem β κ y - rem β κ x ∧ rem β κ y - rem β κ x ≤ β / κ * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : 0 < κ + x := by positivity
  have h2 : 0 < κ + y := by positivity
  have e : rem β κ y - rem β κ x = β * κ * (y - x) / ((κ + x) * (κ + y)) := by
    unfold rem; field_simp; ring
  rw [e]
  have h3 : 0 ≤ y - x := sub_nonneg.2 hxy
  refine ⟨by positivity, ?_⟩
  have e2 : β / κ * (y - x) = β * κ * (y - x) / (κ * κ) := by field_simp
  rw [e2]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_nonneg hx hy, mul_nonneg hκ.le hx, mul_nonneg hκ.le hy]

lemma rem_lip_abs {β κ x y : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |rem β κ y - rem β κ x| ≤ β / κ * |y - x| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := rem_lip hβ hκ hx h
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h)]
  · obtain ⟨h1, h2⟩ := rem_lip hβ hκ hy h
    rw [abs_sub_comm, abs_sub_comm y x]
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h)]

/-- One Euler step with projection at the start of the step. -/
noncomputable def stp (β κ Δ x : ℝ) : ℝ := max x 0 - Δ * rem β κ (max x 0)

lemma stp_mono {β κ Δ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hΔ : 0 ≤ Δ) (hs : Δ * (β / κ) ≤ 1) :
    Monotone (stp β κ Δ) := by
  intro x y hxy
  have h : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
  obtain ⟨_, h2⟩ := rem_lip hβ hκ (le_max_right x 0) h
  unfold stp
  have h3 : 0 ≤ max y 0 - max x 0 := sub_nonneg.2 h
  nlinarith [mul_le_mul_of_nonneg_left h2 hΔ, mul_le_mul_of_nonneg_right hs h3]

lemma stp_sub_mono {β κ Δ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hΔ : 0 ≤ Δ) :
    Monotone fun x => x - stp β κ Δ x := by
  intro x y hxy
  have h : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
  obtain ⟨h1, _⟩ := rem_lip hβ hκ (le_max_right x 0) h
  have h4 : x - max x 0 ≤ y - max y 0 := by
    rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
      simp [a, b] <;> linarith
  simp only [stp]
  nlinarith [mul_nonneg hΔ h1]

lemma stp_zero {β κ Δ : ℝ} : stp β κ Δ 0 = 0 := by simp [stp, rem]

lemma stp_neg {β κ Δ x : ℝ} (hx : x ≤ 0) : stp β κ Δ x = 0 := by simp [stp, rem, hx]

lemma stp_nonneg {β κ Δ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hΔ : 0 ≤ Δ) (hs : Δ * (β / κ) ≤ 1)
    (x : ℝ) : 0 ≤ stp β κ Δ x := by
  rcases le_total x 0 with h | h
  · rw [stp_neg h]
  · rw [← stp_zero (β := β) (κ := κ) (Δ := Δ)]; exact stp_mono hβ hκ hΔ hs h

/-- The deterministic (pathwise) content of the reflected equation. -/
structure Path (η β κ : ℝ) (w x l : ℝ → ℝ) : Prop where
  cont : Continuous x
  init : x 0 = 0
  monoL : MonotoneOn l (Ici 0)
  flatL : ∀ s t, 0 ≤ s → s ≤ t → (∀ u ∈ Icc s t, 0 < x u) → l s = l t
  nonneg : ∀ t, 0 ≤ t → 0 ≤ x t
  integ : ∀ t, IntervalIntegrable (fun s => η * s - β * x s / (κ + x s)) volume 0 t
  eq : ∀ t, 0 ≤ t → x t = (∫ s in (0:ℝ)..t, (η * s - β * x s / (κ + x s))) + w t + l t

variable {η β κ : ℝ} {w x l : ℝ → ℝ}

/-- Error of the Euler scheme over one step. -/
lemma step_err (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (h : Path η β κ w x l) {a Δ e y : ℝ}
    (ha : 0 ≤ a) (hΔ : 0 < Δ) 
    (hosc : ∀ s ∈ Icc a (a + Δ), ∀ u ∈ Icc a (a + Δ), |x s - x u| ≤ e) (hy : 0 ≤ y) :
    |max (y + Δ * (η * a - rem β κ y) + (w (a + Δ) - w a)) 0 - x (a + Δ)| ≤
      max e (|y - x a| + Δ * (η * Δ + β / κ * (|y - x a| + e))) := by
  have hbk : 0 < β / κ := by positivity
  have he : 0 ≤ e := 
    (abs_nonneg _).trans (hosc a ⟨le_rfl, by linarith⟩ a ⟨le_rfl, by linarith⟩)
  have hb : 0 ≤ a + Δ := by linarith
  set f : ℝ → ℝ := fun s => η * s - β * x s / (κ + x s) with hf
  set I : ℝ := ∫ s in a..(a + Δ), f s with hI
  have hdiff : x (a + Δ) = x a + I + (w (a + Δ) - w a) + (l (a + Δ) - l a) := by
    have e1 := h.eq _ hb
    have e2 := h.eq _ ha
    have e3 : (∫ s in (0:ℝ)..(a + Δ), f s) - (∫ s in (0:ℝ)..a, f s) = I :=
      intervalIntegral.integral_interval_sub_left (h.integ _) (h.integ _)
    simp only [hf] at e3
    linarith
  have hr : |Δ * (η * a - rem β κ y) - I| ≤ Δ * (η * Δ + β / κ * (|y - x a| + e)) := by
    have hint : IntervalIntegrable f volume a (a + Δ) := (h.integ a).symm.trans (h.integ _)
    have e1 : I - Δ * (η * a - rem β κ y) =
        ∫ s in a..(a + Δ), (f s - (η * a - rem β κ y)) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [hI]
    rw [abs_sub_comm, e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + Δ)
      (f := fun s => f s - (η * a - rem β κ y)) (C := η * Δ + β / κ * (|y - x a| + e)) (by
        intro s hs
        rw [uIoc_of_le (by linarith)] at hs
        have hs' : s ∈ Icc a (a + Δ) := ⟨hs.1.le, hs.2⟩
        have hxs := h.nonneg s (by linarith [hs.1])
        have h1 := rem_lip_abs hβ hκ hxs hy
        have h2 : |y - x s| ≤ |y - x a| + e := by
          calc |y - x s| = |(y - x a) - (x s - x a)| := by ring_nf
            _ ≤ |y - x a| + |x s - x a| := abs_sub _ _
            _ ≤ _ := by linarith [hosc s hs' a ⟨le_rfl, by linarith⟩]
        have e2 : f s - (η * a - rem β κ y) = η * (s - a) + (rem β κ y - rem β κ (x s)) := by
          simp only [hf, rem]; ring
        rw [Real.norm_eq_abs, e2]
        have h3 : |η * (s - a)| ≤ η * Δ := by
          rw [abs_of_nonneg (mul_nonneg hη.le (by linarith [hs.1]))]
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hη.le
        calc _ ≤ |η * (s - a)| + |rem β κ y - rem β κ (x s)| := abs_add_le _ _
          _ ≤ η * Δ + β / κ * |y - x s| := add_le_add h3 h1
          _ ≤ _ := by gcongr)
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [add_sub_cancel_left, abs_of_pos hΔ]; ring
  set R := Δ * (η * Δ + β / κ * (|y - x a| + e)) with hR
  set r := Δ * (η * a - rem β κ y) - I with hrdef
  have hR0 : 0 ≤ R := by positivity
  have hl0 : 0 ≤ l (a + Δ) - l a := sub_nonneg.2 (h.monoL ha hb (by linarith))
  have hz := h.nonneg _ hb
  have hrr := abs_le.1 hr
  have hyy := abs_le.1 (le_refl |y - x a|)
  have hA : y + Δ * (η * a - rem β κ y) + (w (a + Δ) - w a) - x (a + Δ) =
      (y - x a) + r - (l (a + Δ) - l a) := by
    rw [hdiff, hrdef]; ring
  rw [abs_le]
  constructor
  · -- lower bound
    by_cases hpos : ∀ u ∈ Icc a (a + Δ), 0 < x u
    · have hfl := h.flatL a (a + Δ) ha (by linarith) hpos
      have h1 := le_max_left (y + Δ * (η * a - rem β κ y) + (w (a + Δ) - w a)) 0
      have h2 := le_max_right e (|y - x a| + R)
      rw [hfl] at hA
      linarith [hrr.1, hyy.1]
    · push Not at hpos
      obtain ⟨u, hu, hxu⟩ := hpos
      have hxu0 : x u = 0 := le_antisymm hxu (h.nonneg u (ha.trans hu.1))
      have h1 := (abs_le.1 (hosc (a + Δ) ⟨by linarith, le_rfl⟩ u hu)).2
      have h2 := le_max_right (y + Δ * (η * a - rem β κ y) + (w (a + Δ) - w a)) 0
      have h3 := le_max_left e (|y - x a| + R)
      linarith
  · -- upper bound
    refine le_trans ?_ (le_max_right e (|y - x a| + R))
    rcases le_total (y + Δ * (η * a - rem β κ y) + (w (a + Δ) - w a)) 0 with hh | hh
    · rw [max_eq_right hh]
      have := abs_nonneg (y - x a)
      linarith
    · rw [max_eq_left hh, hA]
      linarith [hrr.2, hyy.2]

/-- Noise increments of the driving path on the grid of mesh `Δ`. -/
def incr (w : ℝ → ℝ) (Δ : ℝ) (k : ℕ) : ℝ := w ((k + 1 : ℕ) * Δ) - w (k * Δ)

lemma iter_err (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (h : Path η β κ w x l) {Δ e T : ℝ}
    (hΔ : 0 < Δ) (he : 0 ≤ e)
    (hosc : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, |s - u| ≤ Δ → |x s - x u| ≤ e) (k : ℕ) :
    k * Δ ≤ T → |max (chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) k) 0 - x (k * Δ)| +
      (e + η * Δ / (β / κ)) ≤ (1 + Δ * (β / κ)) ^ k * (2 * (e + η * Δ / (β / κ))) := by
  have hK : 0 < β / κ := by positivity
  set K := β / κ
  set q := e + η * Δ / K with hq
  have hq0 : 0 ≤ q := by positivity
  induction k with
  | zero =>
    intro _
    simp [chain, h.init]
    linarith
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * Δ + Δ ≤ T := by push_cast at hk; linarith
    have hk0 : (0 : ℝ) ≤ k * Δ := by positivity
    have ih := ih (by linarith)
    set Y := max (chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) k) 0 with hY
    have hY0 : 0 ≤ Y := le_max_right _ _
    have hs := step_err hη hβ hκ h hk0 hΔ (e := e) (y := Y) (by
      intro s hs u hu
      refine hosc s ⟨hk0.trans hs.1, hs.2.trans hk'⟩ u ⟨hk0.trans hu.1, hu.2.trans hk'⟩ ?_
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]) hY0
    have e1 : ((k + 1 : ℕ) : ℝ) * Δ = k * Δ + Δ := by push_cast; ring
    have e2 : chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) (k + 1) =
        Y + Δ * (η * (k * Δ) - rem β κ Y) + (w (k * Δ + Δ) - w (k * Δ)) := by
      simp only [chain, incr, stp, e1, ← hY]; ring
    rw [e2, e1]
    set A := |Y - x (k * Δ)|
    have hA0 : 0 ≤ A := abs_nonneg _
    have e3 : Δ * (η * Δ + K * (A + e)) = Δ * K * (A + q) := by
      rw [hq]; field_simp; ring
    rw [e3] at hs
    have hp : (1 : ℝ) ≤ (1 + Δ * K) ^ (k + 1) := one_le_pow₀ (by nlinarith [mul_pos hΔ hK])
    rcases le_max_iff.1 hs with hs | hs
    · have : e ≤ q := by rw [hq]; have : 0 ≤ η * Δ / K := by positivity
                         linarith
      nlinarith
    · calc _ ≤ (1 + Δ * K) * (A + q) := by linarith
        _ ≤ (1 + Δ * K) * ((1 + Δ * K) ^ k * (2 * q)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring

lemma osc (hx : Continuous x) (T : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, |s - u| < d → |x s - x u| ≤ e := by
  have h1 := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hx.continuousOn
  obtain ⟨d, hd, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 e he
  exact ⟨d, hd, fun s hs u hu hsu => (h2 s hs u hu hsu).le⟩

/-- The projected Euler scheme converges to the reflected path, uniformly on `[0,T]`. -/
lemma conv (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (h : Path η β κ w x l) (T : ℝ) {err : ℝ}
    (herr : 0 < err) : ∃ d > 0, ∀ Δ, 0 < Δ → Δ < d → ∀ k : ℕ, k * Δ ≤ T →
      |max (chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) k) 0 - x (k * Δ)| ≤ err := by
  have hK : 0 < β / κ := by positivity
  set K := β / κ
  set M := Real.exp (T * K) with hM
  have hM0 : 0 < M := Real.exp_pos _
  obtain ⟨d, hd, hosc⟩ := osc h.cont T (e := err / (4 * M)) (by positivity)
  refine ⟨min d (err / (4 * M) * K / η), by positivity, fun Δ hΔ hΔd k hk => ?_⟩
  have h1 : Δ < d := hΔd.trans_le (min_le_left _ _)
  have h2 : Δ < err / (4 * M) * K / η := hΔd.trans_le (min_le_right _ _)
  have h3 := iter_err hη hβ hκ h hΔ (e := err / (4 * M)) (T := T) (by positivity)
    (fun s hs u hu hsu => hosc s hs u hu (hsu.trans_lt h1)) k hk
  have h4 : η * Δ / K ≤ err / (4 * M) := by
    rw [div_le_iff₀ hK]
    rw [lt_div_iff₀ hη] at h2
    linarith
  have h5 : (1 + Δ * K) ^ k ≤ M := by
    calc (1 + Δ * K) ^ k ≤ (Real.exp (Δ * K)) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (Δ * K)]
      _ = Real.exp (k * (Δ * K)) := by rw [← Real.exp_nat_mul]
      _ ≤ M := by
          apply Real.exp_le_exp.2
          calc (k : ℝ) * (Δ * K) = (k * Δ) * K := by ring
            _ ≤ T * K := mul_le_mul_of_nonneg_right hk hK.le
  have h6 : 0 ≤ η * Δ / K := by positivity
  have h7 : 0 < err / (4 * M) := by positivity
  calc _ ≤ (1 + Δ * K) ^ k * (2 * (err / (4 * M) + η * Δ / K)) := by
        rw [show β / κ = K from rfl] at h3
        linarith
    _ ≤ M * (2 * (err / (4 * M) + err / (4 * M))) := by gcongr
    _ = err := by field_simp; ring

lemma ev_in (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (h : Path η β κ w x l) {T c : ℝ}
    (hT : 0 ≤ T) (hx : ∀ t ∈ Icc 0 T, x t < c) :
    ∃ d > 0, ∀ Δ, 0 < Δ → Δ < d → ∀ n : ℕ, n * Δ ≤ T →
      Alive (stp β κ Δ) (η * Δ ^ 2) c n (incr w Δ) := by
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) h.cont.continuousOn
  have hc := hx t0 ht0
  obtain ⟨d, hd, hconv⟩ := conv hη hβ hκ h T (err := (c - x t0) / 2) (by linarith)
  refine ⟨d, hd, fun Δ hΔ hΔd n hn i hi => ?_⟩
  have hi' : (i : ℝ) * Δ ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hΔ.le).trans hn
  have h1 := (abs_le.1 (hconv Δ hΔ hΔd i hi')).2
  have h2 : x (i * Δ) ≤ x t0 := hmax ⟨by positivity, hi'⟩
  have h3 := le_max_left (chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) i) 0
  linarith

lemma ev_out (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (h : Path η β κ w x l) {T c t : ℝ}
    (hc : 0 ≤ c) (ht : t ∈ Icc 0 T) (hx : c < x t) :
    ∃ d > 0, ∀ Δ, 0 < Δ → Δ < d → ∀ n : ℕ, T < (n + 1) * Δ →
      ¬ Alive (stp β κ Δ) (η * Δ ^ 2) c n (incr w Δ) := by
  set ρ := (x t - c) / 3 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  obtain ⟨d1, hd1, hconv⟩ := conv hη hβ hκ h T hρ0
  obtain ⟨d2, hd2, hosc⟩ := osc h.cont T hρ0
  refine ⟨min d1 d2, by positivity, fun Δ hΔ hΔd n hn hal => ?_⟩
  set k := ⌊t / Δ⌋₊ with hk
  have h1 : (k : ℝ) * Δ ≤ t := by
    rw [← le_div_iff₀ hΔ]; exact Nat.floor_le (div_nonneg ht.1 hΔ.le)
  have h2 : t < (k + 1) * Δ := by
    rw [← div_lt_iff₀ hΔ]; exact Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    have : (k : ℝ) * Δ < (n + 1) * Δ := (h1.trans ht.2).trans_lt hn
    have : (k : ℝ) < (n + 1 : ℕ) := by push_cast; exact lt_of_mul_lt_mul_right this hΔ.le
    have : k < n + 1 := by exact_mod_cast this
    omega
  have h3 := (abs_le.1 (hconv Δ hΔ (hΔd.trans_le (min_le_left _ _)) k (h1.trans ht.2))).1
  have h4 := (abs_le.1 (hosc (k * Δ) ⟨by positivity, h1.trans ht.2⟩ t ht (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have := hΔd.trans_le (min_le_right d1 d2)
    linarith))).1
  have h5 := hal k hkn
  have h6 : max (chain (stp β κ Δ) (η * Δ ^ 2) (incr w Δ) k) 0 ≤ c := max_le h5.le hc
  linarith

end SRA

end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA

section limits
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma lim_low {A : ℕ → Set Ω} {U : Set Ω} (h : ∀ ω ∈ U, ∀ᶠ M in atTop, ω ∈ A M)
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a : ℝ≥0∞}
    (ha : Tendsto (fun M => P (A M)) F (𝓝 a)) : P U ≤ a := by
  have hsub : U ⊆ ⋃ n, ⋂ m, ⋂ _ : n ≤ m, A m := by
    intro ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h ω hω)
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun m hm => hn m hm⟩
  have hmono : Monotone fun n => ⋂ m, ⋂ _ : n ≤ m, A m := by
    intro n n' hnn' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun m hm => hω m (hnn'.trans hm)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ge_of_tendsto ha ?_
  filter_upwards [hF (eventually_ge_atTop n)] with m hm
  exact measure_mono (iInter₂_subset m hm)

lemma lim_high [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ M, NullMeasurableSet (A M) P)
    {V : Set Ω} (h : ∀ ω, ω ∉ V → ∀ᶠ M in atTop, ω ∉ A M)
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a : ℝ≥0∞}
    (ha : Tendsto (fun M => P (A M)) F (𝓝 a)) : a ≤ P V := by
  have ha1 : a ≤ 1 := le_of_tendsto' ha fun M => prob_le_one
  have h1 : Tendsto (fun M => P (A M)ᶜ) F (𝓝 (1 - a)) := by
    have : ∀ M, P (A M)ᶜ = 1 - P (A M) := fun M => prob_compl_eq_one_sub₀ (hA M)
    simp_rw [this]
    exact ENNReal.Tendsto.sub tendsto_const_nhds ha (Or.inl ENNReal.one_ne_top)
  have h2 : P Vᶜ ≤ 1 - a := lim_low (A := fun M => (A M)ᶜ) (fun ω hω => h ω hω) hF h1
  have h3 : (1 : ℝ≥0∞) ≤ P V + (1 - a) := by
    calc (1 : ℝ≥0∞) = P (V ∪ Vᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ P V + P Vᶜ := measure_union_le _ _
      _ ≤ _ := by gcongr
  calc a = 1 - (1 - a) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1).symm
    _ ≤ P V := tsub_le_iff_right.2 h3

end limits

section process
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η β κ ε : ℝ} {W : ℝ≥0 → Ω → ℝ} {X L : ℝ → Ω → ℝ}

/-- Scaled driving path. -/
noncomputable def drv (ε : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  Real.sqrt (2 * ε) * W t.toNNReal ω

lemma noise (hW : IsBrownianReal W P) (hε : 0 < ε) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∀ k, AEMeasurable (fun ω => incr (drv ε W ω) Δ k) P) ∧
    iIndepFun (fun k ω => incr (drv ε W ω) Δ k) P ∧
    ∀ k, P.map (fun ω => incr (drv ε W ω) Δ k) = gaussianReal 0 (2 * ε * Δ).toNNReal := by
  have e : ∀ k, (fun ω => incr (drv ε W ω) Δ k) = fun ω => Real.sqrt (2 * ε) *
      (W ((k + 1 : ℕ) * Δ).toNNReal ω - W (k * Δ).toNNReal ω) := by
    intro k; funext ω; simp only [incr, drv]; ring
  have hm : ∀ t, AEMeasurable (W t) P := fun t => hW.toIsPreBrownianReal.aemeasurable t
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · rw [e]; exact ((hm _).sub (hm _)).const_mul _
  · have hmono : Monotone fun k : ℕ => ((k : ℝ) * Δ).toNNReal := by
      intro a b hab
      exact Real.toNNReal_le_toNNReal
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hΔ.le)
    have h1 := hW.toIsPreBrownianReal.hasIndepIncrements.nat hmono
    have h2 := h1.comp (fun _ x => Real.sqrt (2 * ε) * x) (fun _ => by fun_prop)
    rw [show (fun k ω => incr (drv ε W ω) Δ k) = _ from funext e]
    exact h2
  · rw [e]
    have h1 := hW.toIsPreBrownianReal.hasLaw_sub ((k + 1 : ℕ) * Δ).toNNReal (k * Δ).toNNReal
    have h2 : P.map (fun ω => Real.sqrt (2 * ε) *
        (W ((k + 1 : ℕ) * Δ).toNNReal ω - W (k * Δ).toNNReal ω)) =
        (P.map (W ((k + 1 : ℕ) * Δ).toNNReal - W (k * Δ).toNNReal)).map
          (fun x => Real.sqrt (2 * ε) * x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) ((hm _).sub (hm _))]
      rfl
    rw [h2, h1.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    have h3 : (0 : ℝ) ≤ k * Δ := by positivity
    have h4 : (0 : ℝ) ≤ (k + 1 : ℕ) * Δ := by positivity
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_mk, coe_nndist, Real.dist_eq]
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    have h5 : ((((k + 1 : ℕ) : ℝ) * Δ).toNNReal : ℝ) = (k + 1 : ℕ) * Δ := Real.coe_toNNReal _ h4
    have h6 : (((k : ℝ) * Δ).toNNReal : ℝ) = k * Δ := Real.coe_toNNReal _ h3
    show |((((k + 1 : ℕ) : ℝ) * Δ).toNNReal : ℝ) - (((k : ℝ) * Δ).toNNReal : ℝ)| = Δ
    rw [h5, h6]
    push_cast
    rw [show ((k : ℝ) + 1) * Δ - k * Δ = Δ by ring, abs_of_pos hΔ]

lemma disc_cross (hW : IsBrownianReal W P) (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (hε : 0 < ε)
    {Δ c : ℝ} (hΔ : 0 < Δ) (hs : Δ * (β / κ) ≤ 1) (hc : 0 < c) :
    (∀ n, NullMeasurableSet
      {ω | Alive (stp β κ Δ) (η * Δ ^ 2) c n (incr (drv ε W ω) Δ)} P) ∧
    ∀ i j N : ℕ, 1 ≤ i → i ≤ j →
      P {ω | Alive (stp β κ Δ) (η * Δ ^ 2) c (j + N) (incr (drv ε W ω) Δ)} *
        P {ω | Alive (stp β κ Δ) (η * Δ ^ 2) c i (incr (drv ε W ω) Δ)} ≤
      P {ω | Alive (stp β κ Δ) (η * Δ ^ 2) c (i + N) (incr (drv ε W ω) Δ)} *
        P {ω | Alive (stp β κ Δ) (η * Δ ^ 2) c j (incr (drv ε W ω) Δ)} := by
  obtain ⟨h1, h2, h3⟩ := noise hW hε hΔ
  have hv : (2 * ε * Δ).toNNReal ≠ 0 := by
    have : 0 < 2 * ε * Δ := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have hmono := stp_mono hβ hκ hΔ.le hs
  have hm : Measurable (stp β κ Δ) := hmono.measurable
  have hp := prob_alive hm stp_zero (η * Δ ^ 2) hc hv h1 h2 h3
  refine ⟨fun n => (hp n).1, fun i j N hi hij => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij)
  have e1 : j + 1 + N = j + N + 1 := by ring
  have e2 : i + 1 + N = i + N + 1 := by ring
  rw [e1, e2, (hp (j + N)).2, (hp i).2, (hp (i + N)).2, (hp j).2]
  exact mass_cross c hm hv (by positivity) hmono (stp_nonneg hβ hκ hΔ.le hs)
    (stp_sub_mono hβ hκ hΔ.le) (by omega) N

/-- Survival event of the continuous process. -/
def Up (X : ℝ → Ω → ℝ) (T c : ℝ) : Set Ω := {ω | ∀ t ∈ Icc 0 T, X t ω < c}

lemma cont_cross_aux (hW : IsBrownianReal W P) (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ)
    (hε : 0 < ε) (hP : ∀ ω, Path η β κ (drv ε W ω) (fun t => X t ω) (fun t => L t ω))
    {c' c s t δ : ℝ} (hc' : 0 < c') (hcc : c' < c) (hs : 0 < s) (hst : s ≤ t) (hδ : 0 < δ) :
    P (Up X (t + δ) c') * P (Up X s c') ≤ P (Up X (s + δ) c) * P (Up X t c) := by
  set Δ : ℕ → ℝ := fun M => δ / (M + 1 : ℕ) with hΔdef
  have hΔ : ∀ M, 0 < Δ M := fun M => by positivity
  have hΔ0 : Tendsto Δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have hsmall : ∀ d > 0, ∀ᶠ M in atTop, Δ M < d := fun d hd => hΔ0.eventually (gt_mem_nhds hd)
  set A : ℝ → ℕ → Set Ω := fun T M =>
    {ω | Alive (stp β κ (Δ M)) (η * Δ M ^ 2) c' ⌊T / Δ M⌋₊ (incr (drv ε W ω) (Δ M))} with hA
  have hin : ∀ T, 0 ≤ T → ∀ ω ∈ Up X T c', ∀ᶠ M in atTop, ω ∈ A T M := by
    intro T hT ω hω
    obtain ⟨d, hd, h1⟩ := ev_in hη hβ hκ (hP ω) hT hω
    filter_upwards [hsmall d hd] with M hM
    exact h1 _ (hΔ M) hM _ (by
      rw [← le_div_iff₀ (hΔ M)]; exact Nat.floor_le (div_nonneg hT (hΔ M).le))
  have hout : ∀ T, 0 ≤ T → ∀ ω, ω ∉ Up X T c → ∀ᶠ M in atTop, ω ∉ A T M := by
    intro T hT ω hω
    have hω' : ¬ ∀ t ∈ Icc 0 T, X t ω < c := hω
    push Not at hω'
    obtain ⟨u, hu, hcu⟩ := hω'
    obtain ⟨d, hd, h1⟩ := ev_out hη hβ hκ (hP ω) hc'.le hu (hcc.trans_le hcu)
    filter_upwards [hsmall d hd] with M hM
    exact h1 _ (hΔ M) hM _ (by
      rw [← div_lt_iff₀ (hΔ M)]; exact Nat.lt_floor_add_one _)
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hlim : ∀ T, ∃ a : ℝ≥0∞, Tendsto (fun M => P (A T M)) F (𝓝 a) := fun T =>
    ⟨(F.map fun M => P (A T M)).lim, (F.map fun M => P (A T M)).le_nhds_lim⟩
  choose a ha using hlim
  have ha1 : ∀ T, a T ≠ ⊤ := fun T =>
    ((le_of_tendsto' (ha T) fun M => prob_le_one).trans_lt ENNReal.one_lt_top).ne
  have hgood : ∀ᶠ M in atTop, Δ M * (β / κ) ≤ 1 ∧ Δ M < s := by
    have hK : 0 < β / κ := by positivity
    filter_upwards [hsmall (1 / (β / κ)) (by positivity), hsmall s hs] with M h1 h2
    exact ⟨((lt_div_iff₀ hK).1 h1).le, h2⟩
  have hkey : ∀ᶠ M in atTop, P (A (t + δ) M) * P (A s M) ≤ P (A (s + δ) M) * P (A t M) := by
    filter_upwards [hgood] with M hM
    have hfl : ∀ T, 0 ≤ T → ⌊(T + δ) / Δ M⌋₊ = ⌊T / Δ M⌋₊ + (M + 1) := by
      intro T hT
      have : (T + δ) / Δ M = T / Δ M + ((M + 1 : ℕ) : ℝ) := by
        simp only [hΔdef]; field_simp
      rw [this, Nat.floor_add_natCast (div_nonneg hT (hΔ M).le)]
    have h1 := (disc_cross hW hη hβ hκ hε (hΔ M) hM.1 hc').2 ⌊s / Δ M⌋₊ ⌊t / Δ M⌋₊ (M + 1)
      (Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (hΔ M), one_mul]; exact hM.2.le))
      (Nat.floor_le_floor (div_le_div_of_nonneg_right hst (hΔ M).le))
    simp only [hA]
    rw [hfl t (by linarith), hfl s hs.le]
    exact h1
  have hnull : ∀ T, ∀ᶠ M in atTop, NullMeasurableSet (A T M) P := by
    intro T
    filter_upwards [hgood] with M hM
    exact (disc_cross hW hη hβ hκ hε (hΔ M) hM.1 hc').1 _
  have hhigh : ∀ T, 0 ≤ T → a T ≤ P (Up X T c) := by
    intro T hT
    obtain ⟨M0, hM0⟩ := eventually_atTop.1 (hnull T)
    -- replace finitely many sets
    set A' : ℕ → Set Ω := fun M => if M0 ≤ M then A T M else ∅ with hA'
    have hev : ∀ᶠ M in atTop, A' M = A T M := by
      filter_upwards [eventually_ge_atTop M0] with M hM; simp [hA', hM]
    refine lim_high (A := A') (fun M => ?_) (fun ω hω => ?_) hF ((ha T).congr' ?_)
    · by_cases hM : M0 ≤ M
      · simp only [hA', hM, if_true]; exact hM0 M hM
      · simp only [hA', hM, if_false]; exact MeasurableSet.empty.nullMeasurableSet
    · filter_upwards [hout T hT ω hω, hev] with M h1 h2
      rwa [h2]
    · filter_upwards [hF hev] with M hM
      rw [hM]
  have hlow : ∀ T, 0 ≤ T → P (Up X T c') ≤ a T := fun T hT => lim_low (hin T hT) hF (ha T)
  have hprod : a (t + δ) * a s ≤ a (s + δ) * a t :=
    le_of_tendsto_of_tendsto
      (ENNReal.Tendsto.mul (ha _) (Or.inr (ha1 _)) (ha _) (Or.inr (ha1 _)))
      (ENNReal.Tendsto.mul (ha _) (Or.inr (ha1 _)) (ha _) (Or.inr (ha1 _))) (hF hkey)
  calc _ ≤ a (t + δ) * a s := mul_le_mul' (hlow _ (by linarith)) (hlow _ hs.le)
    _ ≤ _ := hprod
    _ ≤ _ := mul_le_mul' (hhigh _ (by linarith)) (hhigh _ (by linarith))

omit [IsProbabilityMeasure P] in
lemma up_tendsto (hX : ∀ ω, Continuous fun t => X t ω) {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => P (Up X T (c - c / (n + 2 : ℕ)))) atTop (𝓝 (P (Up X T c))) := by
  have hmono : Monotone fun n : ℕ => Up X T (c - c / (n + 2 : ℕ)) := by
    intro n n' hnn ω hω u hu
    refine (hω u hu).trans_le ?_
    have : c / (n' + 2 : ℕ) ≤ c / (n + 2 : ℕ) := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      exact_mod_cast Nat.add_le_add_right hnn 2
    linarith
  have hU : Up X T c = ⋃ n : ℕ, Up X T (c - c / (n + 2 : ℕ)) := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · intro hω
      obtain ⟨t0, ht0, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (hX ω).continuousOn
      have h0 : 0 < c - X t0 ω := sub_pos.2 (hω t0 ht0)
      have h1 : Tendsto (fun n : ℕ => c / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2)
      obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds h0)).exists
      exact ⟨n, fun u hu => lt_of_le_of_lt (hmax hu) (by linarith)⟩
    · rintro ⟨n, hn⟩ u hu
      have : 0 < c / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith [hn u hu]
  rw [hU]
  exact tendsto_measure_iUnion_atTop hmono

lemma cont_cross (hW : IsBrownianReal W P) (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ)
    (hε : 0 < ε) (hP : ∀ ω, Path η β κ (drv ε W ω) (fun t => X t ω) (fun t => L t ω))
    {c s t δ : ℝ} (hc : 0 < c) (hs : 0 < s) (hst : s ≤ t) (hδ : 0 < δ) :
    P (Up X (t + δ) c) * P (Up X s c) ≤ P (Up X (s + δ) c) * P (Up X t c) := by
  have hX : ∀ ω, Continuous fun t => X t ω := fun ω => (hP ω).cont
  have h1 := ENNReal.Tendsto.mul (up_tendsto (P := P) hX hc (by linarith : 0 ≤ t + δ))
    (Or.inr (measure_ne_top _ _)) (up_tendsto (P := P) hX hc hs.le) (Or.inr (measure_ne_top _ _))
  refine le_of_tendsto' h1 fun n => ?_
  have h2 : (0 : ℝ) < c / (n + 2 : ℕ) := by positivity
  have h3 : c / ((n + 2 : ℕ) : ℝ) < c := by
    apply div_lt_self hc
    exact_mod_cast (by omega : 1 < n + 2)
  exact cont_cross_aux hW hη hβ hκ hε hP (by linarith) (by linarith) hs hst hδ

/-- The threshold is reached almost surely: staying below `c` forever is a null event. -/
lemma never_null (hW : IsBrownianReal W P) (hη : 0 < η) (hβ : 0 < β) (hκ : 0 < κ) (hε : 0 < ε)
    (hP : ∀ ω, Path η β κ (drv ε W ω) (fun t => X t ω) (fun t => L t ω))
    (hL : ∀ ω, L 0 ω = 0) {c : ℝ} (hc : 0 < c) : P {ω | ∀ t, 0 ≤ t → X t ω < c} = 0 := by
  set σ := Real.sqrt (2 * ε) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  set C := 16 * σ ^ 2 / η ^ 2 with hC
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (C / t)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * (β + c) / η)] with t ht1 ht2
  have ht0 : 0 < t := by linarith
  have ht3 : β * t + c ≤ η * t ^ 2 / 4 := by
    rw [div_le_iff₀ hη] at ht2
    nlinarith
  set b := η * t ^ 2 / (4 * σ) with hb
  have hb0 : 0 < b := by positivity
  have hsub : {ω | ∀ t, 0 ≤ t → X t ω < c} ⊆ {ω | b ≤ |W t.toNNReal ω - P[W t.toNNReal]|} := by
    intro ω hω
    have h1 := hω t ht0.le
    have h2 := (hP ω).eq t ht0.le
    have h3 : L 0 ω ≤ L t ω := (hP ω).monoL (by simp) ht0.le ht0.le
    rw [hL] at h3
    have h4 : η * t ^ 2 / 2 - β * t ≤ ∫ s in (0:ℝ)..t, (η * s - β * X s ω / (κ + X s ω)) := by
      have e : ∫ s in (0:ℝ)..t, (η * s - β) = η * t ^ 2 / 2 - β * t := by
        rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by simp), intervalIntegral.integral_const_mul, integral_id]
        simp; ring
      rw [← e]
      refine intervalIntegral.integral_mono_on ht0.le
        (by apply Continuous.intervalIntegrable; fun_prop) ((hP ω).integ t) fun s hs => ?_
      have hx := (hP ω).nonneg s hs.1
      have : β * X s ω / (κ + X s ω) ≤ β := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hβ hκ]
      linarith
    simp only [drv] at h2
    have h5 : σ * W t.toNNReal ω ≤ -(η * t ^ 2 / 4) := by
      simp only [hσ]; linarith
    have h6 : W t.toNNReal ω ≤ -b := by
      have : σ * W t.toNNReal ω ≤ σ * -b := by
        refine h5.trans (le_of_eq ?_)
        rw [hb]; field_simp
      exact le_of_mul_le_mul_left this hσ0
    show b ≤ |W t.toNNReal ω - P[W t.toNNReal]|
    rw [hW.toIsPreBrownianReal.integral_eval, sub_zero, abs_of_nonpos (by linarith)]
    linarith
  refine (measure_mono hsub).trans ?_
  have hmem : MemLp (W t.toNNReal) 2 P :=
    (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  refine (meas_ge_le_variance_div_sq hmem hb0).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [(hW.toIsPreBrownianReal.hasLaw_eval t.toNNReal).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ ht0.le, hb, hC, div_le_div_iff₀ (by positivity) ht0]
  have e : 16 * σ ^ 2 / η ^ 2 * (η * t ^ 2 / (4 * σ)) ^ 2 = t ^ 4 := by
    field_simp; ring
  rw [e]
  nlinarith [pow_le_pow_right₀ ht1 (by norm_num : 2 ≤ 4)]

end process

/-- A survival function with the crossing inequality has a nondecreasing hazard rate. -/
lemma hazard_mono {S : ℝ → ℝ} (h0 : ∀ T, 0 ≤ S T) (h1 : ∀ T, S T ≤ 1)
    (anti : ∀ a b, 0 < a → a ≤ b → S b ≤ S a)
    (cross : ∀ s t δ, 0 < s → s ≤ t → 0 < δ → S (t + δ) * S s ≤ S (s + δ) * S t)
    {haz : ℝ → ℝ} (hd : ∀ t > 0, HasDerivAt (fun u => Real.log (S u)) (-haz t) t) :
    MonotoneOn haz (Ioi 0) := by
  by_cases hpos : ∀ u, 0 < u → 0 < S u
  · intro s hs t ht hst
    have hs : 0 < s := hs
    have ht : 0 < t := ht
    have a1 := (hd s hs).tendsto_slope_zero_right
    have a2 := (hd t ht).tendsto_slope_zero_right
    have : -haz t ≤ -haz s := by
      refine le_of_tendsto_of_tendsto a2 a1 ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : 0 < δ := hδ
      have p1 := hpos (t + δ) (by linarith)
      have p2 := hpos s hs
      have p3 := hpos (s + δ) (by linarith)
      have p4 := hpos t ht
      have := Real.log_le_log (mul_pos p1 p2) (cross s t δ hs hst hδ)
      rw [Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne'] at this
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hδ.le)
    linarith
  · push Not at hpos
    obtain ⟨T, hT, hST⟩ := hpos
    have hST0 : S T = 0 := le_antisymm hST (h0 T)
    have hz : ∀ u, 0 < u → Real.log (S u) = 0 := by
      intro a ha
      by_contra hne
      have hneg : Real.log (S a) < 0 := lt_of_le_of_ne (Real.log_nonpos (h0 a) (h1 a)) hne
      have haT : a ≤ T := by
        by_contra hlt
        have : S a = 0 := le_antisymm ((anti T a hT (not_le.1 hlt).le).trans hST) (h0 a)
        rw [this, Real.log_zero] at hne
        exact hne rfl
      have hcont : ContinuousOn (fun u => Real.log (S u)) (Icc a T) := fun u hu =>
        (hd u (ha.trans_le hu.1)).continuousAt.continuousWithinAt
      obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc haT hcont
        (show Real.log (S a) / 2 ∈ Icc (Real.log (S a)) (Real.log (S T)) by
          rw [hST0, Real.log_zero]; constructor <;> linarith)
      simp only at hu2
      rcases (h0 u).eq_or_lt with h | h
      · rw [← h, Real.log_zero] at hu2; linarith
      · have := Real.log_le_log h (anti a u ha hu.1)
        linarith
    have hhz : ∀ t, 0 < t → haz t = 0 := by
      intro t ht
      have : HasDerivAt (fun u => Real.log (S u)) 0 t := by
        refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht] with u hu
        exact hz u hu
      have := (hd t ht).unique this
      linarith
    intro s hs t ht _
    rw [hhz s hs, hhz t ht]

end SRA

end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SRA
open OMA.S_saturating_removal_ageing_hazard_monotone

lemma toPath {Ω : Type} {η β κ ε c : ℝ} {W : ℝ≥0 → Ω → ℝ} {X L : ℝ → Ω → ℝ}
    (h : IsSolution η β κ ε c W X L) (ω : Ω) :
    Path η β κ (drv ε W ω) (fun t => X t ω) (fun t => L t ω) where
  cont := h.cont ω
  init := h.init ω
  monoL := h.monoL ω
  flatL := h.flatL ω
  nonneg := fun t ht => h.nonneg t ω ht
  integ := h.integrable ω
  eq := fun t ht => h.eq t ω ht

/-- The survival function is the probability that `X` stays below `c` on `[0,T]`. -/
lemma surv_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {c T : ℝ}
    (hX : ∀ ω, Continuous fun t => X t ω) (h0 : ∀ ω, X 0 ω = 0) (hc : 0 < c) (hT : 0 < T)
    (hbelow : ∀ t ω, 0 ≤ t → t < hitTime X c ω → X t ω < c)
    (hnull : P {ω | ∀ t, 0 ≤ t → X t ω < c} = 0) :
    surv P X c T = (P (Up X T c)).toReal := by
  unfold surv
  congr 1
  refine le_antisymm (measure_mono fun ω hω t ht => hbelow t ω ht.1 (ht.2.trans_lt hω)) ?_
  have hsub : Up X T c ⊆ {ω | T < hitTime X c ω} ∪ {ω | ∀ t, 0 ≤ t → X t ω < c} := by
    intro ω hω
    by_cases hne : ({t : ℝ | 0 < t ∧ X t ω = c}).Nonempty
    · left
      have hbdd : BddBelow {t : ℝ | 0 < t ∧ X t ω = c} := ⟨0, fun t ht => ht.1.le⟩
      have hcl := csInf_mem_closure hne hbdd
      have hcl2 : X (hitTime X c ω) ω = c := by
        have : closure {t : ℝ | 0 < t ∧ X t ω = c} ⊆ {t | X t ω = c} :=
          closure_minimal (fun t ht => ht.2) (isClosed_eq (hX ω) continuous_const)
        exact this hcl
      have hge : 0 ≤ hitTime X c ω := le_csInf hne fun t ht => ht.1.le
      show T < hitTime X c ω
      by_contra hle
      have := hω _ ⟨hge, not_lt.1 hle⟩
      linarith
    · right
      intro t ht
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc ht (hX ω).continuousOn
        (show c ∈ Icc (X 0 ω) (X t ω) from ⟨by rw [h0]; exact hc.le, hge⟩)
      refine hne ⟨u, lt_of_le_of_ne hu.1 ?_, hu2⟩
      rintro rfl
      simp only [h0] at hu2
      linarith
  calc P (Up X T c) ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hnull, add_zero]

theorem final : type_of% @OMA.S_saturating_removal_ageing_hazard_monotone.main := by
  intro η β κ ε c hη hβ hκ hε hc Ω _ P hPr W X L hW hsol haz hd
  have hP := toPath hsol
  have hnull := never_null hW hη hβ hκ hε hP hsol.initL hc
  have hS : ∀ T, 0 < T → surv P X c T = (P (Up X T c)).toReal := fun T hT =>
    surv_eq hsol.cont hsol.init hc hT hsol.below hnull
  refine hazard_mono (S := surv P X c) (fun T => ENNReal.toReal_nonneg)
    (fun T => ?_) (fun a b ha hab => ?_) (fun s t δ hs hst hδ => ?_) hd
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · rw [hS a ha, hS b (ha.trans_le hab)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω u hu => ?_)
    exact hω u ⟨hu.1, hu.2.trans hab⟩
  · rw [hS _ (by linarith), hS s hs, hS _ (by linarith), hS t (hs.trans_le hst),
      ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (cont_cross hW hη hβ hκ hε hP hc hs hst hδ)

end SRA

end

theorem OMA.solution : type_of% @OMA.S_saturating_removal_ageing_hazard_monotone.main :=
  SRA.final
