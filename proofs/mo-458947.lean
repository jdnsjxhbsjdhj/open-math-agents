import OMAStatements.S_mo_458947
open OMA.S_mo_458947 MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.P458947

variable {d : ℕ}

/-- points reachable by a route, and the intrinsic distance -/
def reach (D : Set (E d)) (o : E d) : Set (E d) := {x | ∃ l, Route D o x l}
noncomputable def rd (D : Set (E d)) (o x : E d) : ℝ := sInf {l | Route D o x l}

/-- admissible steps -/
def V (D : Set (E d)) (o : E d) (ρ δ : ℝ) : Set (E d × E d) :=
  {p | p.1 ∈ reach D o ∧ segment ℝ p.1 p.2 ⊆ D ∧ dist p.1 o < ρ ∧ dist p.2 o < ρ ∧ dist p.1 p.2 < δ}

noncomputable def ker (W : Set (E d × E d)) (h : ℝ) (x y : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (heat h x y) * W.indicator 1 (x, y)

noncomputable def vit (W : Set (E d × E d)) (G : Set (E d)) (h θ : ℝ) : ℕ → E d → ℝ≥0∞
  | 0 => G.indicator 1
  | n + 1 => fun x => G.indicator 1 x +
      Gᶜ.indicator (fun x => ENNReal.ofReal θ * ∫⁻ y, ker W h x y * vit W G h θ n y) x

/-- the event that the chain `B (a + j h)` reaches `G` within `n` admissible steps -/
def Hit {X : Type*} (B : ℝ → X → E d) (W : Set (E d × E d)) (G : Set (E d)) (a h : ℝ) (n : ℕ) :
    Set X :=
  {ω | ∃ i ≤ n, B (a + i * h) ω ∈ G ∧ ∀ j < i, (B (a + j * h) ω, B (a + (j + 1) * h) ω) ∈ W}

theorem pr_peak_pos (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 < peak d h := by
  unfold peak; positivity

theorem pr_gauss {b : ℝ} (hb : 0 < b) (c : ℝ) (w : E d) :
    ∫ v : E d, Real.exp (-b * ‖v‖ ^ 2 + c * inner ℝ w v) =
      (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (c ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (b := (b : ℂ))
    (by simpa using hb) (c : ℂ) w
  have h2 : ∫ v : E d, ((Real.exp (-b * ‖v‖ ^ 2 + c * inner ℝ w v) : ℝ) : ℂ) =
      (Real.pi / b : ℂ) ^ (Fintype.card (Fin d) / 2 : ℂ) *
        Complex.exp (c ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
    rw [← h]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    push_cast
    rfl
  rw [integral_complex_ofReal] at h2
  have hpb : 0 ≤ Real.pi / b := div_nonneg Real.pi_pos.le hb.le
  rw [← Complex.ofReal_inj, h2, Complex.ofReal_mul, Complex.ofReal_cpow hpb]
  push_cast
  simp

theorem heat_exp (hd : 0 < d) {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hah : 2 * a * h < 1) (x c : E d) :
    ∫⁻ y, ENNReal.ofReal (heat h x y * Real.exp (a * dist y c ^ 2)) =
      ENNReal.ofReal ((1 - 2 * a * h) ^ (-(d : ℝ) / 2) *
        Real.exp (a / (1 - 2 * a * h) * dist x c ^ 2)) := by
  have hp := pr_peak_pos d hh
  have hs : 0 < 1 - 2 * a * h := by linarith
  obtain ⟨s, hsd⟩ : ∃ s, s = 1 - 2 * a * h := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have has : a = (1 - s) / (2 * h) := by rw [hsd]; field_simp; ring
  obtain ⟨b, hbs⟩ : ∃ b, b = s / (2 * h) := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbs]; positivity
  rw [← lintegral_add_right_eq_self _ c]
  have key := pr_gauss hb (1 / h) (x - c)
  have hi : Integrable (fun z : E d => Real.exp (-b * ‖z‖ ^ 2 + (1 / h) * inner ℝ (x - c) z)) := by
    apply not_imp_comm.1 integral_undef
    rw [key]
    have := Real.pi_pos
    positivity
  have h2 : ∀ z : E d, heat h x (z + c) * Real.exp (a * dist (z + c) c ^ 2) =
      (peak d h * Real.exp (-‖x - c‖ ^ 2 / (2 * h))) *
        Real.exp (-b * ‖z‖ ^ 2 + (1 / h) * inner ℝ (x - c) z) := by
    intro z
    have e1 : dist (z + c) c = ‖z‖ := by simp [dist_eq_norm]
    have e2 : dist x (z + c) ^ 2 = ‖x - c‖ ^ 2 - 2 * inner ℝ (x - c) z + ‖z‖ ^ 2 := by
      rw [dist_eq_norm, show x - (z + c) = (x - c) - z by abel, norm_sub_sq_real]
    rw [heat, e1, e2, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [has, hbs]; field_simp; ring
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (ae_of_all _ fun z => by positivity), integral_const_mul, key]
  congr 1
  have e3 : peak d h * (Real.pi / b) ^ ((d : ℝ) / 2) = s ^ (-(d : ℝ) / 2) := by
    have h3 : Real.pi / b = (2 * Real.pi * h) / s := by rw [hbs]; field_simp
    rw [h3, peak, Real.div_rpow (by positivity) hs.le, neg_div, Real.rpow_neg (by positivity),
      Real.rpow_neg hs.le]
    have : (2 * Real.pi * h) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    field_simp
  have e4 : -‖x - c‖ ^ 2 / (2 * h) + (1 / h) ^ 2 * ‖x - c‖ ^ 2 / (4 * b) =
      a / s * dist x c ^ 2 := by
    rw [dist_eq_norm, has, hbs]; field_simp; ring
  rw [← e3, ← e4, Real.exp_add]
  ring

theorem heat_mass (hd : 0 < d) {h : ℝ} (hh : 0 < h) (x : E d) :
    ∫⁻ y, ENNReal.ofReal (heat h x y) = 1 := by
  simpa using heat_exp hd hh le_rfl (by simp) x x

theorem pr_heat_meas (h : ℝ) (x : E d) : Measurable (fun y => heat h x y) := by
  unfold heat
  fun_prop

theorem pr_heat_nonneg {h : ℝ} (hh : 0 < h) (x y : E d) : 0 ≤ heat h x y := by
  have := pr_peak_pos d hh
  unfold heat; positivity

theorem pr_const (hd : 0 < d) : (1 - 1 / (4 * (d : ℝ))) ^ (-(d : ℝ) / 2) ≤ 1 + 5 / 32 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hs : 0 < 1 - 1 / (4 * (d : ℝ)) := by linarith
  have h1 : (3 / 4 : ℝ) ≤ (1 - 1 / (4 * (d : ℝ))) ^ d := by
    have := one_add_mul_le_pow (a := -(1 / (4 * (d : ℝ)))) (by linarith) d
    have e : 1 + (d : ℝ) * -(1 / (4 * (d : ℝ))) = 3 / 4 := by field_simp; norm_num
    rw [e] at this
    simpa [sub_eq_add_neg] using this
  have h2 : (1 - 1 / (4 * (d : ℝ))) ^ ((d : ℝ) / 2) = √((1 - 1 / (4 * (d : ℝ))) ^ d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1; ring
  have h3 : (32 / 37 : ℝ) ≤ √((1 - 1 / (4 * (d : ℝ))) ^ d) := by
    apply Real.le_sqrt_of_sq_le
    norm_num at h1 ⊢
    linarith
  rw [neg_div, Real.rpow_neg hs.le, h2]
  calc (√((1 - 1 / (4 * (d : ℝ))) ^ d))⁻¹ ≤ (32 / 37 : ℝ)⁻¹ := by
        apply inv_anti₀ (by norm_num) h3
    _ ≤ _ := by norm_num

theorem heat_second (hd : 0 < d) {h : ℝ} (hh : 0 < h) (x : E d) :
    ∫⁻ y, ENNReal.ofReal (heat h x y * dist x y ^ 2) ≤ ENNReal.ofReal (5 / 4 * d * h) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (8 * d * h) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have e1 : 2 * ε * h = 1 / (4 * (d : ℝ)) := by rw [hε]; field_simp; norm_num
  have h0 : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le <;> linarith
  have h1 := heat_exp hd hh hε0.le (by rw [e1]; linarith) x x
  rw [e1, dist_self] at h1
  have h2 : 1 + ENNReal.ofReal ε * ∫⁻ y, ENNReal.ofReal (heat h x y * dist x y ^ 2) ≤
      1 + ENNReal.ofReal (5 / 32) := by
    calc _ = ∫⁻ y, (ENNReal.ofReal (heat h x y) +
          ENNReal.ofReal ε * ENNReal.ofReal (heat h x y * dist x y ^ 2)) := by
          rw [lintegral_add_left (pr_heat_meas h x).ennreal_ofReal, heat_mass hd hh,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ y, ENNReal.ofReal (heat h x y * Real.exp (ε * dist y x ^ 2)) := by
          apply lintegral_mono
          intro y
          have hn := pr_heat_nonneg hh x y
          dsimp only
          rw [← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_add hn (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have := Real.add_one_le_exp (ε * dist y x ^ 2)
          rw [dist_comm x y]
          nlinarith [mul_le_mul_of_nonneg_left this hn]
      _ ≤ _ := by
          rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          simpa using pr_const hd
  have h3 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h2
  have h4 : ENNReal.ofReal (5 / 4 * d * h) = ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (5 / 32) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hε]; field_simp; norm_num
  rw [h4]
  calc _ = ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal ε *
        ∫⁻ y, ENNReal.ofReal (heat h x y * dist x y ^ 2)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hε0.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

theorem peak_vol (hd : 0 < d) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (o : E d) :
    ENNReal.ofReal (peak d a) * volume (Metric.ball o ρ) ≤
      ENNReal.ofReal ((8 : ℝ) ^ d * Real.exp (ρ ^ 2 / (128 * a))) := by
  have hp := pr_peak_pos d (show 0 < 64 * a by positivity)
  have e1 : peak d a = 8 ^ d * peak d (64 * a) := by
    have h64 : ((64 : ℝ)) ^ (-(d : ℝ) / 2) = ((8 : ℝ) ^ d)⁻¹ := by
      rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    have := Real.pi_pos
    have h65 : (64 * (2 * Real.pi * a)) ^ (-(d : ℝ) / 2) =
        64 ^ (-(d : ℝ) / 2) * (2 * Real.pi * a) ^ (-(d : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [peak, peak, show 2 * Real.pi * (64 * a) = 64 * (2 * Real.pi * a) by ring, h65, h64]
    field_simp
  calc _ = ∫⁻ _ in Metric.ball o ρ, ENNReal.ofReal (peak d a) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in Metric.ball o ρ, ENNReal.ofReal ((8 : ℝ) ^ d * Real.exp (ρ ^ 2 / (128 * a))) *
          ENNReal.ofReal (heat (64 * a) o y) := by
        apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
        intro y hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hy' : dist o y ^ 2 ≤ ρ ^ 2 := by
          rw [Metric.mem_ball, dist_comm] at hy
          gcongr
        have h1 : 1 ≤ Real.exp (ρ ^ 2 / (128 * a)) * Real.exp (-dist o y ^ 2 / (2 * (64 * a))) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have : ρ ^ 2 / (128 * a) + -dist o y ^ 2 / (2 * (64 * a)) =
            (ρ ^ 2 - dist o y ^ 2) / (128 * a) := by field_simp; ring
          rw [this]
          apply div_nonneg (by linarith) (by positivity)
        rw [e1, heat]
        calc _ = (8 : ℝ) ^ d * peak d (64 * a) * 1 := by ring
          _ ≤ (8 : ℝ) ^ d * peak d (64 * a) * (Real.exp (ρ ^ 2 / (128 * a)) *
              Real.exp (-dist o y ^ 2 / (2 * (64 * a)))) := by gcongr
          _ = _ := by ring
    _ ≤ ∫⁻ y, ENNReal.ofReal ((8 : ℝ) ^ d * Real.exp (ρ ^ 2 / (128 * a))) *
          ENNReal.ofReal (heat (64 * a) o y) := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heat_mass hd (by positivity), mul_one]

theorem pr_hit_meas {X : Type*} [MeasurableSpace X] {B : ℝ → X → E d}
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (B t))
    {W : Set (E d × E d)} (hW : MeasurableSet W) {G : Set (E d)} (hG : MeasurableSet G)
    {h : ℝ} (hh : 0 < h) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : MeasurableSet (Hit B W G a h n) := by
  have e : Hit B W G a h n = ⋃ i ∈ Iic n, ((B (a + i * h)) ⁻¹' G ∩
      ⋂ j ∈ Iio i, (fun ω => (B (a + (j : ℕ) * h) ω, B (a + ((j : ℕ) + 1) * h) ω)) ⁻¹' W) := by
    ext ω
    simp only [Hit, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter, mem_Iic,
      mem_Iio, exists_prop]
  rw [e]
  refine MeasurableSet.biUnion (to_countable _) fun i _ => ?_
  refine ((hm _ (by positivity)) hG).inter ?_
  refine MeasurableSet.biInter (to_countable _) fun j _ => ?_
  exact ((hm _ (by positivity)).prodMk (hm _ (by positivity))) hW

theorem pr_hit_step {X : Type*} {B : ℝ → X → E d} {W : Set (E d × E d)} {G : Set (E d)}
    {h : ℝ} {n : ℕ} {a : ℝ} {ω : X} (hω : ω ∈ Hit B W G a h (n + 1)) (hG : B a ω ∉ G) :
    (B a ω, B (a + h) ω) ∈ W ∧ ω ∈ Hit B W G (a + h) h n := by
  obtain ⟨i, hi, hiG, hiW⟩ := hω
  cases i with
  | zero => simp at hiG; exact absurd hiG hG
  | succ i =>
    refine ⟨by simpa using hiW 0 (Nat.succ_pos _), i, by omega, ?_, fun j hj => ?_⟩
    · rw [show a + h + i * h = a + ((i + 1 : ℕ) : ℝ) * h by push_cast; ring]
      exact hiG
    · have := hiW (j + 1) (by omega)
      rw [show a + h + j * h = a + ((j + 1 : ℕ) : ℝ) * h by push_cast; ring,
        show a + h + (j + 1) * h = a + (((j + 1 : ℕ) : ℝ) + 1) * h by push_cast; ring]
      exact this

theorem pr_past_le {X : Type*} [mX : MeasurableSpace X] {B : ℝ → X → E d}
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable (B t)) (a : ℝ) : past B a ≤ mX :=
  iSup₂_le fun t ht => (hm t ht.1).comap_le

theorem pr_past_mono {X : Type*} {B : ℝ → X → E d} {a b : ℝ} (hab : a ≤ b) :
    past B a ≤ past B b :=
  iSup₂_le fun t ht => le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 b) =>
    MeasurableSpace.comap (B t) inferInstance) t ⟨ht.1, ht.2.trans hab⟩ le_rfl

theorem pr_past_meas {X : Type*} {B : ℝ → X → E d} {a t : ℝ} (ht : t ∈ Icc 0 a) :
    Measurable[past B a] (B t) :=
  measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 a) =>
    MeasurableSpace.comap (B t) inferInstance) t ht le_rfl)

theorem pr_process {X : Type*} [mX : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {o : E d} {B : ℝ → X → E d} (hB : Brownian μ o B)
    {W : Set (E d × E d)} (hW : MeasurableSet W) {G : Set (E d)} (hG : MeasurableSet G)
    {h : ℝ} (hh : 0 < h) (f : ℕ → E d → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hfG : ∀ n, ∀ x ∈ G, 1 ≤ f n x)
    (hfs : ∀ n, ∀ x ∉ G, ∫⁻ y, ker W h x y * f n y ≤ f (n + 1) x)
    (n : ℕ) : ∀ {a : ℝ}, 0 ≤ a → ∀ H : X → ℝ≥0∞, Measurable[past B a] H →
    ∫⁻ ω, H ω * (Hit B W G a h n).indicator 1 ω ∂μ ≤ ∫⁻ ω, H ω * f n (B a ω) ∂μ := by
  obtain ⟨-, hm, hq⟩ := hB
  induction n with
  | zero =>
    intro a ha H hH
    apply lintegral_mono
    intro ω
    dsimp only
    gcongr
    apply indicator_le
    intro ω hω
    obtain ⟨i, hi, hiG, -⟩ := hω
    obtain rfl : i = 0 := by omega
    simp at hiG
    exact hfG 0 _ hiG
  | succ n ih =>
    intro a ha H hH
    have hah : 0 ≤ a + h := by linarith
    have hpa : Measurable[past B a] (B a) := pr_past_meas ⟨ha, le_rfl⟩
    have hpa' : Measurable[past B (a + h)] (B a) := pr_past_meas ⟨ha, by linarith⟩
    have hpb : Measurable[past B (a + h)] (B (a + h)) := pr_past_meas ⟨hah, le_rfl⟩
    have hH' : Measurable[past B (a + h)] H := hH.mono (pr_past_mono (by linarith)) le_rfl
    have hHm : Measurable H := hH.mono (pr_past_le hm a) le_rfl
    have hiG : Measurable (G.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hG
    have hiGc : Measurable (Gᶜ.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hG.compl
    have hiW : Measurable (W.indicator (1 : E d × E d → ℝ≥0∞)) := measurable_one.indicator hW
    have hH1 : Measurable[past B a] (fun ω => H ω * Gᶜ.indicator 1 (B a ω)) :=
      Measurable.mul hH (hiGc.comp hpa)
    have hH2 : Measurable[past B (a + h)]
        (fun ω => H ω * Gᶜ.indicator 1 (B a ω) * W.indicator 1 (B a ω, B (a + h) ω)) :=
      Measurable.mul (Measurable.mul hH' (hiGc.comp hpa')) (hiW.comp (hpa'.prodMk hpb))
    have i1 := ih hah _ hH2
    have i2 := hq a h ha hh _ hH1 (fun x y => W.indicator 1 (x, y) * f n y)
      (hiW.mul ((hf n).comp measurable_snd))
    calc _ ≤ ∫⁻ ω, (H ω * G.indicator 1 (B a ω) + H ω * Gᶜ.indicator 1 (B a ω) *
          W.indicator 1 (B a ω, B (a + h) ω) * (Hit B W G (a + h) h n).indicator 1 ω) ∂μ := by
          apply lintegral_mono
          intro ω
          dsimp only
          by_cases h1 : ω ∈ Hit B W G a h (n + 1)
          · by_cases h2 : B a ω ∈ G
            · simp [h1, h2]
            · obtain ⟨h3, h4⟩ := pr_hit_step h1 h2
              simp [h1, h2, h3, h4]
          · simp [h1]
      _ = ∫⁻ ω, H ω * G.indicator 1 (B a ω) ∂μ + ∫⁻ ω, H ω * Gᶜ.indicator 1 (B a ω) *
          W.indicator 1 (B a ω, B (a + h) ω) * (Hit B W G (a + h) h n).indicator 1 ω ∂μ :=
          lintegral_add_left (hHm.mul (hiG.comp (hm a ha))) _
      _ ≤ ∫⁻ ω, H ω * G.indicator 1 (B a ω) ∂μ + ∫⁻ ω, H ω * Gᶜ.indicator 1 (B a ω) *
          (∫⁻ y : E d, ENNReal.ofReal (heat h (B a ω) y) *
            (W.indicator 1 (B a ω, y) * f n y)) ∂μ := by
          rw [← i2]
          simp only [mul_assoc] at i1 ⊢
          gcongr
      _ = ∫⁻ ω, (H ω * G.indicator 1 (B a ω) + H ω * Gᶜ.indicator 1 (B a ω) *
          (∫⁻ y : E d, ENNReal.ofReal (heat h (B a ω) y) *
            (W.indicator 1 (B a ω, y) * f n y))) ∂μ :=
          (lintegral_add_left (hHm.mul (hiG.comp (hm a ha))) _).symm
      _ ≤ _ := by
          apply lintegral_mono
          intro ω
          dsimp only
          by_cases h2 : B a ω ∈ G
          · simp only [h2, indicator_of_mem, Pi.one_apply, mem_compl_iff, not_true_eq_false,
              not_false_eq_true, indicator_of_notMem, mul_zero, zero_mul, add_zero]
            gcongr
            exact hfG _ _ h2
          · have := hfs n _ h2
            simp only [ker, mul_assoc] at this
            simp only [h2, indicator_of_mem, Pi.one_apply, mem_compl_iff,
              not_false_eq_true, indicator_of_notMem, mul_zero, zero_add, mul_one]
            gcongr

theorem process {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {o : E d} {B : ℝ → X → E d} (hB : Brownian μ o B)
    {W : Set (E d × E d)} (hW : MeasurableSet W) {G : Set (E d)} (hG : MeasurableSet G)
    {h : ℝ} (hh : 0 < h) (f : ℕ → E d → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hfG : ∀ n, ∀ x ∈ G, 1 ≤ f n x)
    (hfs : ∀ n, ∀ x ∉ G, ∫⁻ y, ker W h x y * f n y ≤ f (n + 1) x)
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) {A : Set (E d)} (hA : MeasurableSet A) :
    μ ({ω | B a ω ∈ A} ∩ Hit B W G a h n) ≤ ∫⁻ ω, A.indicator (f n) (B a ω) ∂μ := by
  have hiA : Measurable (A.indicator (1 : E d → ℝ≥0∞)) := measurable_one.indicator hA
  have hpa : Measurable[past B a] (B a) := pr_past_meas ⟨ha, le_rfl⟩
  have h1 := pr_process μ hB hW hG hh f hf hfG hfs n ha
    (fun ω => A.indicator 1 (B a ω)) (hiA.comp hpa)
  have hms : MeasurableSet ({ω | B a ω ∈ A} ∩ Hit B W G a h n) :=
    ((hB.2.1 a ha) hA).inter (pr_hit_meas hB.2.1 hW hG hh n ha)
  rw [← lintegral_indicator_one hms]
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · apply lintegral_congr
    intro ω
    by_cases h2 : B a ω ∈ A <;> by_cases h3 : ω ∈ Hit B W G a h n <;> simp [h2, h3]
  · apply lintegral_congr
    intro ω
    by_cases h2 : B a ω ∈ A <;> simp [h2]

theorem initial {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {o : E d} {B : ℝ → X → E d} (hB : Brownian μ o B) {a : ℝ} (ha : 0 < a)
    {F : E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (B a ω) ∂μ = ∫⁻ y, ENNReal.ofReal (heat a o y) * F y := by
  obtain ⟨h0, hm, hq⟩ := hB
  have h1 := hq 0 a le_rfl ha (fun _ => 1) measurable_const (fun _ y => F y)
    (hF.comp measurable_snd)
  simp only [one_mul, zero_add] at h1
  rw [h1]
  have h2 : ∀ᵐ ω ∂μ, (∫⁻ y, ENNReal.ofReal (heat a (B 0 ω) y) * F y) =
      ∫⁻ y, ENNReal.ofReal (heat a o y) * F y := by
    filter_upwards [h0] with ω hω
    rw [hω.1]
  rw [lintegral_congr_ae h2]
  simp

/-- the Gaussian supersolution for the Euclidean exit bound; `s` is the remaining factor -/
noncomputable def pr_gs (o : E d) (c ρ s : ℝ) (x : E d) : ℝ :=
  s ^ (-(d : ℝ) / 2) * Real.exp (c / s * dist x o ^ 2 - c * ρ ^ 2)

theorem pr_gs_step (hd : 0 < d) (o x : E d) {c ρ s s' h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hs' : 0 < s') (hss : s' = s - 2 * c * h) :
    ∫⁻ y, ENNReal.ofReal (heat h x y) * ENNReal.ofReal (pr_gs o c ρ s y) =
      ENNReal.ofReal (pr_gs o c ρ s' x) := by
  have hch : 0 < 2 * c * h := by positivity
  have hs : 0 < s := by linarith
  have e1 : 1 - 2 * (c / s) * h = s' / s := by rw [hss]; field_simp
  have h1 := heat_exp hd hh (show 0 ≤ c / s by positivity)
    (by have : 0 < s' / s := by positivity
        linarith) x o
  have h2 : ∀ y, ENNReal.ofReal (heat h x y) * ENNReal.ofReal (pr_gs o c ρ s y) =
      ENNReal.ofReal (s ^ (-(d : ℝ) / 2) * Real.exp (-(c * ρ ^ 2))) *
        ENNReal.ofReal (heat h x y * Real.exp (c / s * dist y o ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_mul (pr_heat_nonneg hh x y), ← ENNReal.ofReal_mul (by positivity),
      pr_gs, sub_eq_add_neg, Real.exp_add]
    congr 1; ring
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul (by positivity),
    e1, pr_gs, sub_eq_add_neg, Real.exp_add, Real.div_rpow hs'.le hs.le]
  congr 1
  have e2 : c / s / (s' / s) = c / s' := by field_simp
  rw [e2]
  have : s ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  field_simp

theorem euclid_exit (hd : 0 < d) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {o : E d} {B : ℝ → X → E d} (hB : Brownian μ o B)
    {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) :
    μ (Hit B univ {x | ρ ≤ dist x o} 0 (b / n) n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * Real.exp (-ρ ^ 2 / (4 * b))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < b / n := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (4 * b) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hG : MeasurableSet {x : E d | ρ ≤ dist x o} :=
    measurableSet_le measurable_const (measurable_id.dist measurable_const)
  have hs : ∀ m : ℕ, m ≤ n → 1 / 2 ≤ 1 - (m : ℝ) / (2 * n) := by
    intro m hm
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    have : (m : ℝ) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have key := process μ hB (W := univ) MeasurableSet.univ hG hh
    (fun m x => if m ≤ n then ENNReal.ofReal (pr_gs o c ρ (1 - (m : ℝ) / (2 * n)) x) else ⊤)
    ?_ ?_ ?_ n le_rfl (A := univ) MeasurableSet.univ
  · have h1 : {ω | B 0 ω ∈ (univ : Set (E d))} = univ := by ext; simp
    rw [h1, univ_inter] at key
    refine key.trans ?_
    simp only [le_refl, if_true, indicator_univ]
    have h2 : ∀ᵐ ω ∂μ, ENNReal.ofReal (pr_gs o c ρ (1 - (n : ℝ) / (2 * n)) (B 0 ω)) =
        ENNReal.ofReal (pr_gs o c ρ (1 - (n : ℝ) / (2 * n)) o) := by
      filter_upwards [hB.1] with ω hω
      rw [hω.1]
    rw [lintegral_congr_ae h2]
    simp only [lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have e1 : 1 - (n : ℝ) / (2 * n) = 2⁻¹ := by field_simp; norm_num
    rw [e1, pr_gs, dist_self, neg_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num),
      inv_inv]
    have e2 : c / 2⁻¹ * 0 ^ 2 - c * ρ ^ 2 = -ρ ^ 2 / (4 * b) := by rw [hc]; field_simp; ring
    rw [e2]
    gcongr
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  · intro m
    by_cases hm : m ≤ n
    · simp only [hm, if_true]
      unfold pr_gs
      fun_prop
    · simp only [hm, if_false]
      exact measurable_const
  · intro m x hx
    by_cases hm : m ≤ n
    · simp only [hm, if_true]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hs m hm
      have h2 : 1 - (m : ℝ) / (2 * n) ≤ 1 := by
        have : 0 ≤ (m : ℝ) / (2 * n) := by positivity
        linarith
      generalize 1 - (m : ℝ) / (2 * n) = s at h1 h2
      have h3 : 0 < s := by linarith
      have h4 : 1 ≤ s ^ (-(d : ℝ) / 2) := by
        apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos h3 h2
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      have h5 : 1 ≤ Real.exp (c / s * dist x o ^ 2 - c * ρ ^ 2) := by
        rw [Real.one_le_exp_iff, sub_nonneg]
        have hx' : ρ ^ 2 ≤ dist x o ^ 2 := by
          have : ρ ≤ dist x o := hx
          gcongr
        have : c ≤ c / s := by rw [le_div_iff₀ h3]; nlinarith
        gcongr
      unfold pr_gs
      nlinarith
    · simp [hm]
  · intro m x hx
    by_cases hm : m + 1 ≤ n
    · have hm' : m ≤ n := by omega
      simp only [hm, hm', if_true, ker, indicator_univ, Pi.one_apply, mul_one]
      apply le_of_eq
      apply pr_gs_step hd o x hc0 hh
      · linarith [hs _ hm]
      · rw [hc]; push_cast; field_simp; ring
    · simp [hm]

/-! ### helper 1: energy estimate -/

theorem en_heat_nonneg {h : ℝ} (hh : 0 < h) (x y : E d) : 0 ≤ heat h x y := by
  unfold heat peak; positivity

theorem en_heat_meas (h : ℝ) : Measurable (Function.uncurry (heat h : E d → E d → ℝ)) := by
  unfold heat Function.uncurry
  apply Continuous.measurable
  fun_prop

theorem en_ker_meas {W : Set (E d × E d)} (hW : MeasurableSet W) (h : ℝ) :
    Measurable (Function.uncurry (ker W h)) := by
  have h1 : Measurable (fun p : E d × E d => ENNReal.ofReal (heat h p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (en_heat_meas h)
  exact h1.mul (measurable_one.indicator hW)

theorem en_ker_symm {W : Set (E d × E d)} (hsym : ∀ x y, (x, y) ∈ W → (y, x) ∈ W) (h : ℝ)
    (x y : E d) : ker W h x y = ker W h y x := by
  have h1 : heat h x y = heat h y x := by unfold heat; rw [dist_comm]
  unfold ker
  rw [h1]
  by_cases hxy : (x, y) ∈ W
  · rw [indicator_of_mem hxy, indicator_of_mem (hsym _ _ hxy)]; rfl
  · rw [indicator_of_notMem hxy, indicator_of_notMem (fun h' => hxy (hsym _ _ h'))]

theorem en_ker_le (W : Set (E d × E d)) (h : ℝ) (x y : E d) :
    ker W h x y ≤ ENNReal.ofReal (heat h x y) := by
  unfold ker
  calc _ ≤ ENNReal.ofReal (heat h x y) * 1 := by
        gcongr
        exact indicator_le_self' (fun _ _ => zero_le) _
    _ = _ := mul_one _

theorem en_ker_mass (hd : 0 < d) (W : Set (E d × E d)) {h : ℝ} (hh : 0 < h) (x : E d) :
    ∫⁻ y, ker W h x y ≤ 1 :=
  (lintegral_mono (en_ker_le W h x)).trans (heat_mass hd hh x).le

theorem en_vit_meas {W : Set (E d × E d)} (hW : MeasurableSet W) {G : Set (E d)}
    (hG : MeasurableSet G) (h θ : ℝ) (n : ℕ) : Measurable (vit W G h θ n) := by
  induction n with
  | zero => exact measurable_one.indicator hG
  | succ n ih =>
    refine (measurable_one.indicator hG).add (Measurable.indicator ?_ hG.compl)
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right' (f := fun p : E d × E d =>
      ker W h p.1 p.2 * vit W G h θ n p.2) ?_
    exact (en_ker_meas hW h).mul (ih.comp measurable_snd)

theorem en_vit_mem {W : Set (E d × E d)} {G : Set (E d)} (h θ : ℝ) (n : ℕ) {x : E d}
    (hx : x ∈ G) : vit W G h θ n x = 1 := by
  cases n <;> simp [vit, hx]

theorem en_vit_succ {W : Set (E d × E d)} {G : Set (E d)} (h θ : ℝ) (n : ℕ) {x : E d}
    (hx : x ∉ G) : vit W G h θ (n + 1) x =
      ENNReal.ofReal θ * ∫⁻ y, ker W h x y * vit W G h θ n y := by
  simp [vit, hx]

theorem en_vit_le (hd : 0 < d) (W : Set (E d × E d)) (G : Set (E d)) {h θ : ℝ} (hh : 0 < h)
    (hθ : θ ≤ 1) (n : ℕ) (x : E d) : vit W G h θ n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact indicator_le_self' (fun _ _ => zero_le) _
  | succ n ih =>
    by_cases hx : x ∈ G
    · exact (en_vit_mem h θ _ hx).le
    · rw [en_vit_succ h θ n hx]
      calc _ ≤ 1 * ∫⁻ y, ker W h x y * 1 := by
            gcongr
            · exact ENNReal.ofReal_le_one.2 hθ
            · exact ih _
        _ ≤ 1 := by simpa using en_ker_mass hd W hh x

theorem en_vit_mono (W : Set (E d × E d)) (G : Set (E d)) (h θ : ℝ)
    (n : ℕ) (x : E d) : vit W G h θ n x ≤ vit W G h θ (n + 1) x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ G
    · rw [en_vit_mem h θ _ hx, en_vit_mem h θ _ hx]
    · simp [vit, hx]
  | succ n ih =>
    by_cases hx : x ∈ G
    · rw [en_vit_mem h θ _ hx, en_vit_mem h θ _ hx]
    · rw [en_vit_succ h θ n hx, en_vit_succ h θ _ hx]
      gcongr
      exact ih _

theorem en_vit_sub (W : Set (E d × E d)) (G : Set (E d)) (h θ : ℝ)
    (n : ℕ) {x : E d} (hx : x ∉ G) :
    vit W G h θ n x ≤ ENNReal.ofReal θ * ∫⁻ y, ker W h x y * vit W G h θ n y :=
  (en_vit_mono W G h θ n x).trans (en_vit_succ h θ n hx).le

theorem en_vit_off {W : Set (E d × E d)} {G Ω : Set (E d)} (hG : G ⊆ Ω)
    (hWΩ : ∀ x y, (x, y) ∈ W → x ∈ Ω) (h θ : ℝ) (n : ℕ) {x : E d} (hx : x ∉ Ω) :
    vit W G h θ n x = 0 := by
  have hxG : x ∉ G := fun h' => hx (hG h')
  have h1 : ∀ y, ker W h x y = 0 := fun y => by
    unfold ker
    rw [indicator_of_notMem (fun h' => hx (hWΩ _ _ h')), mul_zero]
  refine le_antisymm ((en_vit_sub W G h θ n hxG).trans ?_) (zero_le)
  simp [h1]

theorem en_real (a b p q : ℝ) :
    a * b * (p ^ 2 + q ^ 2) ≤
      a ^ 2 * p ^ 2 + b ^ 2 * q ^ 2 + (a ^ 2 + b ^ 2) * ((p - q) ^ 2 / 2) := by
  nlinarith [sq_nonneg (a * p - b * q), mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (p - q))]

theorem en_point {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (p q : ℝ) :
    a * b * (ENNReal.ofReal (p ^ 2) + ENNReal.ofReal (q ^ 2)) ≤
      a ^ 2 * ENNReal.ofReal (p ^ 2) + b ^ 2 * ENNReal.ofReal (q ^ 2) +
        (a ^ 2 + b ^ 2) * ENNReal.ofReal ((p - q) ^ 2 / 2) := by
  have ha' : a = ENNReal.ofReal a.toReal :=
    (ENNReal.ofReal_toReal (ha.trans_lt ENNReal.one_lt_top).ne).symm
  have hb' : b = ENNReal.ofReal b.toReal :=
    (ENNReal.ofReal_toReal (hb.trans_lt ENNReal.one_lt_top).ne).symm
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  rw [ha', hb', ← ENNReal.ofReal_pow ha0, ← ENNReal.ofReal_pow hb0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (en_real _ _ _ _)

theorem en_swap {k : E d → E d → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hks : ∀ x y, k x y = k y x) {F : E d → E d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, k x y * F x y = ∫⁻ x, ∫⁻ y, k x y * F y x := by
  rw [lintegral_lintegral_swap (f := fun x y => k x y * F x y) (hk.mul hF).aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [hks]

/-- the discrete energy inequality for a symmetric sub-Markov kernel -/
theorem en_core {k : E d → E d → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hks : ∀ x y, k x y = k y x) (hk1 : ∀ x, ∫⁻ y, k x y ≤ 1)
    {v : E d → ℝ≥0∞} (hv : Measurable v) (hv1 : ∀ x, v x ≤ 1)
    {φ : E d → ℝ} (hφ : Measurable φ) {t : ℝ≥0∞}
    (hvs : ∀ x, φ x ≠ 0 → v x ≤ t * ∫⁻ y, k x y * v y) {c : ℝ≥0∞}
    (hg : ∀ x, ∫⁻ y, k x y * ENNReal.ofReal ((φ x - φ y) ^ 2 / 2) ≤
      c * (ENNReal.ofReal (5 / 4) * ENNReal.ofReal (φ x ^ 2) + 5)) :
    ∫⁻ x, v x ^ 2 * ENNReal.ofReal (φ x ^ 2) ≤
      t * ((∫⁻ x, v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) +
        c * (ENNReal.ofReal (5 / 4) * (∫⁻ x, v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) +
          5 * ∫⁻ x, v x ^ 2)) := by
  set P : E d → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x ^ 2) with hP
  have hPm : Measurable P := ENNReal.measurable_ofReal.comp (hφ.pow_const 2)
  set Q : E d → E d → ℝ≥0∞ := fun x y => ENNReal.ofReal ((φ x - φ y) ^ 2 / 2) with hQ
  have hQm : Measurable (Function.uncurry Q) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).pow_const 2).div_const 2
  have hQs : ∀ x y, Q x y = Q y x := fun x y => by
    simp only [hQ]; congr 2; ring
  have hv1' : Measurable fun p : E d × E d => v p.1 := hv.comp measurable_fst
  have hv2' : Measurable fun p : E d × E d => v p.2 := hv.comp measurable_snd
  have hP1' : Measurable fun p : E d × E d => P p.1 := hPm.comp measurable_fst
  have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  have hQx : ∀ x, Measurable (Q x) := fun x => hQm.comp measurable_prodMk_left
  have k1 : ∀ x, Measurable fun y => k x y * v y := fun x => (hkx x).mul hv
  have k2 : ∀ x, Measurable fun y => k x y * (v x * v y * P x) := fun x =>
    (hkx x).mul ((hv.const_mul _).mul_const _)
  have k3 : ∀ x, Measurable fun y => k x y * (v x ^ 2 * P x + v x ^ 2 * Q x y) := fun x =>
    (hkx x).mul (measurable_const.add ((hQx x).const_mul _))
  have k4 : ∀ x, Measurable fun y => k x y * Q x y := fun x => (hkx x).mul (hQx x)
  set A := ∫⁻ x, v x ^ 2 * P x with hA
  -- step 1
  have s1 : A ≤ t * ∫⁻ x, ∫⁻ y, k x y * (v x * v y * P x) := by
    rw [← lintegral_const_mul]
    · refine lintegral_mono fun x => ?_
      by_cases hx : φ x = 0
      · simp [hP, hx]
      · calc v x ^ 2 * P x = v x * P x * v x := by ring
          _ ≤ v x * P x * (t * ∫⁻ y, k x y * v y) := by gcongr; exact hvs x hx
          _ = t * (v x * P x * ∫⁻ y, k x y * v y) := by ring
          _ = t * ∫⁻ y, k x y * (v x * v y * P x) := by
            rw [← lintegral_const_mul _ (k1 x)]
            congr 1
            refine lintegral_congr fun y => ?_
            ring
    · refine Measurable.lintegral_prod_right' (f := fun p : E d × E d =>
        k p.1 p.2 * (v p.1 * v p.2 * P p.1)) ?_
      exact hk.mul ((hv1'.mul hv2').mul hP1')
  -- step 2
  have s2 : 2 * ∫⁻ x, ∫⁻ y, k x y * (v x * v y * P x) =
      ∫⁻ x, ∫⁻ y, k x y * (v x * v y * (P x + P y)) := by
    have e1 := en_swap hk hks (F := fun x y => v x * v y * P x) ((hv1'.mul hv2').mul hP1')
    rw [two_mul]
    nth_rewrite 2 [e1]
    rw [← lintegral_add_left]
    · refine lintegral_congr fun x => ?_
      rw [← lintegral_add_left (k2 x)]
      refine lintegral_congr fun y => ?_
      ring
    · refine Measurable.lintegral_prod_right' (f := fun p : E d × E d =>
        k p.1 p.2 * (v p.1 * v p.2 * P p.1)) ?_
      exact hk.mul ((hv1'.mul hv2').mul hP1')
  -- step 3
  have hFm : Measurable (Function.uncurry fun x y => v x ^ 2 * P x + v x ^ 2 * Q x y) :=
    ((hv1'.pow_const 2).mul hP1').add ((hv1'.pow_const 2).mul hQm)
  have s3 : ∫⁻ x, ∫⁻ y, k x y * (v x * v y * (P x + P y)) ≤
      2 * ∫⁻ x, ∫⁻ y, k x y * (v x ^ 2 * P x + v x ^ 2 * Q x y) := by
    have e1 := en_swap hk hks (F := fun x y => v x ^ 2 * P x + v x ^ 2 * Q x y) hFm
    rw [two_mul]
    nth_rewrite 2 [e1]
    rw [← lintegral_add_left]
    · refine lintegral_mono fun x => ?_
      rw [← lintegral_add_left (k3 x)]
      refine lintegral_mono fun y => ?_
      calc k x y * (v x * v y * (P x + P y)) ≤
          k x y * (v x ^ 2 * P x + v y ^ 2 * P y + (v x ^ 2 + v y ^ 2) * Q x y) := by
            gcongr; exact en_point (hv1 x) (hv1 y) _ _
        _ = _ := by rw [hQs y x]; ring
    · exact Measurable.lintegral_prod_right' (f := fun p : E d × E d =>
        k p.1 p.2 * (v p.1 ^ 2 * P p.1 + v p.1 ^ 2 * Q p.1 p.2)) (hk.mul hFm)
  -- step 4
  have s4 : ∫⁻ x, ∫⁻ y, k x y * (v x ^ 2 * P x + v x ^ 2 * Q x y) ≤
      A + c * (ENNReal.ofReal (5 / 4) * A + 5 * ∫⁻ x, v x ^ 2) := by
    calc _ ≤ ∫⁻ x, (v x ^ 2 * P x +
          c * (ENNReal.ofReal (5 / 4) * (v x ^ 2 * P x) + 5 * v x ^ 2)) := by
          refine lintegral_mono fun x => ?_
          calc ∫⁻ y, k x y * (v x ^ 2 * P x + v x ^ 2 * Q x y)
              = ∫⁻ y, (v x ^ 2 * P x * k x y + v x ^ 2 * (k x y * Q x y)) := by
                refine lintegral_congr fun y => ?_
                ring
            _ = v x ^ 2 * P x * (∫⁻ y, k x y) + v x ^ 2 * ∫⁻ y, k x y * Q x y := by
                rw [lintegral_add_left ((hkx x).const_mul _), lintegral_const_mul _ (hkx x),
                  lintegral_const_mul _ (k4 x)]
            _ ≤ v x ^ 2 * P x * 1 +
                v x ^ 2 * (c * (ENNReal.ofReal (5 / 4) * P x + 5)) := by
                gcongr
                · exact hk1 x
                · exact hg x
            _ = _ := by ring
      _ = _ := by
          have m1 : Measurable fun x => v x ^ 2 * P x := (hv.pow_const 2).mul hPm
          have m2 : Measurable fun x => v x ^ 2 := hv.pow_const 2
          have m3 : Measurable fun x =>
              ENNReal.ofReal (5 / 4) * (v x ^ 2 * P x) + 5 * v x ^ 2 :=
            (m1.const_mul _).add (m2.const_mul _)
          rw [lintegral_add_left m1, lintegral_const_mul _ m3,
            lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
            lintegral_const_mul _ m2]
  refine s1.trans ?_
  gcongr
  refine le_trans ?_ s4
  have := s2.le.trans s3
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 this

theorem en_exp {t : ℝ} (ht : |t| ≤ 1 / 4) : (Real.exp t - 1) ^ 2 ≤ 2 * t ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  have h2 : |Real.exp t - 1| ≤ 5 / 4 * |t| := by
    have h3 : |Real.exp t - 1| ≤ |Real.exp t - 1 - t| + |t| := by
      simpa using abs_add_le (Real.exp t - 1 - t) t
    have h4 : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg t]
  have h5 : (Real.exp t - 1) ^ 2 ≤ (5 / 4 * |t|) ^ 2 := by
    rw [← sq_abs (Real.exp t - 1)]
    gcongr
  rw [mul_pow, sq_abs] at h5
  nlinarith [sq_nonneg t]

/-- the weight -/
noncomputable def en_phi (u : E d → ℝ) (lam l' : ℝ) (x : E d) : ℝ :=
  Real.exp (lam * max (l' - u x) 0) - 1

theorem en_phi_nonneg (u : E d → ℝ) {lam : ℝ} (hlam : 0 < lam) (l' : ℝ) (x : E d) :
    0 ≤ en_phi u lam l' x := by
  unfold en_phi
  have : 0 ≤ lam * max (l' - u x) 0 := by positivity
  linarith [Real.one_le_exp this]

theorem en_phi_meas {u : E d → ℝ} (hu : Measurable u) (lam l' : ℝ) :
    Measurable (en_phi u lam l') := by
  unfold en_phi
  fun_prop

theorem en_phi_diff {u : E d → ℝ} {lam δ l' : ℝ} (hlam : 0 < lam) (hδ : lam * δ ≤ 1 / 4)
    {x y : E d} (h1 : |u x - u y| ≤ dist x y) (h2 : dist x y ≤ δ) :
    (en_phi u lam l' x - en_phi u lam l' y) ^ 2 / 2 ≤
      lam ^ 2 * (en_phi u lam l' x + 1) ^ 2 * dist x y ^ 2 := by
  unfold en_phi
  set a := max (l' - u x) 0
  set b := max (l' - u y) 0
  have hab : |b - a| ≤ dist x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have : l' - u y - (l' - u x) = u x - u y := by ring
    rw [this]; exact h1
  have ht : |lam * (b - a)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |b - a| ≤ lam * δ := by gcongr; exact hab.trans h2
      _ ≤ _ := hδ
  have h3 := en_exp ht
  have h4 : Real.exp (lam * b) = Real.exp (lam * a) * Real.exp (lam * (b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : (lam * (b - a)) ^ 2 ≤ lam ^ 2 * dist x y ^ 2 := by
    rw [mul_pow, ← sq_abs (b - a)]; gcongr
  have h6 : 0 ≤ Real.exp (lam * a) ^ 2 := by positivity
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h3 h6, mul_le_mul_of_nonneg_left h5 h6]

theorem en_grad (hd : 0 < d) {W : Set (E d × E d)} {u : E d → ℝ} {lam δ l' : ℝ}
    (hlam : 0 < lam) (hδ : lam * δ ≤ 1 / 4)
    (hWu : ∀ x y, (x, y) ∈ W → |u x - u y| ≤ dist x y ∧ dist x y ≤ δ)
    {h : ℝ} (hh : 0 < h) (x : E d) :
    ∫⁻ y, ker W h x y * ENNReal.ofReal ((en_phi u lam l' x - en_phi u lam l' y) ^ 2 / 2) ≤
      ENNReal.ofReal (5 / 4 * d * h * lam ^ 2) *
        (ENNReal.ofReal (5 / 4) * ENNReal.ofReal (en_phi u lam l' x ^ 2) + 5) := by
  set p := en_phi u lam l' x
  have hm : Measurable fun y : E d => ENNReal.ofReal (heat h x y * dist x y ^ 2) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have := (en_heat_meas (d := d) h).comp (measurable_prodMk_left (x := x))
    exact this.mul ((measurable_const.dist measurable_id).pow_const 2)
  have h1 : ∀ y, ker W h x y * ENNReal.ofReal ((p - en_phi u lam l' y) ^ 2 / 2) ≤
      ENNReal.ofReal (lam ^ 2 * (p + 1) ^ 2) * ENNReal.ofReal (heat h x y * dist x y ^ 2) := by
    intro y
    by_cases hxy : (x, y) ∈ W
    · obtain ⟨h1, h2⟩ := hWu x y hxy
      have h3 := en_phi_diff (l' := l') hlam hδ h1 h2
      have h0 := en_heat_nonneg hh x y
      refine (mul_le_mul_left (en_ker_le W h x y) _).trans ?_
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ heat h x y * (lam ^ 2 * (p + 1) ^ 2 * dist x y ^ 2) := by gcongr
        _ = _ := by ring
    · have : ker W h x y = 0 := by unfold ker; rw [indicator_of_notMem hxy, mul_zero]
      rw [this, zero_mul]; exact zero_le
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (lam ^ 2 * (p + 1) ^ 2) *
        ENNReal.ofReal (heat h x y * dist x y ^ 2) := lintegral_mono h1
    _ = ENNReal.ofReal (lam ^ 2 * (p + 1) ^ 2) *
        ∫⁻ y, ENNReal.ofReal (heat h x y * dist x y ^ 2) := lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal (lam ^ 2 * (p + 1) ^ 2) * ENNReal.ofReal (5 / 4 * d * h) := by
        gcongr; exact heat_second hd hh x
    _ ≤ _ := by
        have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
        rw [h5, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (p + 1) ^ 2 ≤ 5 / 4 * p ^ 2 + 5 := by nlinarith [sq_nonneg (p / 2 - 2)]
        calc _ = 5 / 4 * d * h * lam ^ 2 * (p + 1) ^ 2 := by ring
          _ ≤ _ := by gcongr

/-- solving the energy inequality for the energy -/
theorem en_solve {A S : ℝ≥0∞} (hA : A ≠ ∞) (hS : S ≠ ∞) {c : ℝ} (hc : 0 < c)
    (h : A ≤ ENNReal.ofReal (1 / (1 + 8 / 5 * c)) *
      (A + ENNReal.ofReal c * (ENNReal.ofReal (5 / 4) * A + 5 * S))) :
    A ≤ 15 * S := by
  lift A to NNReal using hA
  lift S to NNReal using hS
  have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
  have h15 : (15 : ℝ≥0∞) = ENNReal.ofReal 15 := by simp
  have hA' : (A : ℝ≥0∞) = ENNReal.ofReal A := by simp
  have hS' : (S : ℝ≥0∞) = ENNReal.ofReal S := by simp
  have a0 : (0 : ℝ) ≤ A := A.2
  have s0 : (0 : ℝ) ≤ S := S.2
  rw [h15, hA', hS', ← ENNReal.ofReal_mul (by positivity)]
  rw [h5, hA', hS', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : c * (7 / 20 * A) ≤ c * (5 * S) := by nlinarith
  have := le_of_mul_le_mul_left h7 hc
  linarith

theorem energy (hd : 0 < d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hΩf : volume Ω ≠ ∞)
    {W : Set (E d × E d)} (hW : MeasurableSet W) (hsym : ∀ x y, (x, y) ∈ W → (y, x) ∈ W)
    (hWΩ : ∀ x y, (x, y) ∈ W → x ∈ Ω) {u : E d → ℝ} (hu : Measurable u) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : lam * δ ≤ 1 / 4)
    (hWu : ∀ x y, (x, y) ∈ W → |u x - u y| ≤ dist x y ∧ dist x y ≤ δ)
    (h0 : ∀ x ∈ Ω, 0 ≤ u x)
    {h : ℝ} (hh : 0 < h) {l l' : ℝ} (hll : l < l') (n : ℕ) :
    ∫⁻ x in Ω ∩ {x | u x < l},
      (vit W (Ω ∩ {x | l' ≤ u x}) h (1 / (1 + 2 * d * lam ^ 2 * h)) n x) ^ 2 ≤
      ENNReal.ofReal (100 * Real.exp (-2 * lam * (l' - l))) * volume Ω := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set G : Set (E d) := Ω ∩ {x | l' ≤ u x} with hGdef
  have hG : MeasurableSet G := hΩ.inter (measurableSet_le measurable_const hu)
  set θ : ℝ := 1 / (1 + 2 * d * lam ^ 2 * h) with hθdef
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by positivity)]
    have : 0 ≤ 2 * d * lam ^ 2 * h := by positivity
    linarith
  set v := vit W G h θ n with hvdef
  have hvm : Measurable v := en_vit_meas hW hG h θ n
  have hv1 : ∀ x, v x ≤ 1 := en_vit_le hd W G hh hθ1 n
  have hv0 : ∀ x, x ∉ Ω → v x = 0 := fun x hx =>
    en_vit_off (inter_subset_left) hWΩ h θ n hx
  set φ := en_phi u lam l' with hφdef
  have hφm : Measurable φ := en_phi_meas hu lam l'
  have hφ0 : ∀ x, 0 ≤ φ x := en_phi_nonneg u hlam l'
  have hvs : ∀ x, φ x ≠ 0 → v x ≤ ENNReal.ofReal θ * ∫⁻ y, ker W h x y * v y := by
    intro x hx
    refine en_vit_sub W G h θ n fun hxG => hx ?_
    have h1 : l' - u x ≤ 0 := by linarith [hxG.2.out]
    simp [hφdef, en_phi, max_eq_right h1]
  have core := en_core (en_ker_meas hW h) (en_ker_symm hsym h) (en_ker_mass hd W hh) hvm hv1 hφm
    hvs (en_grad (l' := l') hd hlam hδ hWu hh)
  set A := ∫⁻ x, v x ^ 2 * ENNReal.ofReal (φ x ^ 2) with hAdef
  set S := ∫⁻ x, v x ^ 2 with hSdef
  have hvΩ : ∀ x, v x ^ 2 ≤ Ω.indicator 1 x := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]; exact pow_le_one₀ (zero_le) (hv1 x)
    · rw [hv0 x hx]; simp
  have hSΩ : S ≤ volume Ω := by
    calc S ≤ ∫⁻ x, Ω.indicator 1 x := lintegral_mono hvΩ
      _ = volume Ω := lintegral_indicator_one hΩ
  have hS : S ≠ ∞ := ne_top_of_le_ne_top hΩf hSΩ
  have hA : A ≠ ∞ := by
    have h1 : A ≤ ENNReal.ofReal (Real.exp (lam * |l'|) ^ 2) * volume Ω := by
      calc A ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * |l'|) ^ 2) * Ω.indicator 1 x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Ω
            · rw [mul_comm]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hvΩ x)
              have h2 : φ x ≤ Real.exp (lam * |l'|) := by
                have h3 : max (l' - u x) 0 ≤ |l'| :=
                  max_le (by linarith [h0 x hx, le_abs_self l']) (abs_nonneg _)
                have h4 : Real.exp (lam * max (l' - u x) 0) ≤ Real.exp (lam * |l'|) := by
                  gcongr
                simp only [hφdef, en_phi]; linarith
              have := hφ0 x
              gcongr
            · simp [hv0 x hx]
        _ = _ := by
            rw [lintegral_const_mul _ (measurable_one.indicator hΩ), lintegral_indicator_one hΩ]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩf) h1
  have hc : (0 : ℝ) < 5 / 4 * d * h * lam ^ 2 := by positivity
  have hθ2 : θ = 1 / (1 + 8 / 5 * (5 / 4 * d * h * lam ^ 2)) := by
    rw [hθdef]; congr 2; ring
  rw [hθ2] at core
  have hAS : A ≤ 15 * S := en_solve hA hS hc core
  have hpt : ∀ x, u x < l → v x ^ 2 ≤ ENNReal.ofReal (Real.exp (-2 * lam * (l' - l))) *
      (ENNReal.ofReal (5 / 4) * (v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) + 5 * v x ^ 2) := by
    intro x hx
    have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * lam * (l' - l)) * (5 / 4 * φ x ^ 2 + 5) := by
      have h2 : Real.exp (lam * (l' - l)) ≤ φ x + 1 := by
        simp only [hφdef, en_phi, sub_add_cancel]
        gcongr
        exact le_max_of_le_left (by linarith)
      have h3 : Real.exp (lam * (l' - l)) ^ 2 ≤ (φ x + 1) ^ 2 := by gcongr
      have h4 : (φ x + 1) ^ 2 ≤ 5 / 4 * φ x ^ 2 + 5 := by nlinarith [sq_nonneg (φ x / 2 - 2)]
      calc (1 : ℝ) = Real.exp (-2 * lam * (l' - l)) * Real.exp (lam * (l' - l)) ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
            congr 1; push_cast; ring
        _ ≤ _ := by gcongr; exact h3.trans h4
    calc v x ^ 2 = v x ^ 2 * ENNReal.ofReal 1 := by simp
      _ ≤ v x ^ 2 * ENNReal.ofReal (Real.exp (-2 * lam * (l' - l)) * (5 / 4 * φ x ^ 2 + 5)) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), h5]
          ring
  have m2 : Measurable fun x => v x ^ 2 := hvm.pow_const 2
  have m1 : Measurable fun x => v x ^ 2 * ENNReal.ofReal (φ x ^ 2) :=
    m2.mul (ENNReal.measurable_ofReal.comp (hφm.pow_const 2))
  calc ∫⁻ x in Ω ∩ {x | u x < l}, v x ^ 2
      ≤ ∫⁻ x in Ω ∩ {x | u x < l}, ENNReal.ofReal (Real.exp (-2 * lam * (l' - l))) *
        (ENNReal.ofReal (5 / 4) * (v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) + 5 * v x ^ 2) :=
        setLIntegral_mono' (hΩ.inter (measurableSet_lt hu measurable_const))
          fun x hx => hpt x hx.2
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-2 * lam * (l' - l))) *
        (ENNReal.ofReal (5 / 4) * (v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) + 5 * v x ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-2 * lam * (l' - l))) *
        (ENNReal.ofReal (5 / 4) * A + 5 * S) := by
        have m3 : Measurable fun x =>
            ENNReal.ofReal (5 / 4) * (v x ^ 2 * ENNReal.ofReal (φ x ^ 2)) + 5 * v x ^ 2 :=
          (m1.const_mul _).add (m2.const_mul _)
        rw [lintegral_const_mul _ m3, lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
          lintegral_const_mul _ m2]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * lam * (l' - l))) *
        (ENNReal.ofReal (5 / 4) * (15 * volume Ω) + 5 * volume Ω) := by
        gcongr
        exact hAS.trans (by gcongr)
    _ ≤ _ := by
        have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
        have h15 : (15 : ℝ≥0∞) = ENNReal.ofReal 15 := by simp
        rw [← mul_assoc, ← add_mul, ← mul_assoc, h5, h15, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        linarith [Real.exp_pos (-2 * lam * (l' - l))]

/-! ### helper 3: routes, topology, discretisation -/

theorem rt_route_nonneg {D : Set (E d)} {o x : E d} {l : ℝ} (h : Route D o x l) : 0 ≤ l := by
  induction h with
  | start h => exact le_rfl
  | step _ _ ih => exact add_nonneg ih dist_nonneg

theorem rt_route_mem {D : Set (E d)} {o x : E d} {l : ℝ} (h : Route D o x l) : x ∈ D := by
  induction h with
  | start h => exact h
  | step _ hs _ => exact hs (right_mem_segment ℝ _ _)

theorem reach_subset {D : Set (E d)} (o : E d) : reach D o ⊆ D := by
  rintro x ⟨l, h⟩
  exact rt_route_mem h

theorem rt_rd_bdd (D : Set (E d)) (o x : E d) : BddBelow {l | Route D o x l} :=
  ⟨0, fun _ h => rt_route_nonneg h⟩

theorem rt_rd_step {D : Set (E d)} {o x y : E d} (hx : x ∈ reach D o)
    (hxy : segment ℝ x y ⊆ D) : rd D o y ≤ rd D o x + dist x y := by
  have : rd D o y - dist x y ≤ rd D o x := by
    refine le_csInf hx ?_
    intro l hl
    have h2 : rd D o y ≤ l + dist x y := csInf_le (rt_rd_bdd D o y) (Route.step hl hxy)
    linarith
  linarith

theorem reach_step {D : Set (E d)} {o x y : E d} (hx : x ∈ reach D o)
    (hxy : segment ℝ x y ⊆ D) :
    y ∈ reach D o ∧ |rd D o x - rd D o y| ≤ dist x y := by
  have hy : y ∈ reach D o := by
    obtain ⟨l, hl⟩ := hx
    exact ⟨_, Route.step hl hxy⟩
  refine ⟨hy, ?_⟩
  have h1 := rt_rd_step hx hxy
  have h2 := rt_rd_step hy (by rw [segment_symm]; exact hxy)
  rw [dist_comm y x] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem rt_ball {D : Set (E d)} (hD : IsOpen D) {x : E d} (hx : x ∈ D) :
    ∃ ε > 0, ∀ y, dist y x < ε → segment ℝ x y ⊆ D := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hD x hx
  exact ⟨ε, hε, fun y hy =>
    ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy).trans h⟩

theorem reach_open {D : Set (E d)} (hD : IsOpen D) (o : E d) : IsOpen (reach D o) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨ε, hε, h⟩ := rt_ball hD (reach_subset o hx)
  exact ⟨ε, hε, fun y hy => (reach_step hx (h y hy)).1⟩

theorem rd_nonneg (D : Set (E d)) (o x : E d) : 0 ≤ rd D o x :=
  Real.sInf_nonneg fun _ h => rt_route_nonneg h

theorem rd_self {D : Set (E d)} {o : E d} (ho : o ∈ D) : rd D o o = 0 :=
  le_antisymm (csInf_le (rt_rd_bdd D o o) (Route.start ho)) (rd_nonneg D o o)

theorem rd_cont {D : Set (E d)} (hD : IsOpen D) (o : E d) :
    ContinuousOn (rd D o) (reach D o) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := rt_ball hD (reach_subset o hx)
  refine ⟨min η ε, lt_min hη hε, fun y hy => ?_⟩
  have h1 := (reach_step hx (h y (lt_of_lt_of_le hy (min_le_left _ _)))).2
  rw [dist_comm, Real.dist_eq]
  rw [dist_comm x y] at h1
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy (min_le_right _ _))

theorem rt_segment_open {D : Set (E d)} (hD : IsOpen D) :
    IsOpen {p : E d × E d | segment ℝ p.1 p.2 ⊆ D} := by
  rw [Metric.isOpen_iff]
  rintro ⟨x, y⟩ hp
  have hK : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨η, hη, h⟩ := hK.exists_thickening_subset_open hD hp
  refine ⟨η, hη, ?_⟩
  rintro ⟨x', y'⟩ hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  refine (((convex_segment x y).thickening η).segment_subset ?_ ?_).trans h
  · exact Metric.mem_thickening_iff.2 ⟨x, left_mem_segment ℝ x y, hq.1⟩
  · exact Metric.mem_thickening_iff.2 ⟨y, right_mem_segment ℝ x y, hq.2⟩

theorem V_open {D : Set (E d)} (hD : IsOpen D) (o : E d) (ρ δ : ℝ) : IsOpen (V D o ρ δ) := by
  have h3 : IsOpen {p : E d × E d | dist p.1 o < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {p : E d × E d | dist p.2 o < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h5 : IsOpen {p : E d × E d | dist p.1 p.2 < δ} := isOpen_lt (by fun_prop) continuous_const
  exact ((reach_open hD o).preimage continuous_fst).inter ((rt_segment_open hD).inter
    (h3.inter (h4.inter h5)))

theorem V_symm {D : Set (E d)} (o : E d) (ρ δ : ℝ) (x y : E d) (h : (x, y) ∈ V D o ρ δ) :
    (y, x) ∈ V D o ρ δ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(reach_step h1 h2).1, ?_, h4, h3, ?_⟩
  · rw [segment_symm]; exact h2
  · rw [dist_comm]; exact h5

theorem rt_path_reach {D : Set (E d)} (hD : IsOpen D) {o : E d} (ho : o ∈ D) {c : ℝ → E d}
    (hc0 : c 0 = o) {s : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn c (Icc 0 s))
    (hsD : ∀ t ∈ Icc 0 s, c t ∈ D) : ∀ t ∈ Icc 0 s, c t ∈ reach D o := by
  have hK : IsPreconnected (c '' Icc 0 s) := isPreconnected_Icc.image c hc
  have h0 : o ∈ reach D o := ⟨0, Route.start ho⟩
  have hsub : c '' Icc 0 s ⊆ reach D o := by
    refine hK.subset_of_closure_inter_subset (reach_open hD o)
      ⟨o, ⟨0, ⟨le_rfl, hs⟩, hc0⟩, h0⟩ ?_
    rintro x ⟨hx, t, ht, rfl⟩
    obtain ⟨ε, hε, h⟩ := rt_ball hD (hsD t ht)
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hx ε hε
    refine (reach_step hy ?_).1
    rw [segment_symm]
    exact h y (by rw [dist_comm]; exact hyx)
  exact fun t ht => hsub ⟨t, ht, rfl⟩

/-- multi-scale decomposition of a single path -/
theorem decomp {D : Set (E d)} (hD : IsOpen D) {o : E d} (ho : o ∈ D) {c : ℝ → E d}
    (hc : ContinuousOn c (Ici 0)) (hc0 : c 0 = o) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {s : ℝ} (hs : s ∈ Icc 0 T) (hsD : ∀ t ∈ Icc 0 s, c t ∈ D)
    (hsr : ∀ l, Route D o (c s) l → r ≤ l) (ρ : ℕ → ℝ) :
    ∃ k : ℕ, (∃ t ∈ Icc 0 (T / 16 ^ k), ρ k ≤ dist (c t) o) ∨
      (rd D o (c (T / 16 ^ (k + 1))) < r * (1 / 8 + 7 / 8 * (1 / 2) ^ (k + 1)) ∧
        ∃ s ∈ Icc (T / 16 ^ (k + 1)) (T / 16 ^ k),
          (∀ t ∈ Icc 0 s, c t ∈ reach D o ∧ dist (c t) o < ρ k) ∧
          r * (1 / 8 + 7 / 8 * (1 / 2) ^ k) ≤ rd D o (c s)) := by
  have hcs : ContinuousOn c (Icc 0 s) := hc.mono Icc_subset_Ici_self
  have hre := rt_path_reach hD ho hc0 hs.1 hcs hsD
  have hg : ContinuousOn (fun t => rd D o (c t)) (Icc 0 s) := (rd_cont hD o).comp hcs hre
  have h0s : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.1⟩
  have hss : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  have hrs : r ≤ rd D o (c s) := le_csInf (hre s hss) hsr
  let P : ℕ → Prop := fun k => ∃ s' ∈ Icc 0 (min (T / 16 ^ k) s),
    r * (1 / 8 + 7 / 8 * (1 / 2) ^ k) ≤ rd D o (c s')
  have hP0 : P 0 := ⟨s, ⟨hs.1, le_min (by simpa using hs.2) le_rfl⟩, by
    norm_num
    exact hrs⟩
  have hPn : ∃ k, ¬ P k := by
    obtain ⟨ε, hε, h⟩ := Metric.continuousWithinAt_iff.1 (hg 0 h0s) (r / 8) (by positivity)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hT) (show (1 / 16 : ℝ) < 1 by norm_num)
    refine ⟨k, ?_⟩
    rintro ⟨s', hs', hls⟩
    have h1 : T / 16 ^ k < ε := by
      rw [lt_div_iff₀ hT, one_div, inv_pow] at hk
      rw [div_eq_inv_mul]
      exact hk
    have h2 := h (x := s') ⟨hs'.1, hs'.2.trans (min_le_right _ _)⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]
      exact lt_of_le_of_lt (hs'.2.trans (min_le_left _ _)) h1)
    simp only [hc0, rd_self ho, Real.dist_eq, sub_zero] at h2
    have h3 := (abs_lt.1 h2).2
    have h4 : (0 : ℝ) < r * (7 / 8 * (1 / 2) ^ k) := by positivity
    linarith
  obtain ⟨k, hk, hk1⟩ : ∃ k, P k ∧ ¬ P (k + 1) := by
    by_contra! H
    obtain ⟨k, hk⟩ := hPn
    exact hk (Nat.rec hP0 (fun n ih => H n ih) k)
  refine ⟨k, ?_⟩
  by_cases hleft : ∃ t ∈ Icc 0 (T / 16 ^ k), ρ k ≤ dist (c t) o
  · exact Or.inl hleft
  right
  push Not at hleft
  obtain ⟨s', hs', hls⟩ := hk
  have hs'1 := hs'.2.trans (min_le_left _ _)
  have hs'2 := hs'.2.trans (min_le_right _ _)
  have hgt : T / 16 ^ (k + 1) < s' := by
    by_contra hle
    refine hk1 ⟨s', ⟨hs'.1, le_min (not_lt.1 hle) hs'2⟩, le_trans ?_ hls⟩
    apply mul_le_mul_of_nonneg_left _ hr.le
    have : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [pow_succ]
    linarith
  refine ⟨?_, s', ⟨hgt.le, hs'1⟩, fun t ht => ⟨hre t ⟨ht.1, ht.2.trans hs'2⟩,
    hleft t ⟨ht.1, ht.2.trans hs'1⟩⟩, hls⟩
  by_contra hle
  exact hk1 ⟨T / 16 ^ (k + 1), ⟨by positivity, le_min le_rfl (hgt.le.trans hs'2)⟩, not_lt.1 hle⟩

theorem rt_grid {a b s : ℝ} (hs : s ∈ Icc a b) {N : ℕ} (hN : 0 < N) (hab : a < b) :
    ∃ i ≤ N, a + i * ((b - a) / N) ≤ s ∧ s < a + i * ((b - a) / N) + (b - a) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) hN'
  have h0 : 0 ≤ (s - a) / ((b - a) / N) := div_nonneg (sub_nonneg.2 hs.1) hh.le
  have h1 := (le_div_iff₀ hh).1 (Nat.floor_le h0)
  have h2 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((s - a) / ((b - a) / N)))
  refine ⟨⌊(s - a) / ((b - a) / N)⌋₊, ?_, by linarith, by linarith⟩
  have h3 : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
  have h4 : ((⌊(s - a) / ((b - a) / N)⌋₊ : ℕ) : ℝ) ≤ N := by
    refine le_of_mul_le_mul_right ?_ hh
    rw [h3]
    linarith [hs.2]
  exact_mod_cast h4

theorem discr {D : Set (E d)} (hD : IsOpen D) {o : E d} {c : ℝ → E d} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn c (Icc a b)) {s ρ δ l l' : ℝ} (hs : s ∈ Icc a b) (hδ : 0 < δ)
    (hsD : ∀ t ∈ Icc a s, c t ∈ reach D o ∧ dist (c t) o < ρ)
    (hl : l ≤ rd D o (c s)) (hl' : l' < l) :
    ∀ᶠ N : ℕ in atTop, ∃ i ≤ N,
      c (a + i * ((b - a) / N)) ∈ (reach D o ∩ Metric.ball o ρ) ∩ {x | l' ≤ rd D o x} ∧
      ∀ j < i, (c (a + j * ((b - a) / N)), c (a + (j + 1) * ((b - a) / N))) ∈ V D o ρ δ := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hcs : ContinuousOn c (Icc a s) := hc.mono hsub
  have hK : IsCompact (c '' Icc a s) := isCompact_Icc.image_of_continuousOn hcs
  obtain ⟨η, hη, hth⟩ := hK.exists_thickening_subset_open hD (by
    rintro _ ⟨t, ht, rfl⟩
    exact reach_subset o (hsD t ht).1)
  have hg : ContinuousOn (fun t => rd D o (c t)) (Icc a s) :=
    (rd_cont hD o).comp hcs fun t ht => (hsD t ht).1
  obtain ⟨ζ, hζ, hgs⟩ := Metric.continuousWithinAt_iff.1 (hg s ⟨hs.1, le_rfl⟩) (l - l')
    (sub_pos.2 hl')
  obtain ⟨κ, hκ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (min η δ) (lt_min hη hδ)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (b - a)).eventually
    (gt_mem_nhds (lt_min hζ hκ)), eventually_gt_atTop 0] with N hN hN0
  obtain ⟨i, hiN, hi1, hi2⟩ := rt_grid hs hN0 hab
  have hh : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.2 hab) (by exact_mod_cast hN0)
  set h := (b - a) / (N : ℝ) with hhdef
  have hgrid : ∀ j ≤ i, a + j * h ∈ Icc a s := by
    intro j hj
    have h1 : (j : ℝ) * h ≤ i * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le], by linarith⟩
  refine ⟨i, hiN, ⟨⟨(hsD _ (hgrid i le_rfl)).1, (hsD _ (hgrid i le_rfl)).2⟩, ?_⟩, ?_⟩
  · have h1 := hgs (hgrid i le_rfl) (by
      rw [Real.dist_eq, abs_lt]
      have := hN.trans_le (min_le_left _ _)
      constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h1
    show l' ≤ rd D o _
    linarith [h1.1]
  · intro j hj
    have m1 := hgrid j hj.le
    have m2 := hgrid (j + 1) hj
    rw [Nat.cast_add, Nat.cast_one] at m2
    have hd := huc _ (hsub m1) _ (hsub m2) (by
      have := hN.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    refine ⟨(hsD _ m1).1, ?_, (hsD _ m1).2, (hsD _ m2).2, hd.trans_le (min_le_right _ _)⟩
    refine ((convex_ball (c (a + j * h)) η).segment_subset (Metric.mem_ball_self hη) ?_).trans
      (Set.Subset.trans ?_ hth)
    · rw [Metric.mem_ball, dist_comm]
      exact hd.trans_le (min_le_left _ _)
    · intro z hz
      exact Metric.mem_thickening_iff.2 ⟨_, ⟨_, m1, rfl⟩, hz⟩

theorem discr_euclid {o : E d} {c : ℝ → E d} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn c (Icc 0 b)) {t ρ ρ' : ℝ} (ht : t ∈ Icc 0 b)
    (hl : ρ ≤ dist (c t) o) (hl' : ρ' < ρ) :
    ∀ᶠ N : ℕ in atTop, ∃ i ≤ N, ρ' ≤ dist (c (0 + i * (b / N))) o := by
  obtain ⟨ζ, hζ, hgs⟩ := Metric.continuousWithinAt_iff.1 (hc t ht) (ρ - ρ') (sub_pos.2 hl')
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat b).eventually
    (gt_mem_nhds hζ), eventually_gt_atTop 0] with N hN hN0
  obtain ⟨i, hiN, hi1, hi2⟩ := rt_grid ht hN0 hb
  rw [sub_zero] at hi1 hi2
  have hh : 0 < b / (N : ℝ) := div_pos hb (by exact_mod_cast hN0)
  have h0 : 0 ≤ (i : ℝ) * (b / N) := mul_nonneg (Nat.cast_nonneg _) hh.le
  refine ⟨i, hiN, ?_⟩
  have h1 := hgs (x := 0 + i * (b / N)) ⟨by linarith, hi1.trans ht.2⟩ (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have h2 := dist_triangle (c t) (c (0 + i * (b / N))) o
  rw [dist_comm (c t) (c _)] at h2
  linarith

theorem fatou_sets {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : ℕ → Set X) (C : ℝ≥0∞)
    (h : ∀ᶠ N in atTop, μ (S N) ≤ C) : μ {ω | ∀ᶠ N in atTop, ω ∈ S N} ≤ C := by
  have heq : {ω | ∀ᶠ N in atTop, ω ∈ S N} = ⋃ M : ℕ, {ω | ∀ N ≥ M, ω ∈ S N} := by
    ext ω
    simp [eventually_atTop]
  have hmono : Monotone fun M : ℕ => {ω | ∀ N ≥ M, ω ∈ S N} :=
    fun M M' hM ω hω N hN => hω N (le_trans hM hN)
  rw [heq, hmono.measure_iUnion]
  refine iSup_le fun M => ?_
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h
  have hsub : {ω | ∀ N ≥ M, ω ∈ S N} ⊆ S (max M N0) := fun ω hω => hω _ (le_max_left _ _)
  exact (measure_mono hsub).trans
    (hN0 (max M N0) (le_max_right _ _))

theorem rd_measurable {D : Set (E d)} (hD : IsOpen D) (o : E d) :
    Measurable ((reach D o).indicator (rd D o)) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact (rd_cont hD o).measurable_piecewise continuousOn_const (reach_open hD o).measurableSet

/-! ### assembly -/

theorem as_amgm (lam g : ℝ) (v : ℝ≥0∞) (hv : v ≤ 1) :
    v ≤ ENNReal.ofReal (Real.exp (lam * g)) * v ^ 2 + ENNReal.ofReal (Real.exp (-(lam * g))) := by
  have hvt : v ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  obtain ⟨w, rfl⟩ : ∃ w : NNReal, v = w := ⟨v.toNNReal, (ENNReal.coe_toNNReal hvt).symm⟩
  have hw : (w : ℝ≥0∞) = ENNReal.ofReal (w : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  rw [hw, ← ENNReal.ofReal_pow (NNReal.coe_nonneg w), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (lam * g) * Real.exp (-(lam * g)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (lam * g)
  have hF := Real.exp_pos (-(lam * g))
  set e := Real.exp (lam * g)
  set f := Real.exp (-(lam * g))
  have h2 : 0 ≤ (e * w - 1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ f * (e * w - 1) ^ 2 := by positivity
  have h4 : f * (e * w - 1) ^ 2 = e * w ^ 2 - 2 * w + f := by
    linear_combination ((e * w ^ 2 : ℝ) - 2 * w) * h1
  have h5 : (0 : ℝ) ≤ w := w.2
  linarith

theorem scale (hd : 0 < d) {D : Set (E d)} (hD : IsOpen D) {o : E d}
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℝ → X → E d} (hB : Brownian μ o B) {a b ρ l l' l'' lam : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 0 < ρ) (hl : l < l') (hl' : l' < l'') (hlam : 0 < lam) :
    μ {ω | ContinuousOn (fun t => B t ω) (Ici 0) ∧ rd D o (B a ω) < l ∧
        ∃ s ∈ Icc a b, (∀ t ∈ Icc 0 s, B t ω ∈ reach D o ∧ dist (B t ω) o < ρ) ∧
          l'' ≤ rd D o (B s ω)} ≤
      ENNReal.ofReal (101 * (8 : ℝ) ^ d *
        Real.exp (2 * d * lam ^ 2 * (b - a) - lam * (l' - l) + ρ ^ 2 / (128 * a))) := by
  classical
  set Ω : Set (E d) := reach D o ∩ Metric.ball o ρ with hΩdef
  set u : E d → ℝ := (reach D o).indicator (rd D o) with hu
  have hum : Measurable u := rd_measurable hD o
  have hΩm : MeasurableSet Ω := ((reach_open hD o).inter Metric.isOpen_ball).measurableSet
  have hΩv : volume Ω ≤ volume (Metric.ball o ρ) := measure_mono inter_subset_right
  have hΩf : volume Ω ≠ ∞ := (hΩv.trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have huΩ : ∀ x ∈ reach D o, u x = rd D o x := fun x hx => indicator_of_mem hx _
  set δ : ℝ := 1 / (4 * lam) with hδ
  have hδ0 : 0 < δ := by positivity
  set W := V D o ρ δ with hWdef
  have hWm : MeasurableSet W := (V_open hD o ρ δ).measurableSet
  set G : Set (E d) := Ω ∩ {x | l' ≤ u x} with hGdef
  have hGm : MeasurableSet G := hΩm.inter (measurableSet_le measurable_const hum)
  set A : Set (E d) := Ω ∩ {x | u x < l} with hAdef
  have hAm : MeasurableSet A := hΩm.inter (measurableSet_lt hum measurable_const)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ N : ℕ, 0 < N → μ ({ω | B a ω ∈ A} ∩ Hit B W G a ((b - a) / N) N) ≤
      ENNReal.ofReal (101 * (8 : ℝ) ^ d *
        Real.exp (2 * d * lam ^ 2 * (b - a) - lam * (l' - l) + ρ ^ 2 / (128 * a))) := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set h : ℝ := (b - a) / N with hh
    have hh0 : 0 < h := div_pos (by linarith) hN'
    have hq : 0 < 1 + 2 * d * lam ^ 2 * h := by positivity
    set θ : ℝ := 1 / (1 + 2 * d * lam ^ 2 * h) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := by
      rw [hθ, div_le_one hq]; have : 0 ≤ 2 * d * lam ^ 2 * h := by positivity
      linarith
    have hinv : ENNReal.ofReal (1 + 2 * d * lam ^ 2 * h) * ENNReal.ofReal θ = 1 := by
      rw [← ENNReal.ofReal_mul hq.le, hθ, mul_one_div_cancel hq.ne', ENNReal.ofReal_one]
    set q : ℝ≥0∞ := ENNReal.ofReal (1 + 2 * d * lam ^ 2 * h) with hqdef
    have hq1 : 1 ≤ q := by
      rw [hqdef, ENNReal.one_le_ofReal]; have : 0 ≤ 2 * d * lam ^ 2 * h := by positivity
      linarith
    have hvm : ∀ n, Measurable (vit W G h θ n) := en_vit_meas hWm hGm h θ
    have hP := process μ hB hWm hGm hh0 (fun n x => q ^ n * vit W G h θ n x)
      (fun n => (hvm n).const_mul _) (by
        intro n x hx
        have : vit W G h θ n x = 1 := en_vit_mem h θ n hx
        rw [this, mul_one]; exact one_le_pow₀ hq1) (by
        intro n x hx
        have h1 : ∫⁻ y, ker W h x y * (q ^ n * vit W G h θ n y) =
            q ^ n * ∫⁻ y, ker W h x y * vit W G h θ n y := by
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          congr 1; ext y; ring
        rw [h1]
        have h2 : vit W G h θ (n + 1) x =
            ENNReal.ofReal θ * ∫⁻ y, ker W h x y * vit W G h θ n y := by
          simp [vit, hx]
        rw [h2, pow_succ]
        calc q ^ n * ∫⁻ y, ker W h x y * vit W G h θ n y
            = q ^ n * (q * ENNReal.ofReal θ) * ∫⁻ y, ker W h x y * vit W G h θ n y := by
              rw [hinv, mul_one]
          _ ≤ _ := le_of_eq (by ring)) N ha.le hAm
    refine hP.trans ?_
    rw [initial μ hB ha (((hvm N).const_mul _).indicator hAm)]
    have hpk : ∀ y, heat a o y ≤ peak d a := by
      intro y
      unfold heat
      refine mul_le_of_le_one_right (pr_peak_pos d ha).le ?_
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg (dist o y)]
    have hen := energy hd hΩm hΩf hWm (fun x y => V_symm o ρ δ x y)
      (fun x y hxy => ⟨hxy.1, hxy.2.2.1⟩) hum hlam (δ := δ) (by rw [hδ]; field_simp; norm_num)
      (fun x y hxy => by
        have h1 := reach_step hxy.1 hxy.2.1
        rw [huΩ x hxy.1, huΩ y h1.1]
        exact ⟨h1.2, hxy.2.2.2.2.le⟩)
      (fun x hx => by rw [huΩ x hx.1]; exact rd_nonneg D o x) hh0 hl N
    have hint : ∫⁻ x in A, vit W G h θ N x ≤
        ENNReal.ofReal (101 * Real.exp (-(lam * (l' - l)))) * volume (Metric.ball o ρ) := by
      calc ∫⁻ x in A, vit W G h θ N x
          ≤ ∫⁻ x in A, (ENNReal.ofReal (Real.exp (lam * (l' - l))) * (vit W G h θ N x) ^ 2 +
              ENNReal.ofReal (Real.exp (-(lam * (l' - l))))) :=
            lintegral_mono fun x => as_amgm lam (l' - l) _ (en_vit_le hd W G hh0 hθ1 N x)
        _ = ENNReal.ofReal (Real.exp (lam * (l' - l))) * (∫⁻ x in A, (vit W G h θ N x) ^ 2) +
              ENNReal.ofReal (Real.exp (-(lam * (l' - l)))) * volume A := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness)]
            simp
        _ ≤ ENNReal.ofReal (Real.exp (lam * (l' - l))) *
              (ENNReal.ofReal (100 * Real.exp (-2 * lam * (l' - l))) * volume Ω) +
              ENNReal.ofReal (Real.exp (-(lam * (l' - l)))) * volume Ω := by
            gcongr
            exact inter_subset_left
        _ = ENNReal.ofReal (101 * Real.exp (-(lam * (l' - l)))) * volume Ω := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            have : Real.exp (lam * (l' - l)) * Real.exp (-2 * lam * (l' - l)) =
                Real.exp (-(lam * (l' - l))) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination 100 * this
        _ ≤ _ := by gcongr
    have hqN : q ^ N ≤ ENNReal.ofReal (Real.exp (2 * d * lam ^ 2 * (b - a))) := by
      rw [hqdef, ← ENNReal.ofReal_pow hq.le]
      apply ENNReal.ofReal_le_ofReal
      calc (1 + 2 * d * lam ^ 2 * h) ^ N ≤ (Real.exp (2 * d * lam ^ 2 * h)) ^ N := by
            gcongr; linarith [Real.add_one_le_exp (2 * d * lam ^ 2 * h)]
        _ = _ := by
            rw [← Real.exp_nat_mul]; congr 1; rw [hh]; field_simp
    calc ∫⁻ y, ENNReal.ofReal (heat a o y) * A.indicator (fun x => q ^ N * vit W G h θ N x) y
        ≤ ∫⁻ y, A.indicator (fun x => ENNReal.ofReal (peak d a) * q ^ N * vit W G h θ N x) y := by
          apply lintegral_mono
          intro y
          by_cases hy : y ∈ A
          · simp only [indicator_of_mem hy]
            rw [mul_assoc]; gcongr; exact hpk y
          · simp [indicator_of_notMem hy]
      _ = ENNReal.ofReal (peak d a) * q ^ N * ∫⁻ x in A, vit W G h θ N x := by
          rw [lintegral_indicator hAm, lintegral_const_mul _ (hvm N)]
      _ ≤ ENNReal.ofReal (peak d a) * ENNReal.ofReal (Real.exp (2 * d * lam ^ 2 * (b - a))) *
            (ENNReal.ofReal (101 * Real.exp (-(lam * (l' - l)))) * volume (Metric.ball o ρ)) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (2 * d * lam ^ 2 * (b - a))) *
            ENNReal.ofReal (101 * Real.exp (-(lam * (l' - l)))) *
            (ENNReal.ofReal (peak d a) * volume (Metric.ball o ρ)) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (2 * d * lam ^ 2 * (b - a))) *
            ENNReal.ofReal (101 * Real.exp (-(lam * (l' - l)))) *
            ENNReal.ofReal ((8 : ℝ) ^ d * Real.exp (ρ ^ 2 / (128 * a))) := by
          gcongr; exact peak_vol hd ha hρ o
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp : Real.exp (2 * d * lam ^ 2 * (b - a) - lam * (l' - l) + ρ ^ 2 / (128 * a)) =
              Real.exp (2 * d * lam ^ 2 * (b - a)) * Real.exp (-(lam * (l' - l))) *
                Real.exp (ρ ^ 2 / (128 * a)) := by
            rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
          rw [hexp]; ring
  refine le_trans (measure_mono ?_) (fatou_sets μ
    (fun N : ℕ => {ω | B a ω ∈ A} ∩ Hit B W G a ((b - a) / N) N) _
    ((eventually_gt_atTop 0).mono key))
  rintro ω ⟨hc, hla, s, hs, hsD, hsl⟩
  have hcc : ContinuousOn (fun t => B t ω) (Icc a b) :=
    hc.mono fun t ht => ha.le.trans ht.1
  have := discr hD hab hcc hs hδ0 (fun t ht => hsD t ⟨ha.le.trans ht.1, ht.2⟩) hsl hl'
  refine this.mono ?_
  rintro N ⟨i, hi, hiG, hij⟩
  have hBa := hsD a ⟨ha.le, hs.1⟩
  refine ⟨⟨⟨hBa.1, hBa.2⟩, ?_⟩, i, hi, ⟨hiG.1, ?_⟩, hij⟩
  · change u (B a ω) < l
    rw [huΩ _ hBa.1]; exact hla
  · change l' ≤ u _
    rw [huΩ _ hiG.1.1]; exact hiG.2

theorem as_pow4 (k : ℕ) : (k : ℝ) + 1 ≤ 4 ^ k := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) k
  norm_num at this
  linarith [this, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem as_exp_small {X : ℝ} (hX0 : 0 < X) (hX : 2 ≤ Real.exp X) (k : ℕ) :
    Real.exp (-(X * 4 ^ k)) ≤ Real.exp (-X) * (1 / 2) ^ k := by
  have h1 : Real.exp (-X) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hX
  calc Real.exp (-(X * 4 ^ k)) ≤ Real.exp (-X + k * (-X)) := by
        apply Real.exp_le_exp.mpr; nlinarith [as_pow4 k]
    _ = Real.exp (-X) * (Real.exp (-X)) ^ k := by rw [Real.exp_add, ← Real.exp_nat_mul]
    _ ≤ _ := by gcongr

theorem as_term (d : ℕ) {X : ℝ} (hX0 : 0 < X) (hX : 2 ≤ Real.exp X) (hdX : (2 : ℝ) ^ d ≤ Real.exp X)
    (k : ℕ) :
    (2 : ℝ) ^ d * Real.exp (-(X * 4 ^ k)) +
      101 * (8 : ℝ) ^ d * Real.exp (-(9 * (X * 4 ^ k)) + X * 4 ^ k) ≤
      (((2 : ℝ) ^ d + 101) * Real.exp (-X)) * (1 / 2) ^ k := by
  have h1 := as_exp_small hX0 hX k
  have h8 : (8 : ℝ) ^ d ≤ Real.exp (3 * X) := by
    calc (8 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (Real.exp X) ^ 3 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (8 : ℝ) ^ d * Real.exp (-(9 * (X * 4 ^ k)) + X * 4 ^ k) ≤ Real.exp (-(X * 4 ^ k)) := by
    calc _ ≤ Real.exp (3 * X) * Real.exp (-(9 * (X * 4 ^ k)) + X * 4 ^ k) := by gcongr
      _ = Real.exp (3 * X + (-(9 * (X * 4 ^ k)) + X * 4 ^ k)) := by rw [← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [as_pow4 k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h3 : (0 : ℝ) < 2 ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]

theorem as_main (hd : 0 < d) {D : Set (E d)} (hD : IsOpen D) {o : E d} (ho : o ∈ D)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℝ → X → E d} (hB : Brownian μ o B) {T R x : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hx : x = R ^ 2 / (512 * d * T)) (hdx : (2 : ℝ) ^ d ≤ Real.exp x) :
    μ (crossing D o B T R) ≤ ENNReal.ofReal (2 * (((2 : ℝ) ^ d + 101) * Real.exp (-x))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < x := by rw [hx]; positivity
  have h2x : 2 ≤ Real.exp x := by
    refine le_trans ?_ hdx
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  set r : ℝ := 13 / 14 * R with hr
  have hr0 : 0 < r := by positivity
  set ρ : ℕ → ℝ := fun k => Real.sqrt (8 * x * T / 4 ^ k) with hρ
  have hρ0 : ∀ k, 0 < ρ k := fun k => Real.sqrt_pos.mpr (by positivity)
  have hρ2 : ∀ k, ρ k ^ 2 = 8 * x * T / 4 ^ k := fun k => Real.sq_sqrt (by positivity)
  set L : ℕ → ℝ := fun k => r * (1 / 8 + 7 / 8 * (1 / 2) ^ k) with hL
  set g : ℕ → ℝ := fun k => 3 / 8 * R * (1 / 2) ^ k with hg
  have hg0 : ∀ k, 0 < g k := fun k => by positivity
  have hLg : ∀ k, L (k + 1) + g k < L k := by
    intro k
    have : (0 : ℝ) < R * (1 / 2) ^ k := by positivity
    simp only [hL, hg, hr, pow_succ]
    nlinarith
  set S1 : ℕ → Set X := fun k => {ω | ContinuousOn (fun t => B t ω) (Ici 0) ∧
      ∃ t ∈ Icc 0 (T / 16 ^ k), ρ k ≤ dist (B t ω) o} with hS1
  set S2 : ℕ → Set X := fun k => {ω | ContinuousOn (fun t => B t ω) (Ici 0) ∧
      rd D o (B (T / 16 ^ (k + 1)) ω) < L (k + 1) ∧
        ∃ s ∈ Icc (T / 16 ^ (k + 1)) (T / 16 ^ k),
          (∀ t ∈ Icc 0 s, B t ω ∈ reach D o ∧ dist (B t ω) o < ρ k) ∧
          L k ≤ rd D o (B s ω)} with hS2
  have h1 : ∀ k, μ (S1 k) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * Real.exp (-(x * 4 ^ k))) := by
    intro k
    set b : ℝ := T / 16 ^ k with hb
    have hb0 : 0 < b := by positivity
    set ρ' : ℝ := Real.sqrt (ρ k ^ 2 / 2) with hρ'
    have hρ'0 : 0 < ρ' := Real.sqrt_pos.mpr (by have := hρ0 k; positivity)
    have hρ'2 : ρ' ^ 2 = ρ k ^ 2 / 2 := Real.sq_sqrt (by positivity)
    have hlt : ρ' < ρ k := by
      apply lt_of_pow_lt_pow_left₀ 2 (hρ0 k).le
      rw [hρ'2]; have := pow_pos (hρ0 k) 2; linarith
    refine le_trans (measure_mono ?_) (fatou_sets μ
      (fun N : ℕ => Hit B univ {y | ρ' ≤ dist y o} 0 (b / N) N) _
      ((eventually_gt_atTop 0).mono fun N hN => ?_))
    · rintro ω ⟨hc, t, ht, hρt⟩
      refine (discr_euclid hb0 (hc.mono fun t ht => ht.1) ht hρt hlt).mono ?_
      rintro N ⟨i, hi, hiG⟩
      exact ⟨i, hi, hiG, fun j _ => mem_univ _⟩
    · refine (euclid_exit hd μ hB hb0 hρ'0 hN).trans (le_of_eq ?_)
      congr 3
      rw [neg_div, hρ'2, hρ2, hb]
      congr 1
      have h16 : (16 : ℝ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
      rw [h16]; field_simp; norm_num
  have h2 : ∀ k, μ (S2 k) ≤ ENNReal.ofReal (101 * (8 : ℝ) ^ d *
      Real.exp (-(9 * (x * 4 ^ k)) + x * 4 ^ k)) := by
    intro k
    set b : ℝ := T / 16 ^ k with hb
    have hb0 : 0 < b := by positivity
    have hab : T / 16 ^ (k + 1) = b / 16 := by rw [hb, pow_succ]; field_simp
    set lam : ℝ := g k / (4 * d * b) with hlam
    have hlam0 : 0 < lam := by have := hg0 k; positivity
    have := scale hd hD μ hB (a := T / 16 ^ (k + 1)) (b := b) (ρ := ρ k) (l := L (k + 1))
      (l' := L (k + 1) + g k) (l'' := L k) (lam := lam) (by positivity)
      (by rw [hab]; linarith) (hρ0 k) (by linarith [hg0 k]) (hLg k) hlam0
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr ?_ * Real.exp ?_
    have h16 : (16 : ℝ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
    have hgk : g k ^ 2 = 9 / 64 * R ^ 2 / 4 ^ k := by
      simp only [hg]
      have h4 : (((1 : ℝ) / 2) ^ k) ^ 2 = 1 / 4 ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num,
          div_pow, one_pow]
      rw [mul_pow, mul_pow, h4]; ring
    have e1 : 2 * d * lam ^ 2 * b - lam * g k = -(9 * (x * 4 ^ k)) := by
      have : 2 * d * lam ^ 2 * b - lam * g k = -(g k ^ 2 / (8 * d * b)) := by
        rw [hlam]; field_simp; ring
      rw [this, hgk, hx, hb, h16]; field_simp; norm_num
    have e2 : ρ k ^ 2 / (128 * (T / 16 ^ (k + 1))) = x * 4 ^ k := by
      rw [hab, hρ2, hb, h16]; field_simp; norm_num
    have e3 : 0 ≤ 2 * d * lam ^ 2 * (T / 16 ^ (k + 1)) := by positivity
    rw [e2]
    nlinarith
  have hcover : crossing D o B T R ≤ᵐ[μ] ⋃ k, (S1 k ∪ S2 k) := by
    filter_upwards [hB.1] with ω hω hcr
    obtain ⟨s, hs, hsD, hsr⟩ := hcr r hr0 (by rw [hr]; linarith)
    obtain ⟨k, hk⟩ := decomp hD ho (c := fun t => B t ω) hω.2 hω.1 hT hr0 hs hsD hsr ρ
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rcases hk with hk | hk
    · exact Or.inl ⟨hω.2, hk⟩
    · exact Or.inr ⟨hω.2, hk⟩
  calc μ (crossing D o B T R) ≤ μ (⋃ k, (S1 k ∪ S2 k)) := measure_mono_ae hcover
    _ ≤ ∑' k, μ (S1 k ∪ S2 k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((((2 : ℝ) ^ d + 101) * Real.exp (-x)) * (1 / 2) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        refine (measure_union_le _ _).trans ((add_le_add (h1 k) (h2 k)).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (as_term d hx0 h2x hdx k)
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

end OMA.P458947

theorem OMA.solution : type_of% @OMA.S_mo_458947.main := by
  intro d hd D hD o ho X _ μ _ B hB T R hT hR
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hneg : -R ^ 2 / (512 * d * T) = -(R ^ 2 / (512 * d * T)) := by ring
  rw [hneg]
  set x : ℝ := R ^ 2 / (512 * d * T) with hx
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have he : (101 : ℝ) ≤ Real.exp 16 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc (101 : ℝ) ≤ 5 ^ 4 := by norm_num
      _ ≤ (Real.exp 4) ^ 4 := by gcongr
      _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  have he2 : (202 : ℝ) ≤ Real.exp 16 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc (202 : ℝ) ≤ 5 ^ 4 := by norm_num
      _ ≤ (Real.exp 4) ^ 4 := by gcongr
      _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  by_cases hdx : (2 : ℝ) ^ d ≤ Real.exp x
  · have h := OMA.P458947.as_main hd hD ho μ hB hT hR hx hdx
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    refine h'.trans ?_
    have := Real.exp_pos (-x)
    nlinarith
  · push Not at hdx
    refine (measureReal_le_one).trans ?_
    have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (-x)
    nlinarith [mul_lt_mul_of_pos_right hdx this]
