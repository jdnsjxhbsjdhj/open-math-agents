import OMAReductions.R_mo_463063_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped ENNReal BigOperators

private def box (r : ℝ) : Fin 2 → ℝ := fun d => if d = 0 then 1 else r

private def hits {m : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) (P : Config m → Prop) :
    Set (Config m × Config m) :=
  {z | ∃ y, Reaches R ε T z.1 z.2 y ∧ P y}

/-- A continuous odd test that agrees with the sign outside a strip of width two times a. -/
private noncomputable def clip (a x : ℝ) : ℝ := max (-1) (min 1 (x / a))

/-- Uniform late-time decay for each fixed continuous odd test of this form. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (a η : ℝ), 0 < a → 0 < η → ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → T₀ ≤ T →
        let μ := initialLaw (n + 2) (box r) ε 1
        ∃ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2),
          Measurable Φ ∧
          (∀ᵐ z ∂μ, ∀ y, Reaches (box r) ε T z.1 z.2 y ↔ y = Φ z) ∧
          |∫ z, clip a (Φ z (0, 0)) ∂μ| ≤ η

/-- A volume comparison for joint strip events. The exponential loss allows for
conditioning the initial positions to lie in the left half. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ,
      ∀ (n : ℕ) (ε T a : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        0 < T → 0 < a → a ≤ 1 →
        ∀ s : Finset (Fin (n + 2)),
          initialLaw (n + 2) (box r) ε 1
            (hits (box r) ε T (fun y => ∀ i ∈ s, |y (i, 0)| ≤ a)) ≤
            ENNReal.ofReal C ^ (n + 2) * ENNReal.ofReal a ^ s.card

/-- Label invariance for a tagged particle in the strip. -/
def H3 : Prop :=
  ∀ (m : ℕ) (R : Fin 2 → ℝ) (ε T a : ℝ) (i j : Fin m),
    initialLaw m R ε 1 (hits R ε T (fun y => |y (i, 0)| ≤ a)) =
      initialLaw m R ε 1 (hits R ε T (fun y => |y (j, 0)| ≤ a))

section MeasureBounds

variable {X : Type*} [MeasurableSpace X]

private lemma normalized_mass (μ : Measure X) : (μ univ)⁻¹ * μ univ ≤ 1 := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ univ) ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

private lemma cap_measure (μ : Measure X) (hm : μ univ ≤ 1) :
    IsFiniteMeasure μ :=
  ⟨hm.trans_lt ENNReal.one_lt_top⟩

private lemma clip_range (a x : ℝ) : |clip a x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clip_left {a x : ℝ} (ha : 0 < a) (hx : x ≤ -a) : clip a x = -1 := by
  apply max_eq_left
  exact (min_le_right ..).trans ((div_le_iff₀ ha).mpr (by linarith))

private lemma clip_right {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) : clip a x = 1 := by
  have h : 1 ≤ x / a := (le_div_iff₀ ha).mpr (by simpa using hx)
  rw [clip, min_eq_left h, max_eq_right (by norm_num)]

private lemma side_bound (μ : Measure X) [IsFiniteMeasure μ] (hm : μ univ ≤ 1)
    {g : X → ℝ} (hg : Measurable g) {a b : ℝ} (ha : 0 < a)
    (hstrip : μ.real {z | |g z| ≤ a} ≤ b)
    (hclip : |∫ z, clip a (g z) ∂μ| ≤ b) :
    μ.real {z | g z ≤ 0} ≤ 1 / 2 + (3 / 2) * b ∧
      μ.real {z | 0 < g z} ≤ 1 / 2 + (3 / 2) * b := by
  let f := fun z => clip a (g z)
  have hf : Measurable f := by
    exact measurable_const.max (measurable_const.min (hg.div_const a))
  have hf1 : ∀ z, |f z| ≤ 1 := fun z => clip_range _ _
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).mono hf.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hf1 z)
  have hμr : μ.real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hmarkL := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun z => 1 - f z)
    (ae_of_all _ fun z => sub_nonneg.mpr (abs_le.mp (hf1 z)).2)
    ((integrable_const _).sub hi) 2
  have hmarkR := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun z => 1 + f z)
    (ae_of_all _ fun z => by change 0 ≤ 1 + f z; linarith [(abs_le.mp (hf1 z)).1])
    ((integrable_const _).add hi) 2
  rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul, mul_one] at hmarkL
  rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one] at hmarkR
  have hL : {z | g z ≤ 0} ⊆ {z | (2 : ℝ) ≤ 1 - f z} ∪ {z | |g z| ≤ a} := by
    intro z hz
    change g z ≤ 0 at hz
    by_cases hs : |g z| ≤ a
    · exact Or.inr hs
    · have hx : g z ≤ -a := by rw [abs_of_nonpos hz] at hs; linarith
      exact Or.inl (show 2 ≤ 1 - f z by dsimp [f]; rw [clip_left ha hx]; norm_num)
  have hR : {z | 0 < g z} ⊆ {z | (2 : ℝ) ≤ 1 + f z} ∪ {z | |g z| ≤ a} := by
    intro z hz
    change 0 < g z at hz
    by_cases hs : |g z| ≤ a
    · exact Or.inr hs
    · have hx : a ≤ g z := by rw [abs_of_pos hz] at hs; linarith
      exact Or.inl (show 2 ≤ 1 + f z by dsimp [f]; rw [clip_right ha hx]; norm_num)
  have hl := (measureReal_mono (μ := μ) hL).trans (measureReal_union_le _ _)
  have hr := (measureReal_mono (μ := μ) hR).trans (measureReal_union_le _ _)
  change |∫ z, f z ∂μ| ≤ b at hclip
  constructor <;> linarith [(abs_le.mp hclip).1, (abs_le.mp hclip).2]

private noncomputable def stripSum {m : ℕ} (g : Fin m → X → ℝ) (a : ℝ) (z : X) : ℝ :=
  ∑ i, {z | |g i z| ≤ a}.indicator (fun _ => (1 : ℝ)) z

omit [MeasurableSpace X] in
private lemma stripSum_card {m : ℕ} {g : Fin m → X → ℝ} {a : ℝ} (z : X) :
    stripSum g a z = ((Finset.univ.filter (fun i => |g i z| ≤ a)).card : ℝ) := by
  classical
  simp only [stripSum, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]

private lemma strip_bound {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ univ ≤ 1)
    (g : Fin m → X → ℝ) (hg : ∀ i, Measurable (g i)) (i₀ : Fin m) (a : ℝ)
    (heq : ∀ i, μ {z | |g i z| ≤ a} = μ {z | |g i₀ z| ≤ a})
    (hlarge : μ.real {z | (m : ℝ) ≤ (M : ℝ) * stripSum g a z} ≤ 1 / M) :
    μ.real {z | |g i₀ z| ≤ a} ≤ 2 / M := by
  classical
  let B : Fin m → Set X := fun i => {z | |g i z| ≤ a}
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_le (hg i).abs measurable_const
  let D : Set X := {z | (m : ℝ) ≤ (M : ℝ) * stripSum g a z}
  have hD : MeasurableSet D := measurableSet_le measurable_const
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (hB i)))
  have hi : ∀ i, Integrable ((B i).indicator (fun _ => (1 : ℝ))) μ := fun i =>
    (integrable_const _).indicator (hB i)
  have hsum : Integrable (stripSum g a) μ := integrable_finsetSum _ fun i _ => hi i
  have hdom : ∀ z, stripSum g a z ≤ (m : ℝ) / M + D.indicator (fun _ => (m : ℝ)) z := by
    intro z
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz, stripSum_card]
      have hc := Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (fun i => |g i z| ≤ a)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hc' : ((Finset.univ.filter (fun i => |g i z| ≤ a)).card : ℝ) ≤ m := by
        exact_mod_cast hc
      linarith [show (0 : ℝ) ≤ (m : ℝ) / M by positivity]
    · rw [Set.indicator_of_notMem hz, add_zero]
      change ¬ (m : ℝ) ≤ (M : ℝ) * stripSum g a z at hz
      apply (le_div_iff₀ (by exact_mod_cast hM)).mpr
      linarith
  have hI := integral_mono hsum ((integrable_const _).add
    ((integrable_const _).indicator hD)) hdom
  have hμr : μ.real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have hsumval : ∫ z, stripSum g a z ∂μ = (m : ℝ) * μ.real (B i₀) := by
    unfold stripSum
    rw [integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ = ∑ i : Fin m, μ.real (B i₀) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_indicator_const (1 : ℝ) (hB i), smul_eq_mul, mul_one]
        exact congrArg ENNReal.toReal (heq i)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  change (∫ z, stripSum g a z ∂μ) ≤
    (∫ z, (m : ℝ) / M + D.indicator (fun _ => (m : ℝ)) z ∂μ) at hI
  rw [hsumval, integral_add (integrable_const _) ((integrable_const _).indicator hD),
    integral_const, integral_indicator_const (m : ℝ) hD, smul_eq_mul, smul_eq_mul] at hI
  have h₁ : μ.real univ * ((m : ℝ) / M) ≤ 1 * ((m : ℝ) / M) :=
    mul_le_mul_of_nonneg_right hμr (by positivity)
  have h₂ : μ.real D * (m : ℝ) ≤ (1 / (M : ℝ)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hlarge (by positivity)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  apply (le_of_mul_le_mul_left _ hmr)
  linarith [show (m : ℝ) * (2 / (M : ℝ)) = (m : ℝ) / M + (1 / (M : ℝ)) * m by ring]

private lemma large_strip_bound {m M : ℕ} (hM0 : 0 < M) (hM : M ≤ m)
    (μ : Measure X) (g : Fin m → X → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hcyl : ∀ s : Finset (Fin m),
      μ {z | ∀ i ∈ s, |g i z| ≤ ((4 * C)⁻¹ : ℝ) ^ M} ≤
        ENNReal.ofReal C ^ m * ENNReal.ofReal (((4 * C)⁻¹ : ℝ) ^ M) ^ s.card) :
    μ.real {z | (m : ℝ) ≤ (M : ℝ) * stripSum g (((4 * C)⁻¹ : ℝ) ^ M) z} ≤ 1 / M := by
  classical
  let b : ℝ := (4 * C)⁻¹
  let a := b ^ M
  have hC0 : 0 < C := by linarith
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [inv_le_one₀ (by positivity)]
    linarith
  let I := Finset.univ.filter (fun s : Finset (Fin m) => m ≤ M * s.card)
  let F := fun s : Finset (Fin m) => {z | ∀ i ∈ s, |g i z| ≤ a}
  have hsub : {z | (m : ℝ) ≤ (M : ℝ) * stripSum g a z} ⊆ ⋃ s ∈ I, F s := by
    intro z hz
    let s := Finset.univ.filter (fun i => |g i z| ≤ a)
    change (m : ℝ) ≤ (M : ℝ) * stripSum g a z at hz
    rw [stripSum_card] at hz
    have hsz : m ≤ M * s.card := by exact_mod_cast hz
    exact mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz⟩,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hterm (s) (hs : s ∈ I) : μ (F s) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
    have hsz := (Finset.mem_filter.mp hs).2
    refine (hcyl s).trans ?_
    change ENNReal.ofReal C ^ m * ENNReal.ofReal a ^ s.card ≤ _
    rw [← ENNReal.ofReal_pow hC0.le, ← ENNReal.ofReal_pow (pow_nonneg hb0.le _),
      ← ENNReal.ofReal_mul (pow_nonneg hC0.le _)]
    apply ENNReal.ofReal_le_ofReal
    change C ^ m * (b ^ M) ^ s.card ≤ _
    rw [← pow_mul]
    calc
      C ^ m * b ^ (M * s.card) ≤ C ^ m * b ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb0.le hb1 hsz) (by positivity)
      _ = (1 / 4 : ℝ) ^ m := by
        rw [← mul_pow]
        congr 1
        dsimp [b]
        field_simp
  have hcard : I.card ≤ 2 ^ m := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Finset (Fin m))))
      (fun s => m ≤ M * s.card)
    simpa [Fintype.card_finset] using h
  have hmass : μ {z | (m : ℝ) ≤ (M : ℝ) * stripSum g a z} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    calc
      _ ≤ μ (⋃ s ∈ I, F s) := measure_mono hsub
      _ ≤ ∑ s ∈ I, μ (F s) := measure_biUnion_finset_le I F
      _ ≤ ∑ _s ∈ I, ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := Finset.sum_le_sum hterm
      _ ≤ (2 : ℝ≥0∞) ^ m * ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hcard
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        rw [← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        norm_num
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  apply hr.trans
  have hpow : (M : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hM.trans (Nat.lt_two_pow_self (n := m)).le
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by exact_mod_cast hM0) hpow

end MeasureBounds

private lemma initial_mass_le_one (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    initialLaw m R ε 1 univ ≤ 1 := by
  unfold initialLaw
  rw [← Set.univ_prod_univ]
  refine (Measure.prod_prod_le _ _).trans ?_
  exact (mul_le_mul' (normalized_mass _) (normalized_mass _)).trans_eq (one_mul _)

private lemma hits_eq {m : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ}
    {μ : Measure (Config m × Config m)} {Φ : Config m × Config m → Config m}
    (hΦ : ∀ᵐ z ∂μ, ∀ y, Reaches R ε T z.1 z.2 y ↔ y = Φ z) (P : Config m → Prop) :
    μ {z | P (Φ z)} = μ (hits R ε T P) := by
  apply measure_congr
  filter_upwards [hΦ] with z hz
  apply propext
  change P (Φ z) ↔ ∃ y, Reaches R ε T z.1 z.2 y ∧ P y
  constructor
  · intro h
    exact ⟨Φ z, (hz _).mpr rfl, h⟩
  · rintro ⟨y, hy, hP⟩
    rwa [← (hz _).mp hy]

theorem main : H1 → H2 → H3 → OMA.R_mo_463063_R1_H3_R1.H1 := by
  intro h1 h2 h3 r cMin cMax hr hc hcc δ hδ
  obtain ⟨C, hC, N₂, h₂⟩ := h2 r cMin cMax hr hc hcc
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / δ)
  have hM0 : 0 < M := by
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 3 / δ) hM)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hsmall : 3 / (M : ℝ) ≤ δ := by
    apply (div_le_iff₀ hMr).mpr
    have h := (div_lt_iff₀ hδ).mp hM
    linarith
  let a : ℝ := ((4 * C)⁻¹ : ℝ) ^ M
  have hC0 : 0 < C := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply pow_le_one₀ (by positivity)
    rw [inv_le_one₀ (by positivity)]
    linarith
  obtain ⟨N₁, T₀, hT₀, h₁⟩ := h1 r cMin cMax hr hc hcc a (2 / M) ha (by positivity)
  refine ⟨max (max N₁ N₂) M, T₀, hT₀, ?_⟩
  intro n ε T hn hmin hmax ht
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans (le_of_max_le_left hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans (le_of_max_le_left hn)
  obtain ⟨Φ, hΦ, hreach, hmoment⟩ := h₁ n ε T hn₁ hmin hmax ht
  let R := box r
  let μ := initialLaw (n + 2) R ε 1
  let g := fun (i : Fin (n + 2)) (z : Config (n + 2) × Config (n + 2)) => Φ z (i, 0)
  have hμ : μ univ ≤ 1 := initial_mass_le_one _ _ _
  let _ : IsFiniteMeasure μ := cap_measure μ hμ
  have hg (i : Fin (n + 2)) : Measurable (g i) :=
    (EuclideanSpace.proj (i, 0)).continuous.measurable.comp hΦ
  have heq (i : Fin (n + 2)) : μ {z | |g i z| ≤ a} = μ {z | |g 0 z| ≤ a} :=
    (hits_eq hreach _).trans ((h3 (n + 2) R ε T a i 0).trans (hits_eq hreach _).symm)
  have hcyl (s : Finset (Fin (n + 2))) :
      μ {z | ∀ i ∈ s, |g i z| ≤ a} ≤ ENNReal.ofReal C ^ (n + 2) * ENNReal.ofReal a ^ s.card :=
    (hits_eq hreach _).trans_le (h₂ n ε T a hn₂ hmin hmax (hT₀.trans_le ht) ha ha1 s)
  have hlarge := large_strip_bound hM0 ((le_of_max_le_right hn).trans (Nat.le_add_right n 2))
    μ g hC hcyl
  have hstrip := strip_bound (by omega : 0 < n + 2) hM0 μ hμ g hg 0 a heq hlarge
  obtain ⟨hl, hr'⟩ := side_bound μ hμ (hg 0) ha hstrip hmoment
  have bound (s : Set (Config (n + 2) × Config (n + 2)))
      (hs : μ.real s ≤ 1 / 2 + (3 / 2) * (2 / (M : ℝ))) :
      μ s ≤ ENNReal.ofReal (1 / 2 + δ) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ s) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    change μ.real s ≤ 1 / 2 + δ
    linarith only [hs, hsmall,
      show (3 : ℝ) / M = (3 / 2) * (2 / (M : ℝ)) by ring]
  change μ (hits R ε T (fun y => y (0, 0) ≤ 0)) ≤ _ ∧
    μ (hits R ε T (fun y => 0 < y (0, 0))) ≤ _
  rw [← hits_eq hreach (fun y => y (0, 0) ≤ 0), ← hits_eq hreach (fun y => 0 < y (0, 0))]
  exact ⟨bound _ hl, bound _ hr'⟩

end OMA.R_mo_463063_R1_H3_R1_H1_R1
