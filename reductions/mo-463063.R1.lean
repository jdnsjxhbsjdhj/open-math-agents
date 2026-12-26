import OMAStatements.S_mo_463063
import Mathlib

/-!
# Dimensionless rescaling and two-particle second-moment reduction for mo-463063

Credit: @bigdegenenergy

We reduce `OMA.S_mo_463063.main` to three independent hypotheses on the
dimensionless box `[-1, 1] x [-r, r]` with `K = 1`:
- `H1`: normalization of `initialLaw` (probability measure for large `n`).
- `H2`: Alexander-type a.e. global existence of a measurable billiard flow.
- `H3`: two-particle left-right decorrelation (`P(SameSide) <= 1/2 + delta`).

The reduction proves:
1. Exact invariance of `Reaches`, `imbalance`, and `initialLaw` under spatial
   and velocity rescaling (`R 0 = 1`, `K = 1`).
2. Uniqueness of nonsingular billiard trajectories (`reaches_unique`).
3. Particle-permutation symmetry (`S_n`-invariance of `initialLaw` and `Reaches`)
   combined with the exact identity
   `E[(imbalance y)^2] = 1 / n + ((n - 1) / n) * (2 * P(SameSide) - 1)`
   and Markov's inequality.
-/

namespace OMA.R_mo_463063_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- Normalization of the dimensionless initial law for large particle counts. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → 0 < n →
      cMin ≤ (n : ℝ) * ε → (n : ℝ) * ε ≤ cMax →
      initialLaw n (fun d : Fin 2 => if d = 0 then 1 else r) ε 1 Set.univ = 1

/-- Global a.e. existence of a measurable nonsingular billiard flow up to time `T`. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n → 0 < n →
      cMin ≤ (n : ℝ) * ε → (n : ℝ) * ε ≤ cMax → 0 < T →
      ∃ Φ : Config n × Config n → Config n,
        Measurable Φ ∧
        ∀ᵐ z ∂(initialLaw n (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
          Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 (Φ z)

/-- Two-particle left-right decorrelation on the dimensionless box. -/
def H3 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → T₀ ≤ T →
        initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1
          {z | ∃ y : Config (n + 2),
            Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 y ∧
            (y (0, 0) ≤ 0 ↔ y (1, 0) ≤ 0)} ≤
          ENNReal.ofReal (1 / 2 + δ)

section Helpers

private lemma normalize_isFiniteMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteMeasure (normalize μ) := by
  refine ⟨?_⟩
  change (μ Set.univ)⁻¹ * μ Set.univ < ⊤
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [h0]
  · rcases eq_or_ne (μ Set.univ) ⊤ with htop | htop
    · simp [htop]
    · rw [ENNReal.inv_mul_cancel h0 htop]
      exact ENNReal.one_lt_top

private lemma scale_smul_cancel {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hba : b ≤ a) :
    (c * a)⁻¹ * (c * b) = a⁻¹ * b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb0 : b = 0 := nonpos_iff_eq_zero.mp hba
    simp [hb0]
  · rcases eq_or_ne a ⊤ with rfl | hatop
    · rw [ENNReal.mul_top hc0]; simp
    · rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
      calc
        c⁻¹ * a⁻¹ * (c * b) = (c⁻¹ * c) * (a⁻¹ * b) := mul_mul_mul_comm c⁻¹ a⁻¹ c b
        _ = 1 * (a⁻¹ * b) := by rw [ENNReal.inv_mul_cancel hc0 hctop]
        _ = a⁻¹ * b := one_mul _

private noncomputable def scaleEquiv {n : ℕ} (c : ℝ) (hc : 0 < c) : Config n ≃ᵐ Config n :=
  (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv

private lemma scaleEquiv_apply {n : ℕ} (c : ℝ) (hc : 0 < c) (x : Config n) :
    scaleEquiv c hc x = c • x := rfl

private lemma scaleEquiv_symm_apply {n : ℕ} (c : ℝ) (hc : 0 < c) (x : Config n) :
    (scaleEquiv c hc).symm x = c⁻¹ • x := rfl

private lemma separationSq_smul {n : ℕ} (c : ℝ) (x : Config n) (i j : Fin n) :
    separationSq (c • x) i j = c ^ 2 * separationSq x i j := by
  simp only [separationSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (c * x (i, d) - c * x (j, d)) ^ 2 = c ^ 2 * (x (i, d) - x (j, d)) ^ 2
  ring

private lemma admissible_smul_iff {n : ℕ} {R : Fin 2 → ℝ} {ε c : ℝ} (hc : 0 < c) (x : Config n) :
    Admissible (fun d => c * R d) (c * ε) (c • x) ↔ Admissible R ε x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i d => ?_, fun i j hij => ?_⟩
    · have h := h1 i d
      change |c * x (i, d)| ≤ c * R d - c * ε at h
      rw [abs_mul, abs_of_pos hc, ← mul_sub] at h
      exact le_of_mul_le_mul_left h hc
    · have h := h2 i j hij
      rw [separationSq_smul, mul_pow] at h
      exact le_of_mul_le_mul_left h (sq_pos_of_pos hc)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i d => ?_, fun i j hij => ?_⟩
    · change |c * x (i, d)| ≤ c * R d - c * ε
      rw [abs_mul, abs_of_pos hc, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (h1 i d) hc.le
    · rw [separationSq_smul, mul_pow]
      exact mul_le_mul_of_nonneg_left (h2 i j hij) (sq_nonneg c)

private lemma isContactNormal_smul {n : ℕ} {R : Fin 2 → ℝ} {ε c : ℝ} (hc : 0 < c)
    {x u : Config n} (h : IsContactNormal R ε x u) :
    ∃ a : ℝ, a ≠ 0 ∧ IsContactNormal (fun d => c * R d) (c * ε) (c • x) (a • u) := by
  rcases h with ⟨i, d, hwall, hu⟩ | ⟨i, j, hij, hsep, hu⟩
  · refine ⟨1, one_ne_zero, Or.inl ⟨i, d, ?_, ?_⟩⟩
    · change |c * x (i, d)| = c * R d - c * ε
      rw [abs_mul, abs_of_pos hc, hwall]; ring
    · intro p; rw [one_smul]; exact hu p
  · refine ⟨c, hc.ne', Or.inr ⟨i, j, hij, ?_, ?_⟩⟩
    · rw [separationSq_smul, hsep]; ring
    · intro p
      change c * u p = _
      rw [hu p]
      by_cases h1 : p.1 = i
      · simp only [h1, ↓reduceIte]
        change c * (x (i, p.2) - x (j, p.2)) = c * x (i, p.2) - c * x (j, p.2)
        ring
      · by_cases h2 : p.1 = j
        · simp only [h2, hij.symm, ↓reduceIte]
          change c * (x (j, p.2) - x (i, p.2)) = c * x (j, p.2) - c * x (i, p.2)
          ring
        · simp [h1, h2]

private lemma isContactNormal_smul_rev {n : ℕ} {R : Fin 2 → ℝ} {ε c : ℝ} (hc : 0 < c)
    {x u' : Config n} (h : IsContactNormal (fun d => c * R d) (c * ε) (c • x) u') :
    ∃ a : ℝ, a ≠ 0 ∧ IsContactNormal R ε x (a • u') := by
  have h1 := isContactNormal_smul (inv_pos.mpr hc) h
  rcases h1 with ⟨a, ha, hnorm⟩
  refine ⟨a, ha, ?_⟩
  have hR : (fun d => c⁻¹ * (c * R d)) = R := by
    ext d; rw [inv_mul_cancel_left₀ hc.ne']
  have hε : c⁻¹ * (c * ε) = ε := inv_mul_cancel_left₀ hc.ne' ε
  have hx : c⁻¹ • (c • x) = x := inv_smul_smul₀ hc.ne' x
  rwa [hR, hε, hx] at hnorm

private lemma reflect_smul_normal {n : ℕ} (w u : Config n) {a : ℝ} (ha : a ≠ 0) :
    w - (2 * ⟪w, a • u⟫_ℝ / ‖a • u‖ ^ 2) • (a • u) =
      w - (2 * ⟪w, u⟫_ℝ / ‖u‖ ^ 2) • u := by
  congr 1
  rw [smul_smul, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp [ha]

private lemma reaches_scale {n : ℕ} {R : Fin 2 → ℝ} {ε T lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {x v y : Config n}
    (h : Reaches R ε T x v y) :
    Reaches (fun d => lam * R d) (lam * ε) ((lam / mu) * T) (lam • x) (mu • v) (lam • y) := by
  rcases h with ⟨m, t, q, w, hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩
  refine ⟨m, fun k => (lam / mu) * t k, fun k => lam • q k, fun k => mu • w k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact mul_lt_mul_of_pos_left (hmono hab) (div_pos hlam hmu)
  · simp [ht0]
  · simp [htT]
  · simp [hq0]
  · simp [hqy]
  · simp [hw0]
  · intro k
    obtain ⟨hstep, hadm⟩ := hseg k
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hstep, smul_add, smul_smul, smul_smul]
      congr 1
      congr 1
      field_simp [hmu.ne']
    · intro s hs
      dsimp only
      set s0 : ℝ := (mu / lam) * s
      have hs0 : s0 ∈ Icc (t k.castSucc) (t k.succ) := by
        rcases hs with ⟨hs1, hs2⟩
        constructor
        · have := mul_le_mul_of_nonneg_left hs1 (div_pos hmu hlam).le
          calc t k.castSucc = (mu / lam) * ((lam / mu) * t k.castSucc) := by
                field_simp [hlam.ne', hmu.ne']
            _ ≤ s0 := this
        · have := mul_le_mul_of_nonneg_left hs2 (div_pos hmu hlam).le
          calc s0 ≤ (mu / lam) * ((lam / mu) * t k.succ) := this
            _ = t k.succ := by field_simp [hlam.ne', hmu.ne']
      have heq : lam • q k.castSucc + (s - (lam / mu) * t k.castSucc) • (mu • w k) =
          lam • (q k.castSucc + (s0 - t k.castSucc) • w k) := by
        rw [smul_add, smul_smul, smul_smul]
        congr 1
        congr 1
        dsimp only [s0]
        field_simp [hlam.ne', hmu.ne']
      rw [heq]
      exact (admissible_smul_iff hlam _).mpr (hadm s0 hs0)
  · intro k
    obtain ⟨u, hu, hne, huniq, hrefl⟩ := hcol k
    obtain ⟨a, ha, hu'⟩ := isContactNormal_smul hlam hu
    refine ⟨a • u, hu', ?_, ?_, ?_⟩
    · dsimp only
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      exact mul_ne_zero hmu.ne' (mul_ne_zero ha hne)
    · intro u' hu''
      dsimp only at hu''
      obtain ⟨b, hb, hu''_orig⟩ := isContactNormal_smul_rev hlam hu''
      obtain ⟨c, hc⟩ := huniq _ hu''_orig
      refine ⟨c / (b * a), ?_⟩
      have h1 : b • u' = c • u := hc
      have h2 : u' = (c / b) • u := by
        rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hb]
      rw [h2, smul_smul]
      congr 1
      field_simp [ha, hb]
    · dsimp only
      rw [reflect_smul_normal _ _ ha, hrefl, smul_sub, inner_smul_left]
      simp only [conj_trivial]
      congr 1
      rw [smul_smul]
      congr 1
      ring

private lemma reaches_scale_iff {n : ℕ} {R : Fin 2 → ℝ} {ε T lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {x v y : Config n} :
    Reaches (fun d => lam * R d) (lam * ε) ((lam / mu) * T) (lam • x) (mu • v) (lam • y) ↔
      Reaches R ε T x v y := by
  constructor
  · intro h
    have h' := reaches_scale (inv_pos.mpr hlam) (inv_pos.mpr hmu) h
    have hR : (fun d => lam⁻¹ * (lam * R d)) = R := by
      ext d; exact inv_mul_cancel_left₀ hlam.ne' (R d)
    have hε : lam⁻¹ * (lam * ε) = ε := inv_mul_cancel_left₀ hlam.ne' ε
    have hT : (lam⁻¹ / mu⁻¹) * ((lam / mu) * T) = T := by
      field_simp [hlam.ne', hmu.ne']
    have hx : lam⁻¹ • (lam • x) = x := inv_smul_smul₀ hlam.ne' x
    have hv : mu⁻¹ • (mu • v) = v := inv_smul_smul₀ hmu.ne' v
    have hy : lam⁻¹ • (lam • y) = y := inv_smul_smul₀ hlam.ne' y
    rwa [hR, hε, hT, hx, hv, hy] at h'
  · exact reaches_scale hlam hmu

private lemma imbalance_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (y : Config n) :
    imbalance (c • y) = imbalance y := by
  classical
  simp only [imbalance]
  have hfilt : Finset.univ.filter (fun i : Fin n => (c • y) (i, 0) ≤ 0) =
      Finset.univ.filter (fun i : Fin n => y (i, 0) ≤ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change c * y (i, 0) ≤ 0 ↔ y (i, 0) ≤ 0
    exact mul_nonpos_iff.trans (by
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · linarith
      · intro h; exact Or.inl ⟨hc.le, h⟩)
  rw [hfilt]

private lemma map_normalize_volume_scale {n : ℕ} (lam : ℝ) (hlam : 0 < lam) (A : Set (Config n)) :
    (normalize (volume.restrict A)).map (scaleEquiv lam hlam) =
      normalize (volume.restrict ((lam • ·) '' A)) := by
  ext s hs
  rw [MeasurableEquiv.map_apply]
  simp only [OMA.S_mo_463063.normalize, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply (hs.preimage (scaleEquiv lam hlam).measurable),
    Measure.restrict_apply hs]
  have hvol_smul : ∀ t : Set (Config n),
      volume ((lam • ·) '' t) =
        ENNReal.ofReal (lam ^ Module.finrank ℝ (Config n)) * volume t := by
    intro t
    simpa [Set.image_smul] using Measure.addHaar_smul_of_nonneg volume hlam.le t
  have hc0 : ENNReal.ofReal (lam ^ Module.finrank ℝ (Config n)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hlam _
  have hctop : ENNReal.ofReal (lam ^ Module.finrank ℝ (Config n)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have himg : s ∩ (lam • ·) '' A = (lam • ·) '' (scaleEquiv lam hlam ⁻¹' s ∩ A) := by
    ext x
    constructor
    · rintro ⟨hxs, a, ha, rfl⟩
      exact ⟨a, ⟨hxs, ha⟩, rfl⟩
    · rintro ⟨a, ⟨has, ha⟩, rfl⟩
      exact ⟨has, a, ha, rfl⟩
  rw [himg, hvol_smul, hvol_smul]
  exact (scale_smul_cancel hc0 hctop (measure_mono Set.inter_subset_right)).symm

private lemma map_normalize_hausdorff_scale {n : ℕ} (hn : 0 < n) (mu : ℝ) (hmu : 0 < mu)
    (B : Set (Config n)) :
    (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict B)).map
        (scaleEquiv mu hmu) =
      normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict ((mu • ·) '' B)) := by
  ext s hs
  rw [MeasurableEquiv.map_apply]
  simp only [OMA.S_mo_463063.normalize, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply (hs.preimage (scaleEquiv mu hmu).measurable),
    Measure.restrict_apply hs]
  set d : ℝ := 2 * (n : ℝ) - 1
  have hd : 0 ≤ d := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [d]; linarith
  have hH_smul : ∀ t : Set (Config n),
      Measure.hausdorffMeasure d ((mu • ·) '' t) =
        ((‖mu‖₊ ^ d : NNReal) : ℝ≥0∞) * Measure.hausdorffMeasure d t := by
    intro t
    have hhom : ⇑(AffineMap.homothety (0 : Config n) mu) = fun x => mu • x := by
      ext x; simp [AffineMap.homothety_apply]
    have h := MeasureTheory.hausdorffMeasure_homothety_image (P := Config n) hd 0 hmu.ne' t
    rw [hhom] at h
    simpa [ENNReal.smul_def, smul_eq_mul] using h
  have hc0 : ((‖mu‖₊ ^ d : NNReal) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos (nnnorm_pos.mpr hmu.ne')).ne'
  have hctop : ((‖mu‖₊ ^ d : NNReal) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.coe_ne_top
  have himg : s ∩ (mu • ·) '' B = (mu • ·) '' (scaleEquiv mu hmu ⁻¹' s ∩ B) := by
    ext x
    constructor
    · rintro ⟨hxs, b, hb, rfl⟩
      exact ⟨b, ⟨hxs, hb⟩, rfl⟩
    · rintro ⟨b, ⟨hbs, hb⟩, rfl⟩
      exact ⟨hbs, b, hb, rfl⟩
  rw [himg, hH_smul, hH_smul]
  exact (scale_smul_cancel hc0 hctop (measure_mono Set.inter_subset_right)).symm

private lemma map_initialLaw_scale {n : ℕ} (hn : 0 < n) {R : Fin 2 → ℝ} {ε K lam mu : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) (hmu : 0 < mu) :
    (initialLaw n R ε K).map
        ((scaleEquiv lam hlam).prodCongr (scaleEquiv mu hmu)) =
      initialLaw n (fun d => lam * R d) (lam * ε) (mu ^ 2 * K) := by
  haveI : IsFiniteMeasure (normalize (volume.restrict
      {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε})) :=
    normalize_isFiniteMeasure _
  haveI : IsFiniteMeasure (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict
      (Metric.sphere (0 : Config n) (Real.sqrt (2 * K * n))))) :=
    normalize_isFiniteMeasure _
  have hpos_img : (lam • ·) '' {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε} =
      {x : Config n | Admissible (fun d => lam * R d) (lam * ε) x ∧
        ∀ i, x (i, 0) ≤ -(lam * ε)} := by
    ext x
    constructor
    · rintro ⟨a, ⟨hadm, hleft⟩, rfl⟩
      refine ⟨(admissible_smul_iff hlam a).mpr hadm, fun i => ?_⟩
      change lam * a (i, 0) ≤ -(lam * ε)
      have := mul_le_mul_of_nonneg_left (hleft i) hlam.le
      linarith
    · rintro ⟨hadm, hleft⟩
      refine ⟨lam⁻¹ • x, ⟨?_, fun i => ?_⟩, smul_inv_smul₀ hlam.ne' x⟩
      · have h := (admissible_smul_iff (R := R) (ε := ε) hlam (lam⁻¹ • x)).mp
        rw [smul_inv_smul₀ hlam.ne'] at h
        exact h hadm
      · change lam⁻¹ * x (i, 0) ≤ -ε
        have := mul_le_mul_of_nonneg_left (hleft i) (inv_pos.mpr hlam).le
        have h1 : lam⁻¹ * -(lam * ε) = -ε := by field_simp [hlam.ne']
        linarith
  have hvel_img : (mu • ·) '' Metric.sphere (0 : Config n) (Real.sqrt (2 * K * n)) =
      Metric.sphere (0 : Config n) (Real.sqrt (2 * (mu ^ 2 * K) * n)) := by
    have hrad : mu * Real.sqrt (2 * K * n) = Real.sqrt (2 * (mu ^ 2 * K) * n) := by
      have h1 : 2 * (mu ^ 2 * K) * (n : ℝ) = mu ^ 2 * (2 * K * (n : ℝ)) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg mu), Real.sqrt_sq hmu.le]
    ext v
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmu, hw, hrad]
    · intro hv
      refine ⟨mu⁻¹ • v, ?_, smul_inv_smul₀ hmu.ne' v⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmu), hv, ← hrad,
        inv_mul_cancel_left₀ hmu.ne']
  unfold initialLaw
  dsimp only
  rw [← hpos_img, ← hvel_img, ← map_normalize_volume_scale lam hlam,
    ← map_normalize_hausdorff_scale hn mu hmu]
  have hcoe : ⇑((scaleEquiv (n := n) lam hlam).prodCongr (scaleEquiv (n := n) mu hmu)) =
      Prod.map ⇑(scaleEquiv (n := n) lam hlam) ⇑(scaleEquiv (n := n) mu hmu) := rfl
  rw [hcoe]
  exact (Measure.map_prod_map _ _ (scaleEquiv (n := n) lam hlam).measurable
    (scaleEquiv (n := n) mu hmu).measurable).symm

private lemma no_interior_contact {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x w u : Config n} {δ : ℝ} (hδ : 0 < δ)
    (hu : IsContactNormal R ε x u) (hne : ⟪w, u⟫_ℝ ≠ 0)
    (hadm : ∀ h ∈ Icc (-δ) δ, Admissible R ε (x + h • w)) : False := by
  rcases hu with ⟨i, d, hwall, hu_eq⟩ | ⟨i, j, hij, hsep, hu_eq⟩
  · have hinner : ⟪w, u⟫_ℝ = w (i, d) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, hu_eq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpos := (hadm δ ⟨by linarith, le_rfl⟩).1 i d
    have hneg := (hadm (-δ) ⟨le_rfl, by linarith⟩).1 i d
    change |x (i, d) + δ * w (i, d)| ≤ R d - ε at hpos
    change |x (i, d) + -δ * w (i, d)| ≤ R d - ε at hneg
    rw [abs_le] at hpos hneg
    rcases abs_eq (by linarith [abs_nonneg (x (i, d))] : 0 ≤ R d - ε) |>.mp hwall with h1 | h1
    · have : w (i, d) = 0 := by nlinarith
      exact hne (hinner.trans this)
    · have : w (i, d) = 0 := by nlinarith
      exact hne (hinner.trans this)
  · have hinner : ⟪w, u⟫_ℝ =
        ∑ d : Fin 2, (w (i, d) - w (j, d)) * (x (i, d) - x (j, d)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ k : Fin n,
          ∑ d : Fin 2, u (k, d) * w (k, d) =
            if k = i then ∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)
            else if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d)
            else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hu_eq]
        · by_cases hkj : k = j
          · subst hkj; simp [hu_eq, Ne.symm hij]
          · simp [hu_eq, hki, hkj]
      simp_rw [hterm]
      have h1 : (∑ k : Fin n, if k = i then ∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)
          else if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) else 0) =
          (∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)) +
          (∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
        congr 1
        calc ∑ k ∈ Finset.univ.erase i,
              (if k = i then ∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)
               else if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) else 0)
            = ∑ k ∈ Finset.univ.erase i,
                (if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) else 0) :=
              Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
          _ = ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) := by
              rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    set b : ℝ := ⟪w, u⟫_ℝ
    set a : ℝ := separationSq w i j
    have ha : 0 ≤ a := Finset.sum_nonneg fun d _ => sq_nonneg _
    have hquad : ∀ h : ℝ, separationSq (x + h • w) i j = ε ^ 2 + h * (2 * b + h * a) := by
      intro h
      rw [← hsep]
      simp only [separationSq, a, b, hinner, Fin.sum_univ_two]
      change ((x (i, 0) + h * w (i, 0)) - (x (j, 0) + h * w (j, 0))) ^ 2 +
          ((x (i, 1) + h * w (i, 1)) - (x (j, 1) + h * w (j, 1))) ^ 2 = _
      ring
    set r : ℝ := min δ (|b| / (a + 1))
    have hr_pos : 0 < r := lt_min hδ (div_pos (abs_pos.mpr hne) (by linarith))
    have hr_le : r ≤ δ := min_le_left _ _
    have hra : r * a < |b| := by
      have h1 : r ≤ |b| / (a + 1) := min_le_right _ _
      have h2 : r * (a + 1) ≤ |b| := (le_div_iff₀ (by linarith)).mp h1
      linarith
    set h : ℝ := if 0 < b then -r else r
    have hh_mem : h ∈ Icc (-δ) δ := by
      dsimp only [h]
      split_ifs <;> constructor <;> linarith
    have hbad : h * (2 * b + h * a) < 0 := by
      dsimp only [h]
      split_ifs with hb
      · rw [abs_of_pos hb] at hra
        nlinarith
      · have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hne
        rw [abs_of_neg hb'] at hra
        nlinarith
    have hadm_h := (hadm h hh_mem).2 i j hij
    rw [hquad h] at hadm_h
    linarith

private lemma reaches_unique {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y₁ y₂ : Config n}
    (h₁ : Reaches R ε T x v y₁) (h₂ : Reaches R ε T x v y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨m₁, t₁, q₁, w₁, hmono₁, ht0₁, htT₁, hq0₁, hqy₁, hw0₁, hseg₁, hcol₁⟩
  rcases h₂ with ⟨m₂, t₂, q₂, w₂, hmono₂, ht0₂, htT₂, hq0₂, hqy₂, hw0₂, hseg₂, hcol₂⟩
  have hstep : ∀ k : ℕ, ∀ (hk₁ : k ≤ m₁ + 1) (hk₂ : k ≤ m₂ + 1),
      t₁ ⟨k, by omega⟩ = t₂ ⟨k, by omega⟩ ∧
      q₁ ⟨k, by omega⟩ = q₂ ⟨k, by omega⟩ ∧
      (∀ (hw₁ : k ≤ m₁) (hw₂ : k ≤ m₂), w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨ht0₁.trans ht0₂.symm, hq0₁.trans hq0₂.symm, fun _ _ => hw0₁.trans hw0₂.symm⟩
    | succ k ih =>
      intro hk₁ hk₂
      obtain ⟨htk, hqk, hwk_all⟩ := ih (by omega) (by omega)
      have hwk : w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩ := hwk_all (by omega) (by omega)
      have ht_eq : t₁ ⟨k + 1, by omega⟩ = t₂ ⟨k + 1, by omega⟩ := by
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · have hkm₁ : k < m₁ := by
            by_contra hge
            have heq_last : (⟨k + 1, by omega⟩ : Fin (m₁ + 2)) = Fin.last (m₁ + 1) := by
              ext; simp; omega
            have hT_le : t₂ ⟨k + 1, by omega⟩ ≤ T := by
              rw [← htT₂]
              exact hmono₂.monotone (Fin.le_last _)
            rw [heq_last, htT₁] at hlt
            linarith
          obtain ⟨u, hu, hne_u, _, _⟩ := hcol₁ ⟨k, hkm₁⟩
          have htk_lt : t₁ ⟨k, by omega⟩ < t₁ ⟨k + 1, by omega⟩ :=
            hmono₁ (show (⟨k, by omega⟩ : Fin (m₁ + 2)) < ⟨k + 1, by omega⟩ by simp)
          set δ : ℝ := min (t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩)
            (t₂ ⟨k + 1, by omega⟩ - t₁ ⟨k + 1, by omega⟩)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hq1_eq : q₁ ⟨k + 1, by omega⟩ =
              q₁ ⟨k, by omega⟩ + (t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩) • w₁ ⟨k, by omega⟩ :=
            (hseg₁ ⟨k, by omega⟩).1
          have hadm : ∀ h ∈ Icc (-δ) δ,
              Admissible R ε (q₁ ⟨k + 1, by omega⟩ + h • w₁ ⟨k, by omega⟩) := by
            intro h hh
            have hs_mem : t₁ ⟨k + 1, by omega⟩ + h ∈
                Icc (t₂ ⟨k, by omega⟩) (t₂ ⟨k + 1, by omega⟩) := by
              have hδ1 : δ ≤ t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩ := min_le_left _ _
              have hδ2 : δ ≤ t₂ ⟨k + 1, by omega⟩ - t₁ ⟨k + 1, by omega⟩ := min_le_right _ _
              constructor <;> linarith [hh.1, hh.2]
            have hseg2_adm := (hseg₂ ⟨k, by omega⟩).2 (t₁ ⟨k + 1, by omega⟩ + h) hs_mem
            simp only [Fin.castSucc_mk] at hseg2_adm
            have hpt : q₂ ⟨k, by omega⟩ +
                (t₁ ⟨k + 1, by omega⟩ + h - t₂ ⟨k, by omega⟩) • w₂ ⟨k, by omega⟩ =
                q₁ ⟨k + 1, by omega⟩ + h • w₁ ⟨k, by omega⟩ := by
              rw [hq1_eq, ← hqk, ← htk, ← hwk, add_assoc, ← add_smul]
              congr 2; ring
            rwa [hpt] at hseg2_adm
          exact no_interior_contact hδ hu hne_u hadm
        · have hkm₂ : k < m₂ := by
            by_contra hge
            have heq_last : (⟨k + 1, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := by
              ext; simp; omega
            have hT_le : t₁ ⟨k + 1, by omega⟩ ≤ T := by
              rw [← htT₁]
              exact hmono₁.monotone (Fin.le_last _)
            rw [heq_last, htT₂] at hgt
            linarith
          obtain ⟨u, hu, hne_u, _, _⟩ := hcol₂ ⟨k, hkm₂⟩
          have htk_lt : t₂ ⟨k, by omega⟩ < t₂ ⟨k + 1, by omega⟩ :=
            hmono₂ (show (⟨k, by omega⟩ : Fin (m₂ + 2)) < ⟨k + 1, by omega⟩ by simp)
          set δ : ℝ := min (t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩)
            (t₁ ⟨k + 1, by omega⟩ - t₂ ⟨k + 1, by omega⟩)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hq2_eq : q₂ ⟨k + 1, by omega⟩ =
              q₂ ⟨k, by omega⟩ + (t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩) • w₂ ⟨k, by omega⟩ :=
            (hseg₂ ⟨k, by omega⟩).1
          have hadm : ∀ h ∈ Icc (-δ) δ,
              Admissible R ε (q₂ ⟨k + 1, by omega⟩ + h • w₂ ⟨k, by omega⟩) := by
            intro h hh
            have hs_mem : t₂ ⟨k + 1, by omega⟩ + h ∈
                Icc (t₁ ⟨k, by omega⟩) (t₁ ⟨k + 1, by omega⟩) := by
              have hδ1 : δ ≤ t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩ := min_le_left _ _
              have hδ2 : δ ≤ t₁ ⟨k + 1, by omega⟩ - t₂ ⟨k + 1, by omega⟩ := min_le_right _ _
              constructor <;> linarith [hh.1, hh.2]
            have hseg1_adm := (hseg₁ ⟨k, by omega⟩).2 (t₂ ⟨k + 1, by omega⟩ + h) hs_mem
            simp only [Fin.castSucc_mk] at hseg1_adm
            have hpt : q₁ ⟨k, by omega⟩ +
                (t₂ ⟨k + 1, by omega⟩ + h - t₁ ⟨k, by omega⟩) • w₁ ⟨k, by omega⟩ =
                q₂ ⟨k + 1, by omega⟩ + h • w₂ ⟨k, by omega⟩ := by
              rw [hq2_eq, hqk, htk, hwk, add_assoc, ← add_smul]
              congr 2; ring
            rwa [hpt] at hseg1_adm
          exact no_interior_contact hδ hu hne_u hadm
      have hq_eq : q₁ ⟨k + 1, by omega⟩ = q₂ ⟨k + 1, by omega⟩ := by
        have h1 := (hseg₁ ⟨k, by omega⟩).1
        have h2 := (hseg₂ ⟨k, by omega⟩).1
        simp only [Fin.castSucc_mk, Fin.succ_mk] at h1 h2
        rw [h1, h2, hqk, ht_eq, htk, hwk]
      refine ⟨ht_eq, hq_eq, fun hw₁ hw₂ => ?_⟩
      obtain ⟨u₁, hu₁, hne₁, huniq₁, hrefl₁⟩ := hcol₁ ⟨k, by omega⟩
      obtain ⟨u₂, hu₂, hne₂, _, hrefl₂⟩ := hcol₂ ⟨k, by omega⟩
      have hu₂' : IsContactNormal R ε (q₁ ⟨k + 1, by omega⟩) u₂ := by
        simpa [hq_eq] using hu₂
      obtain ⟨c, hc⟩ := huniq₁ u₂ hu₂'
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc
        rw [hc, inner_zero_right] at hne₂
        exact hne₂ rfl
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hrefl₁ hrefl₂
      rw [hrefl₁, hrefl₂, ← hwk, hc, reflect_smul_normal _ _ hc0]
  have hm_eq : m₁ = m₂ := by
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have ht := (hstep (m₁ + 1) le_rfl (by omega)).1
      have h1 : (⟨m₁ + 1, by omega⟩ : Fin (m₁ + 2)) = Fin.last (m₁ + 1) := rfl
      rw [h1, htT₁] at ht
      have hlt2 : t₂ ⟨m₁ + 1, by omega⟩ < t₂ (Fin.last (m₂ + 1)) :=
        hmono₂ (show (⟨m₁ + 1, by omega⟩ : Fin (m₂ + 2)) < Fin.last (m₂ + 1) from
          Fin.lt_def.mpr (by simp; omega))
      rw [htT₂] at hlt2
      linarith
    · have ht := (hstep (m₂ + 1) (by omega) le_rfl).1
      have h2 : (⟨m₂ + 1, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := rfl
      rw [h2, htT₂] at ht
      have hlt1 : t₁ ⟨m₂ + 1, by omega⟩ < t₁ (Fin.last (m₁ + 1)) :=
        hmono₁ (show (⟨m₂ + 1, by omega⟩ : Fin (m₁ + 2)) < Fin.last (m₁ + 1) from
          Fin.lt_def.mpr (by simp; omega))
      rw [htT₁] at hlt1
      linarith
  subst hm_eq
  have hq := (hstep (m₁ + 1) le_rfl le_rfl).2.1
  rw [← hqy₁, ← hqy₂]
  exact hq

private def permConfig {n : ℕ} (π : Equiv.Perm (Fin n)) : Config n ≃ₗᵢ[ℝ] Config n where
  toFun x := (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm (fun p => x (π p.1, p.2))
  invFun x := (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm (fun p => x (π.symm p.1, p.2))
  left_inv x := by ext p; simp
  right_inv x := by ext p; simp
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (π.prodCongr (Equiv.refl (Fin 2))) _ _ (fun p => rfl)

private lemma permConfig_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n) (i : Fin n)
    (d : Fin 2) : permConfig π x (i, d) = x (π i, d) := rfl

private lemma separationSq_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n) (i j : Fin n) :
    separationSq (permConfig π x) i j = separationSq x (π i) (π j) := rfl

private lemma admissible_perm_iff {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (π : Equiv.Perm (Fin n))
    (x : Config n) : Admissible R ε (permConfig π x) ↔ Admissible R ε x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i d => ?_, fun i j hij => ?_⟩
    · simpa [permConfig_apply] using h1 (π.symm i) d
    · simpa [separationSq_perm] using h2 (π.symm i) (π.symm j) (by simp [hij])
  · rintro ⟨h1, h2⟩
    exact ⟨fun i d => h1 (π i) d, fun i j hij => h2 (π i) (π j) (by simp [hij])⟩

private lemma isContactNormal_perm_iff {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (π : Equiv.Perm (Fin n))
    (x u : Config n) :
    IsContactNormal R ε (permConfig π x) (permConfig π u) ↔ IsContactNormal R ε x u := by
  constructor
  · rintro (⟨i, d, hw, hu⟩ | ⟨i, j, hij, hs, hu⟩)
    · refine Or.inl ⟨π i, d, hw, fun p => ?_⟩
      have hp := hu (π.symm p.1, p.2)
      simp only [permConfig_apply, Equiv.apply_symm_apply, Prod.mk.injEq] at hp
      rw [hp]
      by_cases h1 : p.1 = π i
      · by_cases h2 : p.2 = d
        · simp [h1, h2, Prod.ext_iff]
        · simp [h1, h2, Prod.ext_iff]
      · have h1' : π.symm p.1 ≠ i := by
          intro h; apply h1; rw [← h, Equiv.apply_symm_apply]
        simp [h1, h1', Prod.ext_iff]
    · refine Or.inr ⟨π i, π j, by simp [hij], hs, fun p => ?_⟩
      have hp := hu (π.symm p.1, p.2)
      simp only [permConfig_apply, Equiv.apply_symm_apply] at hp
      rw [hp]
      by_cases h1 : p.1 = π i
      · simp [h1]
      · have h1' : π.symm p.1 ≠ i := by
          intro h; apply h1; rw [← h, Equiv.apply_symm_apply]
        by_cases h2 : p.1 = π j
        · simp [h1, h1', h2]
        · have h2' : π.symm p.1 ≠ j := by
            intro h; apply h2; rw [← h, Equiv.apply_symm_apply]
          simp [h1, h1', h2, h2']
  · rintro (⟨i, d, hw, hu⟩ | ⟨i, j, hij, hs, hu⟩)
    · refine Or.inl ⟨π.symm i, d, by simpa [permConfig_apply] using hw, fun p => ?_⟩
      have hp := hu (π p.1, p.2)
      change u (π p.1, p.2) = _
      rw [hp]
      by_cases h1 : p.1 = π.symm i
      · by_cases h2 : p.2 = d
        · simp [h1, h2, Prod.ext_iff]
        · simp [h1, h2, Prod.ext_iff]
      · have h1' : π p.1 ≠ i := by
          intro h; apply h1; rw [← h, Equiv.symm_apply_apply]
        simp [h1, h1', Prod.ext_iff]
    · refine Or.inr ⟨π.symm i, π.symm j, by simp [hij], by simpa [separationSq_perm] using hs,
        fun p => ?_⟩
      have hp := hu (π p.1, p.2)
      change u (π p.1, p.2) = _
      rw [hp]
      by_cases h1 : p.1 = π.symm i
      · simp [h1, permConfig_apply]
      · have h1' : π p.1 ≠ i := by
          intro h; apply h1; rw [← h, Equiv.symm_apply_apply]
        by_cases h2 : p.1 = π.symm j
        · simp [h1, h1', h2, permConfig_apply]
        · have h2' : π p.1 ≠ j := by
            intro h; apply h2; rw [← h, Equiv.symm_apply_apply]
          simp [h1, h1', h2, h2']

private lemma reaches_perm {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} (π : Equiv.Perm (Fin n))
    {x v y : Config n} (h : Reaches R ε T x v y) :
    Reaches R ε T (permConfig π x) (permConfig π v) (permConfig π y) := by
  rcases h with ⟨m, t, q, w, hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩
  refine ⟨m, t, fun k => permConfig π (q k), fun k => permConfig π (w k),
    hmono, ht0, htT, by dsimp only; rw [hq0], by dsimp only; rw [hqy], by dsimp only; rw [hw0], ?_, ?_⟩
  · intro k
    obtain ⟨hstep, hadm⟩ := hseg k
    refine ⟨by dsimp only; rw [hstep, map_add, map_smul], fun s hs => ?_⟩
    dsimp only
    rw [← map_smul, ← map_add]
    exact (admissible_perm_iff π _).mpr (hadm s hs)
  · intro k
    obtain ⟨u, hu, hne, huniq, hrefl⟩ := hcol k
    refine ⟨permConfig π u, (isContactNormal_perm_iff π _ _).mpr hu, ?_, ?_, ?_⟩
    · dsimp only
      rwa [(permConfig π).inner_map_map]
    · intro u' hu'
      dsimp only at hu'
      have hu'' : IsContactNormal R ε (q k.castSucc.succ) ((permConfig π).symm u') := by
        rw [← isContactNormal_perm_iff π]
        simpa using hu'
      obtain ⟨c, hc⟩ := huniq _ hu''
      refine ⟨c, ?_⟩
      have := congrArg (permConfig π) hc
      simpa [map_smul] using this
    · dsimp only
      rw [hrefl, map_sub, map_smul, (permConfig π).inner_map_map, (permConfig π).norm_map]

private lemma measurePreserving_normalize_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (hmp : MeasurePreserving e μ μ) {S : Set X}
    (hS : e ⁻¹' S = S) :
    MeasurePreserving e (normalize (μ.restrict S)) (normalize (μ.restrict S)) := by
  have hres : (μ.restrict S).map e = μ.restrict S := by
    ext s hs
    calc ((μ.restrict S).map e) s
        = (μ.restrict S) (e ⁻¹' s) := MeasurableEquiv.map_apply e s
      _ = μ (e ⁻¹' s ∩ S) := Measure.restrict_apply (hs.preimage e.measurable)
      _ = μ (e ⁻¹' s ∩ e ⁻¹' S) := by rw [hS]
      _ = μ (e ⁻¹' (s ∩ S)) := by rw [← Set.preimage_inter]
      _ = (μ.map e) (s ∩ S) := (MeasurableEquiv.map_apply e _).symm
      _ = μ (s ∩ S) := by rw [hmp.map_eq]
      _ = (μ.restrict S) s := (Measure.restrict_apply hs).symm
  refine ⟨e.measurable, ?_⟩
  simp only [OMA.S_mo_463063.normalize, Measure.map_smul, hres]

private lemma measurePreserving_perm {n : ℕ} (R : Fin 2 → ℝ) (ε K : ℝ) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving
      (Prod.map (permConfig π) (permConfig π))
      (initialLaw n R ε K) (initialLaw n R ε K) := by
  set P := {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  set V := Metric.sphere (0 : Config n) (Real.sqrt (2 * K * n))
  let e : Config n ≃ᵐ Config n := (permConfig π).toHomeomorph.toMeasurableEquiv
  have hP : e ⁻¹' P = P := by
    ext x
    simp only [Set.mem_preimage, P, Set.mem_setOf_eq]
    change (Admissible R ε (permConfig π x) ∧ ∀ i, permConfig π x (i, 0) ≤ -ε) ↔
      (Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε)
    rw [admissible_perm_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i => by simpa [permConfig_apply] using h2 (π.symm i)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i => h2 (π i)⟩
  have hV : e ⁻¹' V = V := by
    ext v
    simp only [Set.mem_preimage, V, Metric.mem_sphere, dist_zero_right]
    change ‖permConfig π v‖ = _ ↔ ‖v‖ = _
    rw [(permConfig π).norm_map]
  have hmp_vol : MeasurePreserving e
      (normalize (volume.restrict P)) (normalize (volume.restrict P)) :=
    measurePreserving_normalize_restrict (permConfig π).measurePreserving hP
  have hmp_vel : MeasurePreserving e
      (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V))
      (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V)) :=
    measurePreserving_normalize_restrict
      ((permConfig π).toIsometryEquiv.measurePreserving_hausdorffMeasure (2 * (n : ℝ) - 1)) hV
  haveI : IsFiniteMeasure (normalize (volume.restrict P)) := normalize_isFiniteMeasure _
  haveI : IsFiniteMeasure (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V)) :=
    normalize_isFiniteMeasure _
  exact hmp_vol.prod hmp_vel

private lemma imbalance_sq_eq_sum {n : ℕ} (hn : 0 < n) (y : Config n) :
    (imbalance y) ^ 2 =
      (1 / (n : ℝ)) +
        (1 / (n : ℝ) ^ 2) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (if y (i, 0) ≤ 0 then (1 : ℝ) else -1) *
              (if y (j, 0) ≤ 0 then (1 : ℝ) else -1) := by
  classical
  set σ : Fin n → ℝ := fun i => if y (i, 0) ≤ 0 then 1 else -1
  have hsum_σ : ∑ i : Fin n, σ i =
      2 * ((Finset.univ.filter (fun i : Fin n => y (i, 0) ≤ 0)).card : ℝ) - n := by
    have h1 : ∀ i : Fin n, σ i = 2 * (if y (i, 0) ≤ 0 then (1 : ℝ) else 0) - 1 := by
      intro i; dsimp only [σ]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_boole]
  have himb : (imbalance y) ^ 2 = (∑ i : Fin n, σ i) ^ 2 / (n : ℝ) ^ 2 := by
    simp only [imbalance, div_pow, sq_abs, hsum_σ]
  have hsq : (∑ i : Fin n, σ i) ^ 2 =
      (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, σ i * σ j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, σ i * σ j = 1 + ∑ j ∈ Finset.univ.erase i, σ i * σ j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : σ i * σ i = 1 := by dsimp only [σ]; split_ifs <;> ring
      rw [hdiag]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [himb, hsq]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only [σ]
  field_simp [hn0]

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_463063.main := by
  intro hH1 hH2 hH3 R K cMin cMax hR hK hcMin hc η hη
  have hR0 : 0 < R 0 := hR 0
  have hR1 : 0 < R 1 := hR 1
  set r : ℝ := R 1 / R 0
  have hr : 0 < r := div_pos hR1 hR0
  set lam : ℝ := (R 0)⁻¹
  have hlam : 0 < lam := inv_pos.mpr hR0
  set mu : ℝ := (Real.sqrt K)⁻¹
  have hmu : 0 < mu := inv_pos.mpr (Real.sqrt_pos.mpr hK)
  set cMin' : ℝ := lam * cMin
  set cMax' : ℝ := lam * cMax
  have hcMin' : 0 < cMin' := mul_pos hlam hcMin
  have hc' : cMin' ≤ cMax' := mul_le_mul_of_nonneg_left hc hlam.le
  obtain ⟨N₁, hN₁⟩ := hH1 r cMin' cMax' hr hcMin' hc'
  obtain ⟨N₂, hN₂⟩ := hH2 r cMin' cMax' hr hcMin' hc'
  have hη0 : 0 < η := hη.1
  have hη1 : η < 1 := hη.2
  have hδ : 0 < η ^ 3 / 4 := by positivity
  obtain ⟨N₃, T₀', hT₀', hN₃⟩ := hH3 r cMin' cMax' hr hcMin' hc' (η ^ 3 / 4) hδ
  refine ⟨max (max (max N₁ N₂) (N₃ + 2)) (max 2 (Nat.ceil (2 / η ^ 3))), (mu / lam) * T₀',
    mul_pos (div_pos hmu hlam) hT₀', ?_⟩
  intro n ε T hnN hn0 hc1 hc2 hT
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hnN
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hnN
  have hn3 : N₃ + 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hn_two : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
  have hn_ceil : Nat.ceil (2 / η ^ 3) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hm3 : N₃ ≤ m := by omega
  set R' : Fin 2 → ℝ := fun d : Fin 2 => if d = 0 then 1 else r
  have hR'_eq : (fun d : Fin 2 => lam * R d) = R' := by
    ext d
    fin_cases d
    · simp [R', lam, inv_mul_cancel₀ hR0.ne']
    · simp [R', r, lam, div_eq_inv_mul]
  set ε' : ℝ := lam * ε
  set T' : ℝ := (lam / mu) * T
  have hc1' : cMin' ≤ ((m + 2 : ℕ) : ℝ) * ε' := by
    dsimp only [cMin', ε']
    have := mul_le_mul_of_nonneg_left hc1 hlam.le
    linarith
  have hc2' : ((m + 2 : ℕ) : ℝ) * ε' ≤ cMax' := by
    dsimp only [cMax', ε']
    have := mul_le_mul_of_nonneg_left hc2 hlam.le
    linarith
  have hT' : T₀' ≤ T' := by
    have := mul_le_mul_of_nonneg_left hT (div_pos hlam hmu).le
    calc T₀' = (lam / mu) * ((mu / lam) * T₀') := by field_simp [hlam.ne', hmu.ne']
      _ ≤ T' := this
  have hT'_pos : 0 < T' := lt_of_lt_of_le hT₀' hT'
  set μ' : Measure (Config (m + 2) × Config (m + 2)) := initialLaw (m + 2) R' ε' 1
  have hμ'_univ : μ' Set.univ = 1 := hN₁ (m + 2) ε' hn1 hn0 hc1' hc2'
  haveI : IsProbabilityMeasure μ' := ⟨hμ'_univ⟩
  obtain ⟨Φ, hΦ_meas, hΦ_ae⟩ := hN₂ (m + 2) ε' T' hn2 hn0 hc1' hc2' hT'_pos
  have hSame := hN₃ m ε' T' hm3 hc1' hc2' hT'
  -- Bound the dimensionless probability using permutation symmetry + Markov
  set σ : Fin (m + 2) → Config (m + 2) → ℝ := fun i y => if y (i, 0) ≤ 0 then 1 else -1
  have hσ_meas : ∀ i : Fin (m + 2), Measurable (fun z : Config (m + 2) × Config (m + 2) => σ i (Φ z)) := by
    intro i
    have hcoord : Measurable (fun z : Config (m + 2) × Config (m + 2) => Φ z (i, 0)) :=
      (EuclideanSpace.proj (i, 0)).continuous.measurable.comp hΦ_meas
    exact Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const measurable_const
  have hσ_int : ∀ i j : Fin (m + 2), Integrable (fun z => σ i (Φ z) * σ j (Φ z)) μ' := by
    intro i j
    refine Integrable.of_bound ((hσ_meas i).mul (hσ_meas j)).aestronglyMeasurable 1 ?_
    filter_upwards with z
    dsimp only [σ]
    split_ifs <;> norm_num
  -- Permutations preserve the integral of σ i (Φ z) * σ j (Φ z)
  have hpair_eq : ∀ i j : Fin (m + 2), i ≠ j →
      ∫ z, σ i (Φ z) * σ j (Φ z) ∂μ' =
        ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' := by
    intro i j hij
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
    let π₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
    let j' : Fin (m + 2) := π₁.symm j
    have hj'0 : j' ≠ 0 := by
      intro h
      apply hij
      have := congrArg π₁ h
      simpa [j', π₁] using this.symm
    let π : Equiv.Perm (Fin (m + 2)) := (Equiv.swap 1 j').trans π₁
    have hπ0 : π 0 = i := by
      change π₁ (Equiv.swap 1 j' 0) = i
      rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm]
      exact Equiv.swap_apply_left 0 i
    have hπ1 : π 1 = j := by
      change π₁ (Equiv.swap 1 j' 1) = j
      rw [Equiv.swap_apply_left]
      exact Equiv.apply_symm_apply π₁ j
    have hmp : MeasurePreserving (Prod.map (permConfig π) (permConfig π)) μ' μ' :=
      measurePreserving_perm R' ε' 1 π
    have hae_comm : ∀ᵐ z ∂μ', Φ (Prod.map (permConfig π) (permConfig π) z) = permConfig π (Φ z) := by
      have h1 : ∀ᵐ z ∂μ',
          Reaches R' ε' T' (permConfig π z.1) (permConfig π z.2)
            (Φ (Prod.map (permConfig π) (permConfig π) z)) :=
        hmp.quasiMeasurePreserving.ae hΦ_ae
      filter_upwards [hΦ_ae, h1] with z hz hzp
      exact reaches_unique hzp (reaches_perm π hz)
    have hint1 : ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' =
        ∫ z, σ 0 (Φ (Prod.map (permConfig π) (permConfig π) z)) *
          σ 1 (Φ (Prod.map (permConfig π) (permConfig π) z)) ∂μ' := by
      let he : Config (m + 2) × Config (m + 2) ≃ᵐ Config (m + 2) × Config (m + 2) :=
        ((permConfig π).toHomeomorph.toMeasurableEquiv).prodCongr
          ((permConfig π).toHomeomorph.toMeasurableEquiv)
      have hmp_e : MeasurePreserving he μ' μ' := hmp
      exact (hmp_e.integral_comp' (g := fun z => σ 0 (Φ z) * σ 1 (Φ z))).symm
    rw [hint1]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hae_comm] with z hz
    rw [hz]
    simp only [σ, permConfig_apply, hπ0, hπ1]
  -- Bound the (0, 1) pair correlation using H3
  set S₀ : Set (Config (m + 2) × Config (m + 2)) := {z | Φ z (0, 0) ≤ 0 ↔ Φ z (1, 0) ≤ 0}
  have hS₀_meas : MeasurableSet S₀ := by
    have h0 : MeasurableSet {z : Config (m + 2) × Config (m + 2) | Φ z (0, 0) ≤ 0} :=
      measurableSet_Iic.preimage ((EuclideanSpace.proj (0, 0)).continuous.measurable.comp hΦ_meas)
    have h1 : MeasurableSet {z : Config (m + 2) × Config (m + 2) | Φ z (1, 0) ≤ 0} :=
      measurableSet_Iic.preimage ((EuclideanSpace.proj (1, 0)).continuous.measurable.comp hΦ_meas)
    have heq : S₀ = ({z | Φ z (0, 0) ≤ 0} ∩ {z | Φ z (1, 0) ≤ 0}) ∪
        ({z | Φ z (0, 0) ≤ 0}ᶜ ∩ {z | Φ z (1, 0) ≤ 0}ᶜ) := by
      ext z
      simp only [S₀, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (h0.inter h1).union (h0.compl.inter h1.compl)
  have hS₀_le : μ' S₀ ≤ ENNReal.ofReal (1 / 2 + η ^ 3 / 4) := by
    set E := {z : Config (m + 2) × Config (m + 2) | ¬ Reaches R' ε' T' z.1 z.2 (Φ z)}
    have hE0 : μ' E = 0 := ae_iff.mp hΦ_ae
    have hsub : S₀ ⊆ E ∪ {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧
        (y (0, 0) ≤ 0 ↔ y (1, 0) ≤ 0)} := by
      intro z hz
      by_cases hr : Reaches R' ε' T' z.1 z.2 (Φ z)
      · exact Or.inr ⟨Φ z, hr, hz⟩
      · exact Or.inl hr
    calc μ' S₀ ≤ μ' (E ∪ {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧
            (y (0, 0) ≤ 0 ↔ y (1, 0) ≤ 0)}) := measure_mono hsub
      _ ≤ μ' E + μ' {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧
            (y (0, 0) ≤ 0 ↔ y (1, 0) ≤ 0)} := measure_union_le _ _
      _ = μ' {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧
            (y (0, 0) ≤ 0 ↔ y (1, 0) ≤ 0)} := by rw [hE0, zero_add]
      _ ≤ ENNReal.ofReal (1 / 2 + η ^ 3 / 4) := hSame
  have hS₀_real : μ'.real S₀ ≤ 1 / 2 + η ^ 3 / 4 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS₀_le).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hpair_bound : ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' ≤ η ^ 3 / 2 := by
    have hpt : ∀ z, σ 0 (Φ z) * σ 1 (Φ z) =
        2 * S₀.indicator (fun _ => (1 : ℝ)) z - 1 := by
      intro z
      by_cases hz : z ∈ S₀
      · rw [Set.indicator_of_mem hz]
        dsimp only [σ, S₀] at hz ⊢
        by_cases h0 : Φ z (0, 0) ≤ 0
        · have h1 := hz.mp h0; simp [h0, h1]; ring
        · have h1 : ¬ Φ z (1, 0) ≤ 0 := fun h => h0 (hz.mpr h); simp [h0, h1]; ring
      · rw [Set.indicator_of_notMem hz]
        dsimp only [σ, S₀] at hz ⊢
        by_cases h0 : Φ z (0, 0) ≤ 0
        · have h1 : ¬ Φ z (1, 0) ≤ 0 := fun h => hz ⟨fun _ => h, fun _ => h0⟩
          simp [h0, h1]
        · have h1 : Φ z (1, 0) ≤ 0 := by
            by_contra h1; exact hz ⟨fun h => (h0 h).elim, fun h => (h1 h).elim⟩
          simp [h0, h1]
    simp_rw [hpt]
    have hint_ind : Integrable (S₀.indicator (fun _ => (1 : ℝ))) μ' :=
      (integrable_const (1 : ℝ)).indicator hS₀_meas
    rw [integral_sub (hint_ind.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_indicator_const _ hS₀_meas, integral_const]
    simp only [smul_eq_mul, mul_one, probReal_univ]
    linarith
  -- Compute E[(imbalance (Φ z))^2] <= η^3
  have himb_sq_eq : ∀ z, (imbalance (Φ z)) ^ 2 =
      (1 / ((m + 2 : ℕ) : ℝ)) +
        (1 / ((m + 2 : ℕ) : ℝ) ^ 2) *
          ∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i, σ i (Φ z) * σ j (Φ z) :=
    fun z => imbalance_sq_eq_sum hn0 (Φ z)
  have himb_int : Integrable (fun z => (imbalance (Φ z)) ^ 2) μ' := by
    simp_rw [himb_sq_eq]
    refine (integrable_const _).add ?_
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hσ_int i j
  have himb_integral_le : ∫ z, (imbalance (Φ z)) ^ 2 ∂μ' ≤ η ^ 3 := by
    simp_rw [himb_sq_eq]
    rw [integral_add (integrable_const _) (Integrable.const_mul
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hσ_int i j) _),
      integral_const, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hσ_int i j]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    have hinner_sum : ∀ i : Fin (m + 2),
        ∫ z, ∑ j ∈ Finset.univ.erase i, σ i (Φ z) * σ j (Φ z) ∂μ' =
          (((m + 2 : ℕ) : ℝ) - 1) * ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' := by
      intro i
      rw [integral_finsetSum _ fun j _ => hσ_int i j]
      have hcongr : ∑ j ∈ Finset.univ.erase i, ∫ z, σ i (Φ z) * σ j (Φ z) ∂μ' =
          ∑ _j ∈ Finset.univ.erase i, ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' :=
        Finset.sum_congr rfl fun j hj => hpair_eq i j (Finset.ne_of_mem_erase hj).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub hn0, Nat.cast_one]
    simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn0
    have h1_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ η ^ 3 / 2 := by
      have hceil : 2 / η ^ 3 ≤ ((m + 2 : ℕ) : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil)
      rw [div_le_iff₀ (by positivity)] at hceil
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcoeff_le : (1 / ((m + 2 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * ((((m + 2 : ℕ) : ℝ) - 1) *
        ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ')) ≤ η ^ 3 / 2 := by
      have hratio : (1 / ((m + 2 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) =
          (((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ) := by
        field_simp [hn_pos.ne']
      have hrew : (1 / ((m + 2 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * ((((m + 2 : ℕ) : ℝ) - 1) *
          ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ')) =
          ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) * ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' := by
        calc (1 / ((m + 2 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * ((((m + 2 : ℕ) : ℝ) - 1) *
              ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ'))
            = ((1 / ((m + 2 : ℕ) : ℝ) ^ 2) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) *
              ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' := by ring
          _ = ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) *
              ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ' := by rw [hratio]
      rw [hrew]
      have hfrac_nonneg : 0 ≤ (((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn0
        positivity
      have hfrac_le : (((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; linarith
      calc ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) * ∫ z, σ 0 (Φ z) * σ 1 (Φ z) ∂μ'
          ≤ ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) * (η ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left hpair_bound hfrac_nonneg
        _ ≤ 1 * (η ^ 3 / 2) := mul_le_mul_of_nonneg_right hfrac_le (by positivity)
        _ = η ^ 3 / 2 := one_mul _
    linarith
  -- Markov's inequality for (imbalance (Φ z))^2 at threshold η^2
  have hmarkov : η ^ 2 * μ'.real {z | η ^ 2 ≤ (imbalance (Φ z)) ^ 2} ≤
      ∫ z, (imbalance (Φ z)) ^ 2 ∂μ' :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) himb_int (η ^ 2)
  have hbad_real : μ'.real {z | η < imbalance (Φ z)} ≤ η := by
    have hsub : {z : Config (m + 2) × Config (m + 2) | η < imbalance (Φ z)} ⊆
        {z | η ^ 2 ≤ (imbalance (Φ z)) ^ 2} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      exact sq_le_sq' (by linarith) hz.le
    have hmono : μ'.real {z | η < imbalance (Φ z)} ≤ μ'.real {z | η ^ 2 ≤ (imbalance (Φ z)) ^ 2} :=
      measureReal_mono hsub (measure_ne_top μ' _)
    have h1 : η ^ 2 * μ'.real {z | η < imbalance (Φ z)} ≤ η ^ 3 :=
      (mul_le_mul_of_nonneg_left hmono (sq_nonneg η)).trans (hmarkov.trans himb_integral_le)
    nlinarith [sq_pos_of_pos hη0]
  have hbad_meas : μ' {z | η < imbalance (Φ z)} ≤ ENNReal.ofReal η := by
    have hfin : μ' {z | η < imbalance (Φ z)} ≠ ⊤ := measure_ne_top μ' _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hbad_real
  -- Combine full-measure trajectory existence and bad-set bound
  have hgood' : ENNReal.ofReal (1 - η) ≤
      μ' {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧ imbalance y ≤ η} := by
    set E := {z : Config (m + 2) × Config (m + 2) | ¬ Reaches R' ε' T' z.1 z.2 (Φ z)}
    set G' := {z : Config (m + 2) × Config (m + 2) | ∃ y : Config (m + 2),
      Reaches R' ε' T' z.1 z.2 y ∧ imbalance y ≤ η}
    set B' := {z : Config (m + 2) × Config (m + 2) | η < imbalance (Φ z)}
    have hE0 : μ' E = 0 := ae_iff.mp hΦ_ae
    have hcov : (Set.univ : Set (Config (m + 2) × Config (m + 2))) ⊆ E ∪ G' ∪ B' := by
      intro z _
      by_cases hr : Reaches R' ε' T' z.1 z.2 (Φ z)
      · by_cases hi : imbalance (Φ z) ≤ η
        · exact Or.inl (Or.inr ⟨Φ z, hr, hi⟩)
        · exact Or.inr (lt_of_not_ge hi)
      · exact Or.inl (Or.inl hr)
    have hsum : (1 : ℝ≥0∞) ≤ μ' G' + ENNReal.ofReal η := by
      calc (1 : ℝ≥0∞) = μ' Set.univ := hμ'_univ.symm
        _ ≤ μ' (E ∪ G' ∪ B') := measure_mono hcov
        _ ≤ μ' (E ∪ G') + μ' B' := measure_union_le _ _
        _ ≤ (μ' E + μ' G') + μ' B' := add_le_add (measure_union_le _ _) le_rfl
        _ = μ' G' + μ' B' := by rw [hE0, zero_add]
        _ ≤ μ' G' + ENNReal.ofReal η := add_le_add le_rfl hbad_meas
    have h1 : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hη0.le]
      simp
    rw [← h1] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  -- Pull back along dimensionless scaling
  have hK' : mu ^ 2 * K = 1 := by
    dsimp only [mu]
    rw [inv_pow, Real.sq_sqrt hK.le, inv_mul_cancel₀ hK.ne']
  have hmap : (initialLaw (m + 2) R ε K).map
      ((scaleEquiv lam hlam).prodCongr (scaleEquiv mu hmu)) = μ' := by
    have h := map_initialLaw_scale (R := R) (ε := ε) hn0 hK hlam hmu
    rwa [hR'_eq, hK'] at h
  set e : Config (m + 2) × Config (m + 2) ≃ᵐ Config (m + 2) × Config (m + 2) :=
    (scaleEquiv lam hlam).prodCongr (scaleEquiv mu hmu)
  have hpre : e ⁻¹' {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧ imbalance y ≤ η} =
      {z | ∃ y : Config (m + 2), Reaches R ε T z.1 z.2 y ∧ imbalance y ≤ η} := by
    ext ⟨x, v⟩
    change (∃ y' : Config (m + 2),
        Reaches R' ε' T' (lam • x) (mu • v) y' ∧ imbalance y' ≤ η) ↔
      (∃ y : Config (m + 2), Reaches R ε T x v y ∧ imbalance y ≤ η)
    constructor
    · rintro ⟨y', hr', hi'⟩
      refine ⟨lam⁻¹ • y', ?_, ?_⟩
      · have hr'' : Reaches (fun d => lam * R d) (lam * ε) ((lam / mu) * T)
            (lam • x) (mu • v) (lam • (lam⁻¹ • y')) := by
          rwa [hR'_eq, smul_inv_smul₀ hlam.ne']
        exact (reaches_scale_iff hlam hmu).mp hr''
      · rwa [imbalance_smul (inv_pos.mpr hlam)]
    · rintro ⟨y, hr, hi⟩
      refine ⟨lam • y, ?_, ?_⟩
      · have hr' := (reaches_scale_iff hlam hmu).mpr hr
        rwa [hR'_eq] at hr'
      · rwa [imbalance_smul hlam]
  have heq_meas : μ' {z | ∃ y : Config (m + 2), Reaches R' ε' T' z.1 z.2 y ∧ imbalance y ≤ η} =
      initialLaw (m + 2) R ε K {z | ∃ y : Config (m + 2), Reaches R ε T z.1 z.2 y ∧ imbalance y ≤ η} := by
    rw [← hmap]
    exact (MeasurableEquiv.map_apply e _).trans (by rw [hpre])
  rwa [heq_meas] at hgood'

end OMA.R_mo_463063_R1
