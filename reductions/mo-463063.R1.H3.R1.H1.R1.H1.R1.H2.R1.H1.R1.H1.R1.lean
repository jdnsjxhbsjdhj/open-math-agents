import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Gaussian velocities in a fixed particle count.
Radial projection sends the Gaussian velocities to the prescribed energy shell.
Velocity rescaling changes the billiard clock. Conservation of kinetic energy
and Cauchy–Schwarz bound the error for the mode averaged over all labels.
Permutation invariance identifies that average with the tagged expectation.
The measurable-flow hypothesis reuses the earlier fixed-energy flow theorem.
The kinetic comparison needs a growing time interval in the reflecting rectangle.
Deng, Hani and Ma (arXiv:2503.01800) treat periodic boundaries and a random
particle count. Dolmaire (arXiv:2102.05513) treats specular reflection in a
half-space on a short time interval.
-/

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

-- The local billiard lemmas below are from the ancestor reductions.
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

private lemma reflect_norm {n : ℕ} (w u : Config n) :
    ‖w - (2 * ⟪w, u⟫_ℝ / ‖u‖ ^ 2) • u‖ = ‖w‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The segments and the collisions of a trajectory with `m` collisions, without end data. -/
private def Chain {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (m : ℕ) (t : Fin (m + 2) → ℝ)
    (q : Fin (m + 2) → Config n) (w : Fin (m + 1) → Config n) : Prop :=
  (∀ k : Fin (m + 1),
      q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
        ∀ s ∈ Icc (t k.castSucc) (t k.succ),
          Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
    ∀ k : Fin m, ∃ u : Config n,
      IsContactNormal R ε (q k.castSucc.succ) u ∧
      ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
      (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' →
        ∃ c : ℝ, u' = c • u) ∧
      w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u

private lemma chain_norm {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} {m : ℕ} {t : Fin (m + 2) → ℝ}
    {q : Fin (m + 2) → Config n} {w : Fin (m + 1) → Config n} (h : Chain R ε m t q w)
    (k : Fin (m + 1)) : ‖w k‖ = ‖w 0‖ := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u, _, _, _, hr⟩ := h.2 k
    rw [hr, reflect_norm, ih]

/-- A trajectory can be cut at a time inside its last segment. -/
private lemma chain_cut {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} {m : ℕ} {t : Fin (m + 2) → ℝ}
    {q : Fin (m + 2) → Config n} {w : Fin (m + 1) → Config n} (ht : StrictMono t)
    (ht0 : t 0 = 0) (h : Chain R ε m t q w) {T : ℝ} (haT : t (Fin.last m).castSucc < T)
    (hTb : T ≤ t (Fin.last (m + 1))) :
    Reaches R ε T (q 0) (w 0)
      (q (Fin.last m).castSucc + (T - t (Fin.last m).castSucc) • w (Fin.last m)) := by
  obtain ⟨hseg, hcol⟩ := h
  set p : Config n := q (Fin.last m).castSucc + (T - t (Fin.last m).castSucc) • w (Fin.last m)
    with hp
  let t' : Fin (m + 2) → ℝ := Fin.lastCases T (fun k => t k.castSucc)
  let q' : Fin (m + 2) → Config n := Fin.lastCases p (fun k => q k.castSucc)
  have ht'l : t' (Fin.last (m + 1)) = T := by simp [t']
  have ht'c : ∀ k : Fin (m + 1), t' k.castSucc = t k.castSucc := fun k => by simp [t']
  have hq'l : q' (Fin.last (m + 1)) = p := by simp [q']
  have hq'c : ∀ k : Fin (m + 1), q' k.castSucc = q k.castSucc := fun k => by simp [q']
  refine ⟨m, t', q', w, ?_, ?_, ht'l, ?_, hq'l, rfl, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [ht'l, ht'c]
        refine lt_of_le_of_lt (ht.monotone ?_) haT
        exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)
      | cast j =>
        rw [ht'c, ht'c]
        exact ht hij
  · have := ht'c 0
    rw [Fin.castSucc_zero] at this
    rw [this, ht0]
  · have := hq'c 0
    rw [Fin.castSucc_zero] at this
    exact this
  · intro k
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, ht'l, hq'l, ht'c, hq'c]
      refine ⟨rfl, fun s hs => (hseg (Fin.last m)).2 s ⟨hs.1, ?_⟩⟩
      rw [Fin.succ_last]
      exact hs.2.trans hTb
    | cast k =>
      rw [Fin.succ_castSucc, ht'c, ht'c, hq'c, hq'c, ← Fin.succ_castSucc]
      exact hseg k.castSucc
  · intro k
    rw [Fin.succ_castSucc, hq'c, ← Fin.succ_castSucc]
    exact hcol k

/-- The position at an earlier time, with a speed bound for the displacement. -/
private lemma chain_earlier {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} (m : ℕ) :
    ∀ (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n) (w : Fin (m + 1) → Config n),
      StrictMono t → t 0 = 0 → Chain R ε m t q w →
      ∀ T : ℝ, 0 < T → T ≤ t (Fin.last (m + 1)) →
        ∃ p : Config n, Reaches R ε T (q 0) (w 0) p ∧
          ‖q (Fin.last (m + 1)) - p‖ ≤ (t (Fin.last (m + 1)) - T) * ‖w 0‖ := by
  induction m with
  | zero =>
    intro t q w ht ht0 h T hT hTb
    have ha : t (Fin.last 0).castSucc < T := by
      have : t (Fin.last 0).castSucc = 0 := ht0
      rw [this]; exact hT
    refine ⟨_, chain_cut ht ht0 h ha hTb, ?_⟩
    have hs := (h.1 (Fin.last 0)).1
    rw [Fin.succ_last] at hs
    rw [hs, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, sub_sub_sub_cancel_right,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hTb), chain_norm h]
  | succ m ih =>
    intro t q w ht ht0 h T hT hTb
    have hs := (h.1 (Fin.last (m + 1))).1
    rw [Fin.succ_last] at hs
    rcases lt_or_ge (t (Fin.last (m + 1)).castSucc) T with ha | ha
    · refine ⟨_, chain_cut ht ht0 h ha hTb, ?_⟩
      rw [hs, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, sub_sub_sub_cancel_right,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hTb), chain_norm h]
    · have hc : Chain R ε m (fun k => t k.castSucc) (fun k => q k.castSucc)
          (fun k => w k.castSucc) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · have := h.1 k.castSucc
          rw [Fin.succ_castSucc] at this
          exact this
        · have := h.2 k.castSucc
          rw [Fin.succ_castSucc] at this
          exact this
      obtain ⟨p, hp, hd⟩ := ih (fun k => t k.castSucc) (fun k => q k.castSucc)
        (fun k => w k.castSucc) (fun i j hij => ht (Fin.castSucc_lt_castSucc_iff.mpr hij))
        ht0 hc T hT ha
      refine ⟨p, hp, ?_⟩
      have hle : t (Fin.last (m + 1)).castSucc ≤ t (Fin.last (m + 1 + 1)) :=
        ht.monotone (Fin.le_last _)
      have hd' : ‖q (Fin.last (m + 1)).castSucc - p‖ ≤
          (t (Fin.last (m + 1)).castSucc - T) * ‖w 0‖ := hd
      have e : q (Fin.last (m + 1 + 1)) - p =
          (t (Fin.last (m + 1 + 1)) - t (Fin.last (m + 1)).castSucc) • w (Fin.last (m + 1)) +
            (q (Fin.last (m + 1)).castSucc - p) := by rw [hs]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), chain_norm h]
      linarith

private lemma reaches_earlier {n : ℕ} {R : Fin 2 → ℝ} {ε T t : ℝ} {x v y : Config n}
    (h : Reaches R ε t x v y) (hT : 0 < T) (hTt : T ≤ t) :
    ∃ p, Reaches R ε T x v p ∧ ‖y - p‖ ≤ (t - T) * ‖v‖ := by
  obtain ⟨m, s, q, w, hs, hs0, hsT, rfl, rfl, rfl, hseg, hcol⟩ := h
  subst hsT
  exact chain_earlier m s q w hs hs0 ⟨hseg, hcol⟩ T hT hTt

private lemma ae_speed (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    ∀ᵐ z ∂(initialLaw m R ε 1), ‖z.2‖ ^ 2 = 2 * (m : ℝ) := by
  set V := Metric.sphere (0 : Config m) (Real.sqrt (2 * 1 * m)) with hV
  set P := {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  haveI : IsFiniteMeasure (normalize (volume.restrict P)) := normalize_isFiniteMeasure _
  haveI : IsFiniteMeasure (normalize ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict V)) :=
    normalize_isFiniteMeasure _
  have h1 : ∀ᵐ v ∂((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict V : Measure (Config m)),
      v ∈ V := ae_restrict_mem Metric.isClosed_sphere.measurableSet
  have h2 : ∀ᵐ v ∂(normalize ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict V)),
      v ∈ V := Measure.ae_smul_measure h1 _
  have h3 : ∀ᵐ z ∂((normalize (volume.restrict P)).prod
      (normalize ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict V))), z.2 ∈ V :=
    Measure.quasiMeasurePreserving_snd.ae h2
  change ∀ᵐ z ∂((normalize (volume.restrict P)).prod
      (normalize ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict V))), _
  filter_upwards [h3] with z hz
  rw [hV, mem_sphere_zero_iff_norm] at hz
  rw [hz, Real.sq_sqrt (by positivity)]
  ring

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

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vector with angle `θ`. -/
private noncomputable def dir (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The hard-disk collision operator at one point of space, for a disk of unit diameter. -/
private noncomputable def collision (f : Plane → ℝ) (v : Plane) : ℝ :=
  ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
    max ⟪v - w, dir θ⟫_ℝ 0 *
      (f (v - ⟪v - w, dir θ⟫_ℝ • dir θ) * f (w + ⟪v - w, dir θ⟫_ℝ • dir θ) - f v * f w)

/-- The initial density: uniform on the left half of the box, with standard Gaussian
velocities. It is extended to the plane by the reflections in the walls. -/
private noncomputable def initialDensity (r : ℝ) (x v : Plane) : ℝ :=
  (if Real.sin (Real.pi / 2 * x 0) < 0 then (2 * r)⁻¹ else 0) *
    ((2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2))

/-- Reflection of a position in the line `x d = a`. -/
private noncomputable def reflectPos (d : Fin 2) (a : ℝ) (x : Plane) : Plane :=
  x + (2 * (a - x d)) • EuclideanSpace.single d (1 : ℝ)

/-- Reflection of a velocity in a wall that is orthogonal to the direction `d`. -/
private noncomputable def reflectVel (d : Fin 2) (v : Plane) : Plane :=
  v - (2 * v d) • EuclideanSpace.single d (1 : ℝ)

/-- `F` is a global mild solution of the Boltzmann equation with collision rate `c` in the box
`[-1, 1] × [-r, r]` with specular walls (unfolded to the plane), it starts from the
half-filled box, and it has a Gaussian bound that is uniform in time. -/
private def IsKinetic (r c A β : ℝ) (F : ℝ → Plane → Plane → ℝ) : Prop :=
  (Measurable fun p : ℝ × Plane × Plane => F p.1 p.2.1 p.2.2) ∧
  (∀ t, 0 ≤ t → ∀ x v, 0 ≤ F t x v) ∧
  (∀ t, 0 ≤ t → ∀ x v, F t x v ≤ A * Real.exp (-β * ‖v‖ ^ 2)) ∧
  (∀ t, 0 ≤ t → ∀ x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
    F t (reflectPos d a x) (reflectVel d v) = F t x v) ∧
  ∀ t, 0 ≤ t → ∀ x v,
    F t (x + t • v) v =
      initialDensity r x v + ∫ s in (0 : ℝ)..t, c * collision (F s (x + s • v)) v

/-- The odd Neumann mode of a one-particle density in the box. -/
private noncomputable def kineticMode (r : ℝ) (k : ℕ) (f : Plane → Plane → ℝ) : ℝ :=
  ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
    Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) * f x v

private abbrev phase (m : ℕ) := Config m × Config m

private def box (r : ℝ) (d : Fin 2) : ℝ := if d = 0 then 1 else r

private noncomputable def canonical (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    Measure (phase m) :=
  (normalize (volume.restrict {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε})).prod
    (stdGaussian (Config m))

private noncomputable def speedScale {m : ℕ} (v : Config m) :=
  ‖v‖ / Real.sqrt (2 * (m : ℝ))

private noncomputable def toFixedEnergy {m : ℕ} (z : phase m) : phase m :=
  (z.1, (speedScale z.2)⁻¹ • z.2)

private noncomputable def averageMode {m : ℕ} (a : ℝ) (q : Config m) :=
  (∑ i : Fin m, Real.sin (a * q (i, 0))) / (m : ℝ)

private noncomputable def frequency (k : ℕ) := (2 * (k : ℝ) + 1) * (Real.pi / 2)

private noncomputable def horizon (n : ℕ) := Real.log (Real.log (Real.log ((n : ℝ) + 16)))

private lemma coordMeasurable {m : ℕ} {X : Type*} [MeasurableSpace X]
    {f : X → Config m} (hf : Measurable f) (i : Fin m) :
    Measurable fun x => f x (i, 0) :=
  (EuclideanSpace.proj (i, (0 : Fin 2))).continuous.measurable.comp hf

private lemma sinIntegrable {m : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Config m}
    (hf : Measurable f) (a : ℝ) (i : Fin m) :
    Integrable (fun x => Real.sin (a * f x (i, 0))) μ :=
  (integrable_const (1 : ℝ)).mono'
    (Real.measurable_sin.comp ((coordMeasurable hf i).const_mul a)).aestronglyMeasurable
    (ae_of_all _ fun x => Real.abs_sin_le_one _)

private lemma averageIntegrable {m : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Config m}
    (hf : Measurable f) (a : ℝ) :
    Integrable (fun x => averageMode a (f x)) μ :=
  (integrable_finsetSum _ fun i _ => sinIntegrable hf a i).div_const _

private lemma fixedFinite (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    IsFiniteMeasure (initialLaw m R ε 1) := by
  unfold initialLaw
  dsimp only
  haveI := normalize_isFiniteMeasure (volume.restrict {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε})
  haveI := normalize_isFiniteMeasure ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict
    (Metric.sphere (0 : Config m) (Real.sqrt (2 * 1 * m))))
  infer_instance

private lemma canonicalFinite (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    IsFiniteMeasure (canonical m R ε) := by
  unfold canonical
  haveI := normalize_isFiniteMeasure (volume.restrict {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε})
  infer_instance

private lemma average_eq_tagged {n : ℕ} {R : Fin 2 → ℝ} {ε T a : ℝ}
    {Φ : phase (n + 2) → Config (n + 2)} (hm : Measurable Φ)
    (hΦ : ∀ᵐ z ∂(initialLaw (n + 2) R ε 1),
      ∀ y, Reaches R ε T z.1 z.2 y ↔ y = Φ z) :
    (∫ z, averageMode a (Φ z) ∂(initialLaw (n + 2) R ε 1)) =
      ∫ z, Real.sin (a * Φ z (0, 0)) ∂(initialLaw (n + 2) R ε 1) := by
  let μ := initialLaw (n + 2) R ε 1
  haveI : IsFiniteMeasure μ := fixedFinite _ _ _
  have hex : ∀ i : Fin (n + 2), (∫ z, Real.sin (a * Φ z (i, 0)) ∂μ) =
      ∫ z, Real.sin (a * Φ z (0, 0)) ∂μ := by
    intro i
    let π := Equiv.swap i (0 : Fin (n + 2))
    let e₀ := (permConfig π).toHomeomorph.toMeasurableEquiv
    let e := e₀.prodCongr e₀
    have hmp : MeasurePreserving e μ μ := measurePreserving_perm R ε 1 π
    rw [← hmp.integral_comp' (g := fun z => Real.sin (a * Φ z (i, 0)))]
    refine integral_congr_ae ?_
    filter_upwards [hΦ, hmp.quasiMeasurePreserving.ae hΦ] with z hz hez
    have hp : permConfig π (Φ z) = Φ (e z) :=
      (hez _).mp (reaches_perm π ((hz _).mpr rfl))
    change Real.sin (a * Φ (e z) (i, 0)) = _
    rw [← hp, permConfig_apply]
    simp [π]
  change (∫ z, (∑ i : Fin (n + 2), Real.sin (a * Φ z (i, 0))) /
    ((n + 2 : ℕ) : ℝ) ∂μ) = _
  rw [integral_div, integral_finsetSum _ (fun i _ => sinIntegrable hm a i)]
  simp only [hex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply mul_div_cancel_left₀
  positivity

private lemma average_lipschitz {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (x y : Config m) :
    |averageMode a x - averageMode a y| ≤ a * ‖x - y‖ / Real.sqrt (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm'
  have hsum : ∑ i : Fin m, |(x - y) (i, 0)| ≤ Real.sqrt (m : ℝ) * ‖x - y‖ := by
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1 : ℝ))
      (fun i => |(x - y) (i, 0)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hsqrt.le)
    have hsq : ∑ i : Fin m, ((x - y) (i, 0)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Finset.single_le_sum (f := fun d : Fin 2 => ‖(x - y) (i, d)‖ ^ 2)
          (fun d _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2)))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  calc
    |averageMode a x - averageMode a y| =
        |∑ i : Fin m, (Real.sin (a * x (i, 0)) - Real.sin (a * y (i, 0)))| / (m : ℝ) := by
      unfold averageMode
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hm'.le]
    _ ≤ (∑ i : Fin m, a * |(x - y) (i, 0)|) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hm'.le
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ha, PiLp.sub_apply]
    _ ≤ a * (Real.sqrt (m : ℝ) * ‖x - y‖) / (m : ℝ) := by
      rw [← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha) hm'.le
    _ = a * ‖x - y‖ / Real.sqrt (m : ℝ) := by
      field_simp
      rw [Real.sq_sqrt hm'.le]
      ring

private lemma trajectory_distance {m : ℕ} {R : Fin 2 → ℝ} {ε S T : ℝ}
    {q p x v : Config m} (hS : 0 < S) (hT : 0 < T)
    (hq : Reaches R ε S x v q) (hp : Reaches R ε T x v p) :
    ‖q - p‖ ≤ |S - T| * ‖v‖ := by
  rcases le_total T S with h | h
  · obtain ⟨y, hy, hd⟩ := reaches_earlier hq hT h
    simpa only [reaches_unique hy hp, abs_of_nonneg (sub_nonneg.mpr h)] using hd
  · obtain ⟨y, hy, hd⟩ := reaches_earlier hp hS h
    simpa only [reaches_unique hy hq, abs_sub_comm S T, abs_of_nonneg (sub_nonneg.mpr h),
      norm_sub_rev p q] using hd

private lemma time_rate (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → horizon n / Real.sqrt ((n + 2 : ℕ) : ℝ) ≤ δ := by
  have h := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))) (show 0 < δ / 3 by positivity)
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 16) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + 16 by linarith)
      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcast.eventually h)
  refine ⟨N, fun n hn => ?_⟩
  have hlog : 1 < Real.log ((n : ℝ) + 16) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    have he := Real.exp_one_lt_d9
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog2 : 0 ≤ Real.log (Real.log ((n : ℝ) + 16)) := Real.log_nonneg hlog.le
  have hupper : horizon n ≤ Real.log ((n : ℝ) + 16) :=
    (Real.log_le_self hlog2).trans (Real.log_le_self (by linarith))
  have hh := hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith : 0 ≤ Real.log ((n : ℝ) + 16))] at hh
  have hrad : Real.sqrt ((n : ℝ) + 16) ≤ 3 * Real.sqrt ((n + 2 : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    push_cast
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 2 by positivity)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  exact hupper.trans (hh.trans ((mul_le_mul_of_nonneg_left hrad (by positivity)).trans_eq (by ring)))

private lemma compare_ensembles {m : ℕ} {R : Fin 2 → ℝ} {ε T a C : ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 ≤ a) (hmap : (canonical m R ε).map toFixedEnergy = initialLaw m R ε 1)
    (he : Integrable (fun z : phase m => |speedScale z.2 - 1|) (canonical m R ε) ∧
      (∫ z : phase m, |speedScale z.2 - 1| ∂(canonical m R ε)) ≤ C / Real.sqrt (m : ℝ))
    {Φ Ψ : phase m → Config m} (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦ : ∀ᵐ z ∂(initialLaw m R ε 1), Reaches R ε T z.1 z.2 (Φ z))
    (hΨ : ∀ᵐ z ∂(canonical m R ε), Reaches R ε T z.1 z.2 (Ψ z)) :
    |(∫ z, averageMode a (Φ z) ∂(initialLaw m R ε 1)) -
        ∫ z, averageMode a (Ψ z) ∂(canonical m R ε)| ≤
      (a * Real.sqrt 2 * C) * (T / Real.sqrt (m : ℝ)) := by
  let μ := canonical m R ε
  let ν := initialLaw m R ε 1
  haveI : IsFiniteMeasure μ := canonicalFinite _ _ _
  have hmeas : Measurable (toFixedEnergy (m := m)) := by
    unfold toFixedEnergy speedScale
    fun_prop
  have hpres : MeasurePreserving toFixedEnergy μ ν := ⟨hmeas, hmap⟩
  have hp : ∀ᵐ z ∂μ,
      ‖averageMode a (Φ (toFixedEnergy z)) - averageMode a (Ψ z)‖ ≤
        (a * Real.sqrt 2 * T) * |speedScale z.2 - 1| := by
    filter_upwards [hpres.quasiMeasurePreserving.ae hΦ, hΨ,
      hpres.quasiMeasurePreserving.ae (ae_speed m R ε)] with z hzΦ hzΨ hzSpeed
    let s := speedScale z.2
    let w := (toFixedEnergy z).2
    have hw : ‖w‖ = Real.sqrt (2 * (m : ℝ)) := by
      rw [← hzSpeed, Real.sqrt_sq (norm_nonneg _)]
    have hwpos : 0 < ‖w‖ := by rw [hw]; positivity
    have hs : 0 < s := by
      have hn : ‖z.2‖ ≠ 0 := by
        intro h
        have : w = 0 := by simp [w, toFixedEnergy, speedScale, h]
        simp [this] at hwpos
      exact div_pos (lt_of_le_of_ne (norm_nonneg _) hn.symm) (by positivity)
    have hΦ' : Reaches R ε T z.1 w (Φ (toFixedEnergy z)) := hzΦ
    have hΨ' : Reaches R ε (s * T) z.1 w (Ψ z) := by
      have ht := (reaches_scale_iff (lam := 1) (mu := s⁻¹) zero_lt_one (inv_pos.mpr hs)).mpr hzΨ
      simpa [w, s, toFixedEnergy, div_eq_mul_inv] using ht
    have hd := trajectory_distance hT (mul_pos hs hT) hΦ' hΨ'
    have hy : |T - s * T| = T * |s - 1| := by
      rw [abs_sub_comm, show s * T - T = (s - 1) * T by ring,
        abs_mul, abs_of_pos hT, mul_comm]
    rw [hy, hw, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hd
    rw [Real.norm_eq_abs]
    refine (average_lipschitz ha hm _ _).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha) (by positivity)).trans_eq ?_
    field_simp
    ring
  haveI : IsFiniteMeasure ν := fixedFinite _ _ _
  have hΦi := averageIntegrable (μ := ν) hΦm a
  have hΦmap : (∫ z, averageMode a (Φ z) ∂ν) =
      ∫ z, averageMode a (Φ (toFixedEnergy z)) ∂μ := by
    rw [← hpres.map_eq]
    exact integral_map hmeas.aemeasurable (hpres.map_eq.symm ▸ hΦi.aestronglyMeasurable)
  change |(∫ z, averageMode a (Φ z) ∂ν) - ∫ z, averageMode a (Ψ z) ∂μ| ≤ _
  rw [hΦmap]
  have hcomp : Integrable (fun z : phase m => averageMode a (Φ (toFixedEnergy z))) μ :=
    averageIntegrable (hΦm.comp hmeas) a
  have hΨi : Integrable (fun z : phase m => averageMode a (Ψ z)) μ := averageIntegrable hΨm a
  rw [← integral_sub hcomp hΨi,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (he.1.const_mul _) hp).trans ?_
  rw [integral_const_mul]
  calc
    _ ≤ (a * Real.sqrt 2 * T) * (C / Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_left he.2 (by positivity)
    _ = _ := by ring

/-- The measurable nonsingular flow on the fixed energy shell. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → 0 < T →
      ∃ Φ : phase (n + 2) → Config (n + 2), Measurable Φ ∧
        ∀ᵐ z ∂(initialLaw (n + 2) (box r) ε 1),
          ∀ y, Reaches (box r) ε T z.1 z.2 y ↔ y = Φ z

/-- The kinetic comparison for independent standard Gaussian velocities. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ N : ℕ,
      ∀ (n : ℕ) (ε T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        1 ≤ T → T ≤ horizon n → IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∃ Ψ : phase (n + 2) → Config (n + 2), Measurable Ψ ∧
          (∀ᵐ z ∂(canonical (n + 2) (box r) ε), Reaches (box r) ε T z.1 z.2 (Ψ z)) ∧
          |∫ z, averageMode (frequency k) (Ψ z) ∂(canonical (n + 2) (box r) ε) -
            kineticMode r k (F T)| ≤ η

/-- Projecting independent Gaussian velocities radially gives the fixed energy law. -/
def H3 : Prop :=
  ∀ (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ), 0 < m →
    (canonical m R ε).map toFixedEnergy = initialLaw m R ε 1

/-- The mean relative speed error for the Gaussian velocities is of order the inverse
square root of the particle count. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ), 0 < m →
    Integrable (fun z : phase m => |speedScale z.2 - 1|) (canonical m R ε) ∧
    (∫ z : phase m, |speedScale z.2 - 1| ∂(canonical m R ε)) ≤ C / Real.sqrt (m : ℝ)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 r cMin cMax hr hc hcc k η A β hη hβ
  let a := frequency k
  have ha : 0 < a := by unfold a frequency; positivity
  obtain ⟨C, hC, h4⟩ := h4
  let δ := η / 2 / (a * Real.sqrt 2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₁, hf⟩ := h1 r cMin cMax hr hc hcc
  obtain ⟨N₂, hg⟩ := h2 r cMin cMax hr hc hcc k (η / 2) A β (half_pos hη) hβ
  obtain ⟨N₃, ht⟩ := time_rate δ hδ
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro n ε T F hn hlo hhi hT hTh hF
  have hN := le_of_max_le_left hn
  have hT' : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨Φ, hΦm, hΦ⟩ := hf n ε T (le_of_max_le_left hN) hlo hhi hT'
  obtain ⟨Ψ, hΨm, hΨ, hmode⟩ := hg n ε T F (le_of_max_le_right hN) hlo hhi hT hTh hF
  have hΦr : ∀ᵐ z ∂(initialLaw (n + 2) (box r) ε 1), Reaches (box r) ε T z.1 z.2 (Φ z) :=
    hΦ.mono fun z hz => (hz (Φ z)).mpr rfl
  have hcmp :=
    compare_ensembles (by omega : 0 < n + 2) hT' ha.le (h3 _ _ _ (by omega)) (h4 _ _ _ (by omega)) hΦm hΨm hΦr hΨ
  rw [average_eq_tagged hΦm hΦ] at hcmp
  have hsmall : T / Real.sqrt ((n + 2 : ℕ) : ℝ) ≤ δ :=
    (div_le_div_of_nonneg_right hTh (by positivity)).trans (ht n (le_of_max_le_right hn))
  have hprod : a * Real.sqrt 2 * C * δ = η / 2 := by
    dsimp only [δ]
    field_simp
  have hbound := hcmp.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq hprod)
  refine ⟨Φ, hΦm, hΦ, ?_⟩
  have hangle : ∀ x : ℝ, (2 * (k : ℝ) + 1) * (Real.pi / 2 * x) = a * x := by
    intro x
    unfold a frequency
    ring
  simp only [hangle]
  change |(∫ z, Real.sin (a * Φ z (0, 0)) ∂(initialLaw (n + 2) (box r) ε 1)) -
    kineticMode r k (F T)| ≤ η
  exact (abs_sub_le ..).trans (by linarith)

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
