import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H3

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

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

/-- The law of the side of a tagged particle does not depend on the tag. -/
private lemma tagged_eq {n : ℕ} (R : Fin 2 → ℝ) (ε K T : ℝ) (P : ℝ → Prop) (i j : Fin n) :
    initialLaw n R ε K {z | ∃ y : Config n, Reaches R ε T z.1 z.2 y ∧ P (y (i, 0))} =
      initialLaw n R ε K {z | ∃ y : Config n, Reaches R ε T z.1 z.2 y ∧ P (y (j, 0))} := by
  let π : Equiv.Perm (Fin n) := Equiv.swap i j
  let e₀ : Config n ≃ᵐ Config n := (permConfig π).toHomeomorph.toMeasurableEquiv
  let e : Config n × Config n ≃ᵐ Config n × Config n := e₀.prodCongr e₀
  have hmp : (initialLaw n R ε K).map e = initialLaw n R ε K :=
    (measurePreserving_perm R ε K π).map_eq
  have hpre : e ⁻¹' {z | ∃ y : Config n, Reaches R ε T z.1 z.2 y ∧ P (y (i, 0))} =
      {z | ∃ y : Config n, Reaches R ε T z.1 z.2 y ∧ P (y (j, 0))} := by
    ext ⟨x, v⟩
    change (∃ y : Config n, Reaches R ε T (permConfig π x) (permConfig π v) y ∧ P (y (i, 0))) ↔
      ∃ y : Config n, Reaches R ε T x v y ∧ P (y (j, 0))
    have hinv : ∀ a : Config n, permConfig π (permConfig π a) = a := by
      intro a
      ext ⟨k, d⟩
      simp [permConfig_apply, π]
    constructor
    · rintro ⟨y, hy, hP⟩
      refine ⟨permConfig π y, ?_, ?_⟩
      · simpa only [hinv] using reaches_perm π hy
      · simpa [permConfig_apply, π] using hP
    · rintro ⟨y, hy, hP⟩
      refine ⟨permConfig π y, reaches_perm π hy, ?_⟩
      simpa [permConfig_apply, π] using hP
  conv_lhs => rw [← hmp]
  rw [MeasurableEquiv.map_apply, hpre]

theorem strip_labels (m : ℕ) (R : Fin 2 → ℝ) (ε T a : ℝ) (i j : Fin m) :
    initialLaw m R ε 1 {z | ∃ y, Reaches R ε T z.1 z.2 y ∧ |y (i, 0)| ≤ a} =
      initialLaw m R ε 1 {z | ∃ y, Reaches R ε T z.1 z.2 y ∧ |y (j, 0)| ≤ a} :=
  tagged_eq R ε 1 T (fun x => |x| ≤ a) i j

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1.H3 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H3.strip_labels
