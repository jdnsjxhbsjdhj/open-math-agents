import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Time regularity and an explicit kinetic horizon for the mode decay in mo-463063

Credit: @bigdegenenergy

The target asks that each odd Neumann mode of one tagged particle is small at EVERY time
`T ≥ T₀`, uniformly in the particle count. We prove in Lean that the mode average is
Lipschitz in time, with a constant that does not depend on the particle count:
- the total speed is conserved, so the configuration moves at speed `sqrt (2 n)`;
- the initial law and the flow are exchangeable, so one tagged particle has mean square
  displacement at most `2 (t - T) ^ 2`.
So it is enough to find one good time in each window `[T, T + δ]`. We split the windows at
the explicit scale `horizon n = log log log (n + 16)`:
- `H1`: windows that start in `[T₀, horizon n]` (the range of a long-time kinetic limit);
- `H2`: windows that start after `horizon n` (beyond the kinetic range).

Both hypotheses stay open. `H2` still needs a mixing input for many disks at fixed `n`.
The scale is explicit on purpose: a statement for every scale that tends to infinity would
be equivalent to the target.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- The explicit time scale that separates the kinetic range from later times. -/
private noncomputable def horizon (n : ℕ) : ℝ := Real.log (Real.log (Real.log ((n : ℝ) + 16)))

/-- A good time for a mode: the flow exists almost surely and the mode average is small. -/
private def GoodTime (r : ℝ) (k n : ℕ) (ε η t : ℝ) : Prop :=
  ∃ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2), Measurable Φ ∧
    (∀ᵐ z ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
      ∀ y, Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε t z.1 z.2 y ↔ y = Φ z) ∧
    |∫ z, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * Φ z (0, 0)))
      ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1)| ≤ η

/-- Kinetic range: each short window that starts in `[T₀, horizon n]` has a good time. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η δ : ℝ), 0 < η → 0 < δ → ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        T₀ ≤ T → T ≤ horizon n → ∃ t ∈ Icc T (T + δ), GoodTime r k n ε η t

/-- Later times: each short window that starts after `horizon n` has a good time. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η δ : ℝ), 0 < η → 0 < δ → ∃ N : ℕ,
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        horizon n < T → ∃ t ∈ Icc T (T + δ), GoodTime r k n ε η t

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

private lemma normalized_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (μ univ)⁻¹ * μ univ ≤ 1 := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ univ) ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

private lemma initial_mass_le_one (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    initialLaw m R ε 1 univ ≤ 1 := by
  unfold initialLaw
  rw [← Set.univ_prod_univ]
  refine (Measure.prod_prod_le _ _).trans ?_
  exact (mul_le_mul' (normalized_mass _) (normalized_mass _)).trans_eq (one_mul _)

private lemma reaches_box {m : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y : Config m}
    (h : Reaches R ε T x v y) (i : Fin m) (d : Fin 2) : |y (i, d)| ≤ R d - ε := by
  obtain ⟨k, t, q, w, hmono, -, -, -, hqy, -, hseg, -⟩ := h
  obtain ⟨hstep, hadm⟩ := hseg (Fin.last k)
  have hle : t (Fin.last k).castSucc ≤ t (Fin.last k).succ :=
    (hmono (Fin.castSucc_lt_succ)).le
  have ha := hadm (t (Fin.last k).succ) ⟨hle, le_rfl⟩
  rw [← hstep, Fin.succ_last, hqy] at ha
  exact ha.1 i d

end Helpers

section Dynamics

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

end Dynamics

section Regularity

private lemma initialLaw_isFinite (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    IsFiniteMeasure (initialLaw m R ε 1) :=
  ⟨(initial_mass_le_one m R ε).trans_lt ENNReal.one_lt_top⟩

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

private lemma coord_measurable {m : ℕ} {Φ : Config m × Config m → Config m}
    (hΦ : Measurable Φ) (i : Fin m) (d : Fin 2) : Measurable fun z => Φ z (i, d) :=
  (EuclideanSpace.proj (i, d)).continuous.measurable.comp hΦ

/-- Exchangeability of the displacement between two times. -/
private lemma displacement_exchange {m : ℕ} {R : Fin 2 → ℝ} {ε T t : ℝ}
    {Φ Ψ : Config m × Config m → Config m}
    (hΦ : ∀ᵐ z ∂(initialLaw m R ε 1), ∀ y, Reaches R ε T z.1 z.2 y ↔ y = Φ z)
    (hΨ : ∀ᵐ z ∂(initialLaw m R ε 1), ∀ y, Reaches R ε t z.1 z.2 y ↔ y = Ψ z)
    (i j : Fin m) :
    ∫ z, (Ψ z (i, 0) - Φ z (i, 0)) ^ 2 ∂(initialLaw m R ε 1) =
      ∫ z, (Ψ z (j, 0) - Φ z (j, 0)) ^ 2 ∂(initialLaw m R ε 1) := by
  let π : Equiv.Perm (Fin m) := Equiv.swap i j
  let e₀ : Config m ≃ᵐ Config m := (permConfig π).toHomeomorph.toMeasurableEquiv
  let e : Config m × Config m ≃ᵐ Config m × Config m := e₀.prodCongr e₀
  have hmp : MeasurePreserving e (initialLaw m R ε 1) (initialLaw m R ε 1) :=
    measurePreserving_perm R ε 1 π
  have key : ∀ (s : ℝ) (F : Config m × Config m → Config m),
      (∀ᵐ z ∂(initialLaw m R ε 1), ∀ y, Reaches R ε s z.1 z.2 y ↔ y = F z) →
      ∀ᵐ z ∂(initialLaw m R ε 1), F (e z) (i, 0) = F z (j, 0) := by
    intro s F hF
    filter_upwards [hF, hmp.quasiMeasurePreserving.ae hF] with z h1 h2
    have h3 := reaches_perm π ((h1 _).mpr rfl)
    have h4 : permConfig π (F z) = F (e z) := (h2 _).mp h3
    rw [← h4, permConfig_apply]
    simp [π]
  rw [← hmp.integral_comp' (g := fun z => (Ψ z (i, 0) - Φ z (i, 0)) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [key T Φ hΦ, key t Ψ hΨ] with z h1 h2
  simp only [h1, h2]

/-- The mean square displacement of the tagged particle does not see the particle count. -/
private lemma tagged_displacement {n : ℕ} {R : Fin 2 → ℝ} {ε T t : ℝ} (hT : 0 < T) (hTt : T ≤ t)
    {Φ Ψ : Config (n + 2) × Config (n + 2) → Config (n + 2)}
    (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦ : ∀ᵐ z ∂(initialLaw (n + 2) R ε 1), ∀ y, Reaches R ε T z.1 z.2 y ↔ y = Φ z)
    (hΨ : ∀ᵐ z ∂(initialLaw (n + 2) R ε 1), ∀ y, Reaches R ε t z.1 z.2 y ↔ y = Ψ z) :
    Integrable (fun z => (Ψ z (0, 0) - Φ z (0, 0)) ^ 2) (initialLaw (n + 2) R ε 1) ∧
    ∫ z, (Ψ z (0, 0) - Φ z (0, 0)) ^ 2 ∂(initialLaw (n + 2) R ε 1) ≤ 2 * (t - T) ^ 2 := by
  set μ := initialLaw (n + 2) R ε 1 with hμ
  haveI : IsFiniteMeasure μ := initialLaw_isFinite _ _ _
  have hreal : μ.real univ ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (initial_mass_le_one (n + 2) R ε)
  set B : ℝ := (t - T) ^ 2 * (2 * ((n + 2 : ℕ) : ℝ)) with hB
  have hsum : ∀ᵐ z ∂μ, ∑ i : Fin (n + 2), (Ψ z (i, 0) - Φ z (i, 0)) ^ 2 ≤ B := by
    filter_upwards [hΦ, hΨ, ae_speed (n + 2) R ε] with z h1 h2 h3
    obtain ⟨p, hp, hd⟩ := reaches_earlier ((h2 _).mpr rfl) hT hTt
    rw [(h1 p).mp hp] at hd
    have h4 : ‖Ψ z - Φ z‖ ^ 2 ≤ B := by
      rw [hB, ← h3, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    refine le_trans ?_ h4
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := Finset.single_le_sum (f := fun d : Fin 2 => ‖(Ψ z - Φ z) (i, d)‖ ^ 2)
      (fun d _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    refine le_trans (le_of_eq ?_) h5
    simp [Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : Fin (n + 2), Integrable (fun z => (Ψ z (i, 0) - Φ z (i, 0)) ^ 2) μ := by
    intro i
    refine (integrable_const B).mono' (((coord_measurable hΨm i 0).sub
      (coord_measurable hΦm i 0)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsum] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun i : Fin (n + 2) => (Ψ z (i, 0) - Φ z (i, 0)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
  refine ⟨hint 0, ?_⟩
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∫ z, ∑ i : Fin (n + 2), (Ψ z (i, 0) - Φ z (i, 0)) ^ 2 ∂μ ≤ B := by
    refine (integral_mono_ae (integrable_finsetSum _ fun i _ => hint i)
      (integrable_const B) hsum).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hB0 hreal
  rw [integral_finsetSum _ fun i _ => hint i,
    Finset.sum_congr rfl fun i _ => displacement_exchange hΦ hΨ i 0, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hpos
  rw [hB]; ring

/-- The average of a sine mode is Lipschitz in time, uniformly in the particle count. -/
private lemma mode_time_lipschitz {n : ℕ} {R : Fin 2 → ℝ} {ε T t δ a : ℝ} (hT : 0 < T)
    (hTt : T ≤ t) (hδ : 0 < δ) (htδ : t ≤ T + δ) (ha : 0 ≤ a)
    {Φ Ψ : Config (n + 2) × Config (n + 2) → Config (n + 2)}
    (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦ : ∀ᵐ z ∂(initialLaw (n + 2) R ε 1), ∀ y, Reaches R ε T z.1 z.2 y ↔ y = Φ z)
    (hΨ : ∀ᵐ z ∂(initialLaw (n + 2) R ε 1), ∀ y, Reaches R ε t z.1 z.2 y ↔ y = Ψ z) :
    |∫ z, Real.sin (a * Φ z (0, 0)) ∂(initialLaw (n + 2) R ε 1)| ≤
      |∫ z, Real.sin (a * Ψ z (0, 0)) ∂(initialLaw (n + 2) R ε 1)| + 2 * a * δ := by
  obtain ⟨hint, hle⟩ := tagged_displacement hT hTt hΦm hΨm hΦ hΨ
  set μ := initialLaw (n + 2) R ε 1 with hμ
  haveI : IsFiniteMeasure μ := initialLaw_isFinite _ _ _
  have hreal : μ.real univ ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (initial_mass_le_one (n + 2) R ε)
  have hsin : ∀ F : Config (n + 2) × Config (n + 2) → Config (n + 2), Measurable F →
      Integrable (fun z => Real.sin (a * F z (0, 0))) μ := by
    intro F hF
    refine (integrable_const (1 : ℝ)).mono' (Real.measurable_sin.comp
      ((coord_measurable hF 0 0).const_mul a)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact Real.abs_sin_le_one _
  have hpt : ∀ z, ‖Real.sin (a * Φ z (0, 0)) - Real.sin (a * Ψ z (0, 0))‖ ≤
      a * ((Ψ z (0, 0) - Φ z (0, 0)) ^ 2 / (2 * δ) + δ / 2) := by
    intro z
    have h1 : |Real.sin (a * Φ z (0, 0)) - Real.sin (a * Ψ z (0, 0))| ≤
        |a * Φ z (0, 0) - a * Ψ z (0, 0)| := Real.abs_sin_sub_sin_le _ _
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left ?_ ha
    rw [abs_sub_comm]
    set D := Ψ z (0, 0) - Φ z (0, 0)
    have h2 : D ^ 2 / (2 * δ) + δ / 2 - |D| = (|D| - δ) ^ 2 / (2 * δ) := by
      rw [← sq_abs D]; field_simp; ring
    have h3 : 0 ≤ (|D| - δ) ^ 2 / (2 * δ) := by positivity
    linarith
  have hbd : |∫ z, Real.sin (a * Φ z (0, 0)) ∂μ - ∫ z, Real.sin (a * Ψ z (0, 0)) ∂μ| ≤
      2 * a * δ := by
    rw [← integral_sub (hsin Φ hΦm) (hsin Ψ hΨm), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((hint.div_const (2 * δ)).add (integrable_const (δ / 2))).const_mul a)
      (ae_of_all _ hpt)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hint.div_const _) (integrable_const _),
      integral_div, integral_const, smul_eq_mul]
    have h4 : (∫ z, (Ψ z (0, 0) - Φ z (0, 0)) ^ 2 ∂μ) / (2 * δ) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have : (t - T) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hTt) (by linarith) 2
      nlinarith
    have h5 : μ.real univ * (δ / 2) ≤ δ / 2 := mul_le_of_le_one_left (by positivity) hreal
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h4 h5) ha, mul_nonneg ha hδ.le]
  have h6 := abs_sub_abs_le_abs_sub (∫ z, Real.sin (a * Φ z (0, 0)) ∂μ)
    (∫ z, Real.sin (a * Ψ z (0, 0)) ∂μ)
  linarith

end Regularity

theorem main : H1 → H2 → OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r cMin cMax hr hc hcc k η hη
  set a : ℝ := (2 * (k : ℝ) + 1) * (Real.pi / 2) with ha
  have ha0 : 0 < a := by positivity
  set δ : ℝ := η / (4 * a) with hδ
  have hδ0 : 0 < δ := by positivity
  have haδ : 2 * a * δ = η / 2 := by rw [hδ]; field_simp; norm_num
  obtain ⟨N₁, T₀, hT₀, g₁⟩ := h1 r cMin cMax hr hc hcc k (η / 2) δ (half_pos hη) hδ0
  obtain ⟨N₂, g₂⟩ := h2 r cMin cMax hr hc hcc k (η / 2) δ (half_pos hη) hδ0
  refine ⟨max N₁ N₂, T₀, hT₀, ?_⟩
  intro n ε T hn hlo hhi hT Φ hΦm hΦ
  have hgood : ∃ t ∈ Icc T (T + δ), GoodTime r k n ε (η / 2) t := by
    rcases le_or_gt T (horizon n) with h | h
    · exact g₁ n ε T (le_of_max_le_left hn) hlo hhi hT h
    · exact g₂ n ε T (le_of_max_le_right hn) hlo hhi h
  obtain ⟨t, ht, Ψ, hΨm, hΨ, hsmall⟩ := hgood
  have hL := mode_time_lipschitz (hT₀.trans_le hT) ht.1 hδ0 ht.2 ha0.le hΦm hΨm hΦ hΨ
  have e : ∀ x : ℝ, (2 * (k : ℝ) + 1) * (Real.pi / 2 * x) = a * x := fun x => by
    rw [ha]; ring
  simp only [e] at hsmall ⊢
  linarith

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1
