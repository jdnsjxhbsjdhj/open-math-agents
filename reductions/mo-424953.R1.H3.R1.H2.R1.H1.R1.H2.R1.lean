import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Geometric realization of a finite 2-dimensional simplicial complex. -/
private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Affine map determined by vertex positions `p : Fin m → E2`. -/
private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

/-- A vertex whose link in `S` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- The 1-skeleton simple graph of a finite 2-dimensional simplicial complex. -/
private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- A combinatorial triangulation of the 2-sphere: every face is a triangle, every vertex
link is a simple cycle of length at least 3, the 1-skeleton is connected, and Euler
characteristic equals 2 (`F + 4 = 2 * V` since `3 * F = 2 * E`). -/
private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

/-- The standard closed right triangle in `ℝ²` with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
private abbrev stdTriangle : Set E2 :=
  {q : E2 | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

/-- Planar triangulation completion: every topological embedding of a nonempty finite
simplicial 2-complex with no unused vertices into `ℝ²` extends to a topological embedding
of a combinatorial triangulation of a triangle (a 2-sphere triangulation minus one face). -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (g : GeomReal m T → E2),
    T.Nonempty →
    (∀ t ∈ T, t.card = 3) →
    (∀ v : Fin m, ∃ t ∈ T, v ∈ t) →
    Topology.IsEmbedding g →
    ∃ (m' : ℕ) (hm : m ≤ m') (T' : Finset (Finset (Fin m')))
      (outer : Finset (Fin m')) (g' : GeomReal m' T' → E2),
      outer.card = 3 ∧
      outer ∉ T' ∧
      IsSphereTriangulation m' (insert outer T') ∧
      (∀ t ∈ T, t.image (Fin.castLE hm) ∈ T') ∧
      Topology.IsEmbedding g' ∧
      ∀ (x : GeomReal m T) (x' : GeomReal m' T'),
        (∀ v : Fin m, x'.1 (Fin.castLE hm v) = x.1 v) →
        (∀ v : Fin m', ¬ v.val < m → x'.1 v = 0) →
        g' x' = g x

/-- Straight-line realization (Fary / Tutte): every combinatorial triangulation of a triangle
admits an injective affine realization filling `stdTriangle`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (outer : Finset (Fin m)),
    outer.card = 3 →
    outer ∉ T →
    IsSphereTriangulation m (insert outer T) →
    ∃ p : Fin m → E2,
      Function.Injective (affineMap (T := T) p) ∧
      Set.range (affineMap (T := T) p) = stdTriangle

/-- Two-dimensional closed-disk Schoenflies theorem: every topological embedding of the
closed unit disk into `ℝ²` extends to a global homeomorphism of `ℝ²`. -/
def H3 : Prop :=
  ∀ φ : Metric.closedBall (0 : E2) 1 → E2,
    Topology.IsEmbedding φ →
    ∃ H : E2 ≃ₜ E2, ∀ z : Metric.closedBall (0 : E2) 1, H z.1 = φ z

section

private lemma isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  exact isCompact_iff_compactSpace.mp
    ((isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub)

private lemma continuous_affineMap {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    Continuous (affineMap (T := T) p) :=
  continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

/-- Centroid `(1/3, 1/3)` of `stdTriangle`. -/
private noncomputable def triCenter : E2 :=
  WithLp.toLp 2 ![((1 : ℝ) / 3), ((1 : ℝ) / 3)]

/-- Minkowski gauge of `stdTriangle - triCenter`. -/
private def triGauge (v : E2) : ℝ :=
  max (-3 * v 0) (max (-3 * v 1) (3 * (v 0 + v 1)))

private lemma continuous_triGauge : Continuous triGauge := by
  unfold triGauge
  have h0 : Continuous (fun v : E2 => v 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun v : E2 => v 1) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact (continuous_const.mul h0).max
    ((continuous_const.mul h1).max (continuous_const.mul (h0.add h1)))

private lemma triGauge_smul {t : ℝ} (ht : 0 ≤ t) (v : E2) :
    triGauge (t • v) = t * triGauge v := by
  unfold triGauge
  have hv0 : (t • v) 0 = t * v 0 := rfl
  have hv1 : (t • v) 1 = t * v 1 := rfl
  rw [hv0, hv1]
  rw [show -3 * (t * v 0) = t * (-3 * v 0) by ring,
      show -3 * (t * v 1) = t * (-3 * v 1) by ring,
      show 3 * (t * v 0 + t * v 1) = t * (3 * (v 0 + v 1)) by ring]
  rw [← mul_max_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_le_triGauge (v : E2) : ‖v‖ ≤ triGauge v := by
  have h0 : -3 * v 0 ≤ triGauge v := le_max_left _ _
  have h1 : -3 * v 1 ≤ triGauge v := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : 3 * (v 0 + v 1) ≤ triGauge v := le_trans (le_max_right _ _) (le_max_right _ _)
  have hgn : 0 ≤ triGauge v := by linarith
  have hv0_hi : 3 * v 0 ≤ 2 * triGauge v := by linarith
  have hv1_hi : 3 * v 1 ≤ 2 * triGauge v := by linarith
  have hsq0 : (3 * v 0) ^ 2 ≤ (2 * triGauge v) ^ 2 := by nlinarith
  have hsq1 : (3 * v 1) ^ 2 ≤ (2 * triGauge v) ^ 2 := by nlinarith
  have hnsq : ‖v‖ ^ 2 ≤ (triGauge v) ^ 2 := by
    rw [norm_sq_E2]
    nlinarith
  have hnn : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith

private lemma triGauge_le_six_norm (v : E2) : triGauge v ≤ 6 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have h1 : |v 1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  unfold triGauge
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private lemma triGauge_pos {v : E2} (hv : v ≠ 0) : 0 < triGauge v :=
  lt_of_lt_of_le (norm_pos_iff.mpr hv) (norm_le_triGauge v)

private lemma mem_stdTriangle_iff_triGauge (v : E2) :
    v + triCenter ∈ stdTriangle ↔ triGauge v ≤ 1 := by
  have hc0 : triCenter 0 = 1 / 3 := rfl
  have hc1 : triCenter 1 = 1 / 3 := rfl
  have ha0 : (v + triCenter) 0 = v 0 + 1 / 3 := by
    change v 0 + triCenter 0 = v 0 + 1 / 3; rw [hc0]
  have ha1 : (v + triCenter) 1 = v 1 + 1 / 3 := by
    change v 1 + triCenter 1 = v 1 + 1 / 3; rw [hc1]
  simp only [stdTriangle, mem_ofPred_eq, ha0, ha1, triGauge, max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Radial homeomorphism mapping the closed unit ball onto `stdTriangle - triCenter`. -/
private noncomputable def radialToTriFun (v : E2) : E2 :=
  if v = 0 then 0 else (‖v‖ / triGauge v) • v

private noncomputable def radialFromTriFun (w : E2) : E2 :=
  if w = 0 then 0 else (triGauge w / ‖w‖) • w

private lemma radialToTriFun_norm_le (v : E2) : ‖radialToTriFun v‖ ≤ ‖v‖ := by
  unfold radialToTriFun
  split_ifs with hv
  · simp [hv]
  · have hg : 0 < triGauge v := triGauge_pos hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hn.le hg.le)]
    have hle : ‖v‖ / triGauge v ≤ 1 := (div_le_one hg).mpr (norm_le_triGauge v)
    nlinarith

private lemma radialFromTriFun_norm_le (w : E2) : ‖radialFromTriFun w‖ ≤ 6 * ‖w‖ := by
  unfold radialFromTriFun
  split_ifs with hw
  · simp [hw]
  · have hg : 0 < triGauge w := triGauge_pos hw
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hg.le hn.le)]
    rw [div_mul_cancel₀ _ hn.ne']
    exact triGauge_le_six_norm w

private lemma radial_left_inv (v : E2) : radialFromTriFun (radialToTriFun v) = v := by
  by_cases hv : v = 0
  · simp [radialToTriFun, radialFromTriFun, hv]
  · have hg : 0 < triGauge v := triGauge_pos hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set t : ℝ := ‖v‖ / triGauge v
    have ht : 0 < t := div_pos hn hg
    have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
    have h1 : radialToTriFun v = t • v := if_neg hv
    rw [h1, radialFromTriFun, if_neg htv]
    rw [triGauge_smul ht.le v, norm_smul, Real.norm_of_nonneg ht.le]
    have hgt : t * triGauge v = ‖v‖ := div_mul_cancel₀ _ hg.ne'
    rw [hgt, smul_smul]
    have hcoeff : ‖v‖ / (t * ‖v‖) * t = 1 := by
      field_simp [ht.ne', hn.ne']
    rw [hcoeff, one_smul]

private lemma radial_right_inv (w : E2) : radialToTriFun (radialFromTriFun w) = w := by
  by_cases hw : w = 0
  · simp [radialToTriFun, radialFromTriFun, hw]
  · have hg : 0 < triGauge w := triGauge_pos hw
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set t : ℝ := triGauge w / ‖w‖
    have ht : 0 < t := div_pos hg hn
    have htw : t • w ≠ 0 := smul_ne_zero ht.ne' hw
    have h1 : radialFromTriFun w = t • w := if_neg hw
    rw [h1, radialToTriFun, if_neg htw]
    rw [triGauge_smul ht.le w, norm_smul, Real.norm_of_nonneg ht.le]
    have hnt : t * ‖w‖ = triGauge w := div_mul_cancel₀ _ hn.ne'
    rw [hnt, smul_smul]
    have hcoeff : triGauge w / (t * triGauge w) * t = 1 := by
      field_simp [ht.ne', hg.ne']
    rw [hcoeff, one_smul]

private lemma continuous_radialToTriFun : Continuous radialToTriFun := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : radialToTriFun 0 = 0 := if_pos rfl
    rw [h0, dist_zero_right]
    exact lt_of_le_of_lt (radialToTriFun_norm_le x) hx
  · have hcont : ContinuousAt (fun x : E2 => (‖x‖ / triGauge x) • x) v :=
      ((continuous_norm.continuousAt.div continuous_triGauge.continuousAt
        (triGauge_pos hv).ne').smul continuousAt_id)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with x hx
    exact (if_neg hx).symm

private lemma continuous_radialFromTriFun : Continuous radialFromTriFun := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 6, by linarith, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : radialFromTriFun 0 = 0 := if_pos rfl
    rw [h0, dist_zero_right]
    have hle := radialFromTriFun_norm_le x
    linarith
  · have hcont : ContinuousAt (fun x : E2 => (triGauge x / ‖x‖) • x) w :=
      ((continuous_triGauge.continuousAt.div continuous_norm.continuousAt
        (norm_pos_iff.mpr hw).ne').smul continuousAt_id)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    exact (if_neg hx).symm

/-- Global homeomorphism of `ℝ²` sending `Metric.closedBall 0 1` onto `stdTriangle`. -/
private noncomputable def ballToTriHomeo : E2 ≃ₜ E2 :=
  ({ toFun := radialToTriFun
     invFun := radialFromTriFun
     left_inv := radial_left_inv
     right_inv := radial_right_inv
     continuous_toFun := continuous_radialToTriFun
     continuous_invFun := continuous_radialFromTriFun } : E2 ≃ₜ E2).trans
    (Homeomorph.addRight triCenter)

private lemma ballToTriHomeo_mem_iff (v : E2) :
    ballToTriHomeo v ∈ stdTriangle ↔ v ∈ Metric.closedBall (0 : E2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  change radialToTriFun v + triCenter ∈ stdTriangle ↔ ‖v‖ ≤ 1
  rw [mem_stdTriangle_iff_triGauge]
  by_cases hv : v = 0
  · subst hv
    simp [radialToTriFun, triGauge]
  · have hg : 0 < triGauge v := triGauge_pos hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [radialToTriFun, if_neg hv, triGauge_smul (div_nonneg hn.le hg.le) v,
      div_mul_cancel₀ _ hg.ne']

private noncomputable def ballToTriSubHomeo :
    Metric.closedBall (0 : E2) 1 ≃ₜ stdTriangle where
  toFun z := ⟨ballToTriHomeo z.1, (ballToTriHomeo_mem_iff z.1).mpr z.2⟩
  invFun w := ⟨ballToTriHomeo.symm w.1,
    (ballToTriHomeo_mem_iff (ballToTriHomeo.symm w.1)).mp (by simp [w.2])⟩
  left_inv z := Subtype.ext (ballToTriHomeo.symm_apply_apply z.1)
  right_inv w := Subtype.ext (ballToTriHomeo.apply_symm_apply w.1)
  continuous_toFun :=
    (ballToTriHomeo.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (ballToTriHomeo.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Lift a point of `GeomReal m₀ T₀` into `GeomReal m' T'` by zero-padding coordinates. -/
private noncomputable def padPoint {m₀ m' : ℕ} (hm : m₀ ≤ m')
    {T₀ : Finset (Finset (Fin m₀))} {T' : Finset (Finset (Fin m'))}
    (hT : ∀ t ∈ T₀, t.image (Fin.castLE hm) ∈ T')
    (x : GeomReal m₀ T₀) : GeomReal m' T' := by
  refine ⟨fun v => if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    split_ifs
    · exact x.2.1 _
    · exact le_rfl
  · have hsum : (∑ v : Fin m', if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0) =
        ∑ i : Fin m₀, x.1 i := by
      have hsub : (∑ v ∈ Finset.univ.image (Fin.castLE hm),
            if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0) =
          ∑ v : Fin m', if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        have hv' : ¬ v.val < m₀ := fun h =>
          hv (Finset.mem_image.mpr ⟨⟨v.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact dif_neg hv'
      rw [← hsub, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact dif_pos i.isLt
    rw [hsum, x.2.2.1]
  · obtain ⟨t, ht, hsupp⟩ := x.2.2.2
    refine ⟨t.image (Fin.castLE hm), hT t ht, fun v hv => ?_⟩
    dsimp only at hv
    by_cases h : v.val < m₀
    · rw [dif_pos h] at hv
      exact Finset.mem_image.mpr ⟨⟨v.val, h⟩, hsupp _ hv, Fin.ext rfl⟩
    · exact absurd (dif_neg h) hv

private lemma affineMap_padPoint {m₀ m' : ℕ} (hm : m₀ ≤ m')
    {T₀ : Finset (Finset (Fin m₀))} {T' : Finset (Finset (Fin m'))}
    (hT : ∀ t ∈ T₀, t.image (Fin.castLE hm) ∈ T')
    (p' : Fin m' → E2) (x : GeomReal m₀ T₀) :
    affineMap p' (padPoint hm hT x) = affineMap (fun i => p' (Fin.castLE hm i)) x := by
  unfold affineMap padPoint
  have hsub : (∑ v ∈ Finset.univ.image (Fin.castLE hm),
        (if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0) • p' v) =
      ∑ v : Fin m', (if h : v.val < m₀ then x.1 ⟨v.val, h⟩ else 0) • p' v := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hv' : ¬ v.val < m₀ := fun h =>
      hv (Finset.mem_image.mpr ⟨⟨v.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [dif_neg hv']
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end

theorem main : H1 → H2 → H3 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 m T g hTcard hg
  by_cases hTne : T.Nonempty
  · -- Step 1: Restrict to active vertices appearing in at least one triangle of `T`.
    let V : Finset (Fin m) := Finset.univ.filter (fun v => ∃ t ∈ T, v ∈ t)
    let m₀ : ℕ := V.card
    let eV : {v : Fin m // v ∈ V} ≃ Fin m₀ := Fintype.equivFinOfCardEq (Fintype.card_coe V)
    let ι : Fin m₀ → Fin m := fun i => (eV.symm i).1
    have hι_inj : Function.Injective ι := fun i j h => eV.symm.injective (Subtype.ext h)
    let T₀ : Finset (Finset (Fin m₀)) :=
      T.image (fun t => Finset.univ.filter (fun i : Fin m₀ => ι i ∈ t))
    have hT₀_ne : T₀.Nonempty := hTne.image _
    have hT₀_card : ∀ t₀ ∈ T₀, t₀.card = 3 := by
      intro t₀ ht₀
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht₀
      have hcard : (Finset.univ.filter (fun i : Fin m₀ => ι i ∈ t)).card = t.card := by
        refine Finset.card_bij (fun i _ => ι i) ?_ ?_ ?_
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact hι_inj h
        · intro v hv
          have hvV : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, ht, hv⟩
          refine ⟨eV ⟨v, hvV⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [ι] using hv
          · simp [ι]
      rw [hcard, hTcard t ht]
    have hT₀_used : ∀ i : Fin m₀, ∃ t₀ ∈ T₀, i ∈ t₀ := by
      intro i
      have hiV : ι i ∈ V := (eV.symm i).2
      obtain ⟨t, ht, hit⟩ := (Finset.mem_filter.mp hiV).2
      exact ⟨Finset.univ.filter (fun j : Fin m₀ => ι j ∈ t),
        Finset.mem_image_of_mem _ ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩⟩
    -- Build homeomorphism `Φ : GeomReal m₀ T₀ ≃ₜ GeomReal m T`.
    have hsum_push (x₀ : GeomReal m₀ T₀) :
        (∑ v : Fin m, if hv : v ∈ V then x₀.1 (eV ⟨v, hv⟩) else 0) = 1 := by
      have h1' : (∑ v : Fin m, if hv : v ∈ V then x₀.1 (eV ⟨v, hv⟩) else 0) =
          ∑ i : Fin m₀, x₀.1 i := by
        have hsub : (∑ v ∈ Finset.univ.image ι,
              if hv : v ∈ V then x₀.1 (eV ⟨v, hv⟩) else 0) =
            ∑ v : Fin m, if hv : v ∈ V then x₀.1 (eV ⟨v, hv⟩) else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
          have hvV : v ∉ V := fun hmem =>
            hv (Finset.mem_image.mpr ⟨eV ⟨v, hmem⟩, Finset.mem_univ _, by simp [ι]⟩)
          exact dif_neg hvV
        rw [← hsub, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiV : ι i ∈ V := (eV.symm i).2
        rw [dif_pos hiV]
        congr 1
        have : (⟨ι i, hiV⟩ : {v : Fin m // v ∈ V}) = eV.symm i := Subtype.ext rfl
        rw [this, eV.apply_symm_apply]
      rw [h1', x₀.2.2.1]
    have hsum_pull (x : GeomReal m T) : (∑ i : Fin m₀, x.1 (ι i)) = 1 := by
      have h1' : (∑ i : Fin m₀, x.1 (ι i)) = ∑ v : Fin m, x.1 v := by
        have hsub : (∑ v ∈ Finset.univ.image ι, x.1 v) = ∑ v : Fin m, x.1 v := by
          refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
          by_contra hne
          obtain ⟨t, ht, hsupp⟩ := x.2.2.2
          have hvV : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, ht, hsupp v hne⟩
          exact hv (Finset.mem_image.mpr ⟨eV ⟨v, hvV⟩, Finset.mem_univ _, by simp [ι]⟩)
        rw [← hsub, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
      rw [h1', x.2.2.1]
    let Φ : GeomReal m₀ T₀ ≃ₜ GeomReal m T :=
      { toFun := fun x₀ =>
          ⟨fun v => if hv : v ∈ V then x₀.1 (eV ⟨v, hv⟩) else 0,
            fun v => by dsimp only; split_ifs; exact x₀.2.1 _; exact le_rfl,
            hsum_push x₀,
            by
              obtain ⟨t₀, ht₀, hsupp⟩ := x₀.2.2.2
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht₀
              refine ⟨t, ht, fun v hv => ?_⟩
              dsimp only at hv
              by_cases hvV : v ∈ V
              · rw [dif_pos hvV] at hv
                have hmem := (Finset.mem_filter.mp (hsupp _ hv)).2
                simpa [ι] using hmem
              · exact absurd (dif_neg hvV) hv⟩
        invFun := fun x =>
          ⟨fun i => x.1 (ι i),
            fun i => x.2.1 (ι i),
            hsum_pull x,
            by
              obtain ⟨t, ht, hsupp⟩ := x.2.2.2
              refine ⟨Finset.univ.filter (fun i : Fin m₀ => ι i ∈ t),
                Finset.mem_image_of_mem _ ht, fun i hi =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp (ι i) hi⟩⟩⟩
        left_inv := fun x₀ => by
          apply Subtype.ext; funext i
          have hiV : ι i ∈ V := (eV.symm i).2
          change (if hv : ι i ∈ V then x₀.1 (eV ⟨ι i, hv⟩) else 0) = x₀.1 i
          rw [dif_pos hiV]
          have : (⟨ι i, hiV⟩ : {v : Fin m // v ∈ V}) = eV.symm i := Subtype.ext rfl
          rw [this, eV.apply_symm_apply]
        right_inv := fun x => by
          apply Subtype.ext; funext v
          change (if hv : v ∈ V then x.1 (ι (eV ⟨v, hv⟩)) else 0) = x.1 v
          by_cases hvV : v ∈ V
          · rw [dif_pos hvV]
            simp [ι]
          · rw [dif_neg hvV]
            symm
            by_contra hne
            obtain ⟨t, ht, hsupp⟩ := x.2.2.2
            exact hvV (Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, ht, hsupp v hne⟩)
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
          by_cases hvV : v ∈ V
          · simp only [dif_pos hvV]
            exact (continuous_apply (eV ⟨v, hvV⟩)).comp continuous_subtype_val
          · simp only [dif_neg hvV]
            exact continuous_const
        continuous_invFun := by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          exact (continuous_apply (ι i)).comp continuous_subtype_val }
    -- Step 2: Apply H1 to complete `(m₀, T₀, g ∘ Φ)` to a triangulated triangle.
    obtain ⟨m', hm, T', outer, g', houter_card, houter_notmem, hsphere, hT_lift, hg'_emb, hg'_ext⟩ :=
      h1 m₀ T₀ (g ∘ Φ) hT₀_ne hT₀_card hT₀_used (hg.comp Φ.isEmbedding)
    -- Step 3: Apply H2 to obtain an injective straight-line realization filling `stdTriangle`.
    obtain ⟨p', hp'_inj, hp'_range⟩ := h2 m' T' outer houter_card houter_notmem hsphere
    -- Step 4: Build homeomorphism `e_f : GeomReal m' T' ≃ₜ stdTriangle`.
    have : CompactSpace (GeomReal m' T') := isCompact_geomReal m' T'
    let f' : GeomReal m' T' → stdTriangle :=
      fun x => ⟨affineMap p' x, hp'_range ▸ mem_range_self x⟩
    have hf'_cont : Continuous f' := (continuous_affineMap p').subtype_mk _
    have hf'_bij : Function.Bijective f' := by
      refine ⟨fun x y h => hp'_inj (congrArg Subtype.val h), fun ⟨q, hq⟩ => ?_⟩
      rw [← hp'_range] at hq
      obtain ⟨x, rfl⟩ := hq
      exact ⟨x, rfl⟩
    let e_f : GeomReal m' T' ≃ₜ stdTriangle :=
      hf'_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f' hf'_bij)
    -- Step 5: Apply H3 (2D closed-disk Schoenflies) to `g' ∘ e_f.symm ∘ ballToTriSubHomeo`.
    let φ : Metric.closedBall (0 : E2) 1 → E2 := fun z => g' (e_f.symm (ballToTriSubHomeo z))
    have hφ_emb : Topology.IsEmbedding φ :=
      hg'_emb.comp (e_f.symm.isEmbedding.comp ballToTriSubHomeo.isEmbedding)
    obtain ⟨H, hH⟩ := h3 φ hφ_emb
    -- Step 6: Assemble ambient homeomorphism `h` and vertex positions `p`.
    let h : E2 ≃ₜ E2 := H.symm.trans ballToTriHomeo
    let p : Fin m → E2 := fun v =>
      if hv : v ∈ V then p' (Fin.castLE hm (eV ⟨v, hv⟩)) else 0
    refine ⟨h, p, fun x => ?_⟩
    let x₀ : GeomReal m₀ T₀ := Φ.symm x
    let x' : GeomReal m' T' := padPoint hm hT_lift x₀
    have hgx : g' x' = g x := by
      have h1' := hg'_ext x₀ x'
        (fun i => by simp [x', padPoint])
        (fun v hv => by simp [x', padPoint, dif_neg hv])
      simpa [x₀] using h1'
    let w : stdTriangle := e_f x'
    let z : Metric.closedBall (0 : E2) 1 := ballToTriSubHomeo.symm w
    have hHz : H z.1 = g x := by
      rw [hH z]
      change g' (e_f.symm (ballToTriSubHomeo (ballToTriSubHomeo.symm (e_f x')))) = g x
      simp [hgx]
    have hh : h (g x) = affineMap p' x' := by
      change ballToTriHomeo (H.symm (g x)) = affineMap p' x'
      rw [← hHz, H.symm_apply_apply]
      change (ballToTriSubHomeo (ballToTriSubHomeo.symm (e_f x'))).1 = affineMap p' x'
      rw [ballToTriSubHomeo.apply_symm_apply]
      rfl
    rw [hh, affineMap_padPoint]
    change (∑ i : Fin m₀, x.1 (ι i) • p' (Fin.castLE hm i)) = ∑ v : Fin m, x.1 v • p v
    have hsub : (∑ v ∈ Finset.univ.image ι, x.1 v • p v) = ∑ v : Fin m, x.1 v • p v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      by_cases hx0 : x.1 v = 0
      · simp [hx0]
      · exfalso
        obtain ⟨t, ht, hsupp⟩ := x.2.2.2
        have hvV : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ v, t, ht, hsupp v hx0⟩
        exact hv (Finset.mem_image.mpr ⟨eV ⟨v, hvV⟩, Finset.mem_univ _, by simp [ι]⟩)
    rw [← hsub, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiV : ι i ∈ V := (eV.symm i).2
    change x.1 (ι i) • p' (Fin.castLE hm i) =
      x.1 (ι i) • (if hv : ι i ∈ V then p' (Fin.castLE hm (eV ⟨ι i, hv⟩)) else 0)
    rw [dif_pos hiV]
    have : (⟨ι i, hiV⟩ : {v : Fin m // v ∈ V}) = eV.symm i := Subtype.ext rfl
    rw [this, eV.apply_symm_apply]
  · -- Empty complex `T = ∅`: `GeomReal m T` is empty.
    refine ⟨Homeomorph.refl E2, fun _ => 0, fun x => ?_⟩
    obtain ⟨t, ht, _⟩ := x.2.2.2
    exact False.elim (hTne ⟨t, ht⟩)

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1
