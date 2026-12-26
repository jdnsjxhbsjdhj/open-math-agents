import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Geometric realization of a finite 2-dimensional simplicial complex. -/
private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Geometric realization of a finite simple graph. -/
private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}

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

/-- A combinatorial triangulation of the 2-sphere. -/
private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

/-- Planar straight-line taming of finite simple graphs embedded in the plane. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (γ : GraphReal m G → E2),
    Topology.IsEmbedding γ →
    ∃ (H : E2 ≃ₜ E2) (p : Fin m → E2),
      ∀ x : GraphReal m G, H (γ x) = ∑ v : Fin m, x.1 v • p v

/-- Straight-line planar triangulation completion: every injective affine embedding of a
nonempty finite pure simplicial 2-complex with no unused vertices into the plane extends
to an injective affine embedding of a combinatorial triangulation of a triangle. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2),
    T.Nonempty →
    (∀ t ∈ T, t.card = 3) →
    (∀ v : Fin m, ∃ t ∈ T, v ∈ t) →
    Function.Injective (affineMap (T := T) p) →
    ∃ (m' : ℕ) (hm : m ≤ m') (T' : Finset (Finset (Fin m')))
      (outer : Finset (Fin m')) (p' : Fin m' → E2),
      outer.card = 3 ∧
      outer ∉ T' ∧
      IsSphereTriangulation m' (insert outer T') ∧
      (∀ t ∈ T, t.image (Fin.castLE hm) ∈ T') ∧
      (∀ v : Fin m, p' (Fin.castLE hm v) = p v) ∧
      Function.Injective (affineMap (T := T') p')

section

private abbrev stdTriangle : Set E2 :=
  {q : E2 | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

private abbrev stdTriangleInt : Set E2 :=
  {q : E2 | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1}

private abbrev stdTriangleBdry : Set E2 :=
  {q : E2 | q ∈ stdTriangle ∧ (q 0 = 0 ∨ q 1 = 0 ∨ q 0 + q 1 = 1)}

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

private lemma isClosed_simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    IsClosed {x : GeomReal m T | ∀ v, x.1 v ≠ 0 → v ∈ t} := by
  have h1 : {x : GeomReal m T | ∀ v, x.1 v ≠ 0 → v ∈ t} =
      ⋂ (v : Fin m) (_ : v ∉ t), {x : GeomReal m T | x.1 v = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h v hv
      by_contra hne
      exact hv (h v hne)
    · intro h v hne
      by_contra hv
      exact hne (h v hv)
  rw [h1]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Complex-plane identification of `E2`. -/
private noncomputable def e2ToComplex : E2 ≃ₜ ℂ where
  toFun v := Complex.equivRealProdCLM.symm (v 0, v 1)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv v := e2_ext rfl rfl
  right_inv z := Complex.ext rfl rfl
  continuous_toFun := by
    have h0 : Continuous (fun v : E2 => v 0) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
    have h1 : Continuous (fun v : E2 => v 1) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im

/-- Norm preservation of `e2ToComplex`. -/
private lemma norm_e2ToComplex (v : E2) : ‖e2ToComplex v‖ = ‖v‖ := by
  have h1 : ‖e2ToComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_E2, Complex.sq_norm, Complex.normSq_apply]
    change v 0 * v 0 + v 1 * v 1 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  nlinarith [norm_nonneg (e2ToComplex v), norm_nonneg v]

/-- 2D No-Retraction Theorem via homotopy lifting along `ℝ → AddCircle (2 * π)`. -/
private lemma no_retraction_closedBall_sphere :
    ¬ ∃ r : Metric.closedBall (0 : E2) 1 → Metric.sphere (0 : E2) 1,
      Continuous r ∧ ∀ x : Metric.closedBall (0 : E2) 1, ‖x.1‖ = 1 → (r x).1 = x.1 := by
  rintro ⟨r, hr_cont, hr_id⟩
  let toCircle : Metric.sphere (0 : E2) 1 → Circle := fun y =>
    ⟨e2ToComplex y.1, by
      simp [Submonoid.unitSphere, norm_e2ToComplex, mem_sphere_zero_iff_norm.mp y.2]⟩
  have htoCircle_cont : Continuous toCircle :=
    (e2ToComplex.continuous.comp continuous_subtype_val).subtype_mk _
  let q : Metric.closedBall (0 : E2) 1 → AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphCircle'.symm ∘ toCircle ∘ r
  have hq_cont : Continuous q :=
    AddCircle.homeomorphCircle'.symm.continuous.comp (htoCircle_cont.comp hr_cont)
  let ray : unitInterval × unitInterval → Metric.closedBall (0 : E2) 1 := fun p =>
    ⟨(p.1 : ℝ) • WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
        Real.sin (2 * Real.pi * (p.2 : ℝ))], by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg p.1.2.1]
      have hunit : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
          Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
            Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)‖ ^ 2 = 1 := by
          rw [norm_sq_E2]
          change (Real.cos (2 * Real.pi * (p.2 : ℝ))) ^ 2 +
            (Real.sin (2 * Real.pi * (p.2 : ℝ))) ^ 2 = 1
          exact Real.cos_sq_add_sin_sq _
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p.2 : ℝ)),
          Real.sin (2 * Real.pi * (p.2 : ℝ))] : E2)]
      rw [hunit, mul_one]
      exact p.1.2.2⟩
  have hray_cont : Continuous ray := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_fst).smul ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact Real.continuous_sin.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  let F : C(unitInterval × unitInterval, AddCircle (2 * Real.pi)) := ⟨q ∘ ray, hq_cont.comp hray_cont⟩
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have hF0 : ∀ t : unitInterval, F (0, t) = q ⟨0, by simp⟩ := by
    intro t
    change q (ray (0, t)) = q ⟨0, by simp⟩
    congr 1
    apply Subtype.ext
    change ((0 : ℝ) • _) = 0
    simp
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (q ⟨0, by simp⟩)
  let f₀ : C(unitInterval, ℝ) := ContinuousMap.const unitInterval e₀
  have hF_init : ∀ t : unitInterval, F (0, t) = ((f₀ t : ℝ) : AddCircle (2 * Real.pi)) := by
    intro t
    rw [hF0 t]
    exact he₀.symm
  let L : C(unitInterval × unitInterval, ℝ) := hcov.liftHomotopy F f₀ hF_init
  have hL_lifts : ∀ s t : unitInterval, ((L (s, t) : ℝ) : AddCircle (2 * Real.pi)) = F (s, t) :=
    fun s t => congrFun (hcov.liftHomotopy_lifts F f₀ hF_init) (s, t)
  have hL_zero : ∀ t : unitInterval, L (0, t) = e₀ :=
    fun t => hcov.liftHomotopy_zero F f₀ hF_init t
  have hF_end : ∀ s : unitInterval, F (s, 1) = F (s, 0) := by
    intro s
    change q (ray (s, 1)) = q (ray (s, 0))
    congr 1
    apply Subtype.ext
    apply e2_ext
    · change (s : ℝ) * Real.cos (2 * Real.pi * 1) = (s : ℝ) * Real.cos (2 * Real.pi * 0)
      simp [Real.cos_two_pi]
    · change (s : ℝ) * Real.sin (2 * Real.pi * 1) = (s : ℝ) * Real.sin (2 * Real.pi * 0)
      simp [Real.sin_two_pi]
  have hdiff_zero : ∀ s : unitInterval, L (s, 1) - L (s, 0) = 0 := by
    have hcont : Continuous (fun s : unitInterval => L (s, 1) - L (s, 0)) :=
      (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hcomp : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun s : unitInterval => L (s, 1) - L (s, 0))) =
        (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun _ : unitInterval => (0 : ℝ))) := by
      funext s
      simp only [Function.comp_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zero]
      rw [hL_lifts s 1, hL_lifts s 0, hF_end s, sub_self]
    have heq := hcov.eq_of_comp_eq hcont continuous_const hcomp (0 : unitInterval) (by
      rw [hL_zero 1, hL_zero 0, sub_self])
    exact fun s => congrFun heq s
  have hF_top : ∀ t : unitInterval, F (1, t) = ((2 * Real.pi * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
    intro t
    change AddCircle.homeomorphCircle'.symm (toCircle (r (ray (1, t)))) = _
    have hnorm : ‖(ray (1, t)).1‖ = 1 := by
      have hsq : ‖(ray (1, t)).1‖ ^ 2 = 1 := by
        rw [norm_sq_E2]
        change (1 * Real.cos (2 * Real.pi * (t : ℝ))) ^ 2 +
          (1 * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 = 1
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (ray (1, t)).1]
    have hr1 : (r (ray (1, t))).1 = (ray (1, t)).1 := hr_id (ray (1, t)) hnorm
    apply AddCircle.homeomorphCircle'.injective
    rw [AddCircle.homeomorphCircle'.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    rw [Circle.coe_exp]
    change e2ToComplex (r (ray (1, t))).1 = Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
    rw [hr1]
    apply Complex.ext
    · change 1 * Real.cos (2 * Real.pi * (t : ℝ)) =
        (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).re
      rw [Complex.exp_ofReal_mul_I_re, one_mul]
    · change 1 * Real.sin (2 * Real.pi * (t : ℝ)) =
        (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im, one_mul]
  have hL10_zero : ((L (1, 0) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [hL_lifts 1 0, hF_top 0]
    simp
  have htop_eq : ∀ t : unitInterval, L (1, t) = L (1, 0) + 2 * Real.pi * (t : ℝ) := by
    have hcont1 : Continuous (fun t : unitInterval => L (1, t)) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    have hcont2 : Continuous (fun t : unitInterval => L (1, 0) + 2 * Real.pi * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtype_val)
    have hcomp : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun t : unitInterval => L (1, t))) =
        (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ (fun t : unitInterval => L (1, 0) + 2 * Real.pi * (t : ℝ))) := by
      funext t
      simp only [Function.comp_apply, QuotientAddGroup.mk_add]
      rw [hL_lifts 1 t, hF_top t, hL10_zero, zero_add]
    have heq := hcov.eq_of_comp_eq hcont1 hcont2 hcomp (0 : unitInterval) (by simp)
    exact fun t => congrFun heq t
  have h1 := hdiff_zero 1
  have h2 := htop_eq 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [hval, mul_one] at h2
  linarith

/-- Shifted Minkowski gauge of `stdTriangle` centered at an interior point `q`. -/
private noncomputable def ptGauge (q v : E2) : ℝ :=
  max (-v 0 / q 0) (max (-v 1 / q 1) ((v 0 + v 1) / (1 - q 0 - q 1)))

private lemma continuous_ptGauge (q : E2) : Continuous (ptGauge q) := by
  unfold ptGauge
  have h0 : Continuous (fun v : E2 => v 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun v : E2 => v 1) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact ((h0.neg.div_const _)).max (((h1.neg.div_const _)).max ((h0.add h1).div_const _))

private lemma ptGauge_smul {q : E2} {t : ℝ} (ht : 0 ≤ t) (v : E2) :
    ptGauge q (t • v) = t * ptGauge q v := by
  unfold ptGauge
  have h0 : (t • v) 0 = t * v 0 := rfl
  have h1 : (t • v) 1 = t * v 1 := rfl
  rw [h0, h1]
  rw [show -(t * v 0) / q 0 = t * (-v 0 / q 0) by ring,
      show -(t * v 1) / q 1 = t * (-v 1 / q 1) by ring,
      show (t * v 0 + t * v 1) / (1 - q 0 - q 1) = t * ((v 0 + v 1) / (1 - q 0 - q 1)) by ring]
  rw [← mul_max_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]

private lemma ptGauge_pos {q v : E2} (hq : q ∈ stdTriangleInt) (hv : v ≠ 0) :
    0 < ptGauge q v := by
  rcases hq with ⟨hq0, hq1, hq2⟩
  by_contra hle
  push Not at hle
  unfold ptGauge at hle
  have h0 : -v 0 / q 0 ≤ 0 := le_trans (le_max_left _ _) hle
  have h1 : -v 1 / q 1 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
  have h2 : (v 0 + v 1) / (1 - q 0 - q 1) ≤ 0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  have hv0 : 0 ≤ v 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg h0 hq0.le
    rw [div_mul_cancel₀ _ hq0.ne'] at this
    linarith
  have hv1 : 0 ≤ v 1 := by
    have := mul_nonpos_of_nonpos_of_nonneg h1 hq1.le
    rw [div_mul_cancel₀ _ hq1.ne'] at this
    linarith
  have hv01 : v 0 + v 1 ≤ 0 := by
    have hq3 : 0 < 1 - q 0 - q 1 := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg h2 hq3.le
    rw [div_mul_cancel₀ _ hq3.ne'] at this
    exact this
  exact hv (e2_ext (show v 0 = 0 by linarith) (show v 1 = 0 by linarith))

private lemma ptGauge_eq_one_iff {q y : E2} (hq : q ∈ stdTriangleInt) :
    ptGauge q (y - q) = 1 ↔ y ∈ stdTriangleBdry := by
  rcases hq with ⟨hq0, hq1, hq2⟩
  have hq3 : 0 < 1 - q 0 - q 1 := by linarith
  have hd0 : (y - q) 0 = y 0 - q 0 := rfl
  have hd1 : (y - q) 1 = y 1 - q 1 := rfl
  have hle0 : -(y 0 - q 0) / q 0 ≤ 1 ↔ 0 ≤ y 0 := by
    rw [div_le_one hq0]; constructor <;> intro h <;> linarith
  have hle1 : -(y 1 - q 1) / q 1 ≤ 1 ↔ 0 ≤ y 1 := by
    rw [div_le_one hq1]; constructor <;> intro h <;> linarith
  have hle2 : ((y 0 - q 0) + (y 1 - q 1)) / (1 - q 0 - q 1) ≤ 1 ↔ y 0 + y 1 ≤ 1 := by
    rw [div_le_one hq3]; constructor <;> intro h <;> linarith
  have heq0 : -(y 0 - q 0) / q 0 = 1 ↔ y 0 = 0 := by
    rw [div_eq_one_iff_eq hq0.ne']; constructor <;> intro h <;> linarith
  have heq1 : -(y 1 - q 1) / q 1 = 1 ↔ y 1 = 0 := by
    rw [div_eq_one_iff_eq hq1.ne']; constructor <;> intro h <;> linarith
  have heq2 : ((y 0 - q 0) + (y 1 - q 1)) / (1 - q 0 - q 1) = 1 ↔ y 0 + y 1 = 1 := by
    rw [div_eq_one_iff_eq hq3.ne']; constructor <;> intro h <;> linarith
  unfold ptGauge
  rw [hd0, hd1]
  constructor
  · intro h
    have hle : max (-(y 0 - q 0) / q 0)
        (max (-(y 1 - q 1) / q 1) (((y 0 - q 0) + (y 1 - q 1)) / (1 - q 0 - q 1))) ≤ 1 := h.le
    have ha := max_le_iff.mp hle
    have hb := max_le_iff.mp ha.2
    refine ⟨⟨hle0.mp ha.1, hle1.mp hb.1, hle2.mp hb.2⟩, ?_⟩
    rcases max_choice (-(y 0 - q 0) / q 0)
        (max (-(y 1 - q 1) / q 1) (((y 0 - q 0) + (y 1 - q 1)) / (1 - q 0 - q 1))) with hc | hc
    · left; exact heq0.mp (hc.symm.trans h)
    · rcases max_choice (-(y 1 - q 1) / q 1)
          (((y 0 - q 0) + (y 1 - q 1)) / (1 - q 0 - q 1)) with hd | hd
      · right; left; exact heq1.mp (hd.symm.trans (hc.symm.trans h))
      · right; right; exact heq2.mp (hd.symm.trans (hc.symm.trans h))
  · rintro ⟨⟨hy0, hy1, hy2⟩, hbd⟩
    apply le_antisymm
    · exact max_le (hle0.mpr hy0) (max_le (hle1.mpr hy1) (hle2.mpr hy2))
    · rcases hbd with h0 | h1 | h2
      · exact le_trans (heq0.mpr h0).ge (le_max_left _ _)
      · exact le_trans (heq1.mpr h1).ge (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (heq2.mpr h2).ge (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma ptGauge_le_one_iff {q y : E2} (hq : q ∈ stdTriangleInt) :
    ptGauge q (y - q) ≤ 1 ↔ y ∈ stdTriangle := by
  rcases hq with ⟨hq0, hq1, hq2⟩
  have hq3 : 0 < 1 - q 0 - q 1 := by linarith
  have hd0 : (y - q) 0 = y 0 - q 0 := rfl
  have hd1 : (y - q) 1 = y 1 - q 1 := rfl
  unfold ptGauge
  rw [hd0, hd1, max_le_iff, max_le_iff, div_le_one hq0, div_le_one hq1, div_le_one hq3]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- Centroid of `stdTriangle`. -/
private noncomputable def triCenter : E2 :=
  WithLp.toLp 2 ![((1 : ℝ) / 3), ((1 : ℝ) / 3)]

private lemma triCenter_mem_int : triCenter ∈ stdTriangleInt := by
  refine ⟨by norm_num [triCenter], by norm_num [triCenter], by norm_num [triCenter]⟩

private lemma norm_le_ptGauge_center (v : E2) : ‖v‖ ≤ ptGauge triCenter v := by
  have h0 : -v 0 / (1 / 3 : ℝ) ≤ ptGauge triCenter v := le_max_left _ _
  have h1 : -v 1 / (1 / 3 : ℝ) ≤ ptGauge triCenter v :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : (v 0 + v 1) / (1 - (1 / 3 : ℝ) - (1 / 3 : ℝ)) ≤ ptGauge triCenter v :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h0' : -3 * v 0 ≤ ptGauge triCenter v := by linarith
  have h1' : -3 * v 1 ≤ ptGauge triCenter v := by linarith
  have h2' : 3 * (v 0 + v 1) ≤ ptGauge triCenter v := by
    have h13 : (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 := by norm_num
    rw [h13] at h2
    linarith
  have hgn : 0 ≤ ptGauge triCenter v := by linarith
  have hv0_hi : 3 * v 0 ≤ 2 * ptGauge triCenter v := by linarith
  have hv1_hi : 3 * v 1 ≤ 2 * ptGauge triCenter v := by linarith
  have hnsq : ‖v‖ ^ 2 ≤ (ptGauge triCenter v) ^ 2 := by
    rw [norm_sq_E2]
    nlinarith
  nlinarith [norm_nonneg v]

private lemma ptGauge_center_le_six_norm (v : E2) : ptGauge triCenter v ≤ 6 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have h1 : |v 1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  unfold ptGauge
  have hc0 : triCenter 0 = 1 / 3 := rfl
  have hc1 : triCenter 1 = 1 / 3 := rfl
  have h13 : (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 := by norm_num
  rw [hc0, hc1, h13]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Homeomorphism between the closed unit disk and `stdTriangle` matching their boundaries. -/
private noncomputable def diskToTri : Metric.closedBall (0 : E2) 1 ≃ₜ stdTriangle := by
  let toFun : Metric.closedBall (0 : E2) 1 → stdTriangle := fun x =>
    ⟨triCenter + if x.1 = 0 then 0 else (‖x.1‖ / ptGauge triCenter x.1) • x.1, by
      rw [← ptGauge_le_one_iff triCenter_mem_int, add_sub_cancel_left]
      split_ifs with hx
      · simp [ptGauge]
      · have hg : 0 < ptGauge triCenter x.1 := ptGauge_pos triCenter_mem_int hx
        have hn : 0 ≤ ‖x.1‖ := norm_nonneg x.1
        rw [ptGauge_smul (div_nonneg hn hg.le), div_mul_cancel₀ _ hg.ne']
        exact mem_closedBall_zero_iff.mp x.2⟩
  let invFun : stdTriangle → Metric.closedBall (0 : E2) 1 := fun y =>
    ⟨if y.1 - triCenter = 0 then 0
      else (ptGauge triCenter (y.1 - triCenter) / ‖y.1 - triCenter‖) • (y.1 - triCenter), by
      rw [mem_closedBall_zero_iff]
      split_ifs with hy
      · simp
      · have hg : 0 < ptGauge triCenter (y.1 - triCenter) := ptGauge_pos triCenter_mem_int hy
        have hn : 0 < ‖y.1 - triCenter‖ := norm_pos_iff.mpr hy
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hg.le hn.le), div_mul_cancel₀ _ hn.ne']
        exact (ptGauge_le_one_iff triCenter_mem_int).mpr y.2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    dsimp only [toFun, invFun]
    rw [add_sub_cancel_left]
    by_cases hx : x.1 = 0
    · simp [hx]
    · have hg : 0 < ptGauge triCenter x.1 := ptGauge_pos triCenter_mem_int hx
      have hn : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
      set t : ℝ := ‖x.1‖ / ptGauge triCenter x.1
      have ht : 0 < t := div_pos hn hg
      have htx : t • x.1 ≠ 0 := smul_ne_zero ht.ne' hx
      rw [if_neg hx, if_neg htx, ptGauge_smul ht.le, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : t * ptGauge triCenter x.1 = ‖x.1‖ := div_mul_cancel₀ _ hg.ne'
      rw [h1, smul_smul]
      have h2 : ‖x.1‖ / (t * ‖x.1‖) * t = 1 := by field_simp [ht.ne', hn.ne']
      rw [h2, one_smul]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp only [toFun, invFun]
    by_cases hy : y.1 - triCenter = 0
    · simp only [if_pos hy, ↓reduceIte, add_zero]
      exact (sub_eq_zero.mp hy).symm
    · have hg : 0 < ptGauge triCenter (y.1 - triCenter) := ptGauge_pos triCenter_mem_int hy
      have hn : 0 < ‖y.1 - triCenter‖ := norm_pos_iff.mpr hy
      set t : ℝ := ptGauge triCenter (y.1 - triCenter) / ‖y.1 - triCenter‖
      have ht : 0 < t := div_pos hg hn
      have hty : t • (y.1 - triCenter) ≠ 0 := smul_ne_zero ht.ne' hy
      simp only [if_neg hy]
      change triCenter + (if t • (y.1 - triCenter) = 0 then 0
        else (‖t • (y.1 - triCenter)‖ / ptGauge triCenter (t • (y.1 - triCenter))) •
          (t • (y.1 - triCenter))) = y.1
      rw [if_neg hty, ptGauge_smul ht.le, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : t * ‖y.1 - triCenter‖ = ptGauge triCenter (y.1 - triCenter) :=
        div_mul_cancel₀ _ hn.ne'
      rw [h1, smul_smul]
      have h2 : ptGauge triCenter (y.1 - triCenter) / (t * ptGauge triCenter (y.1 - triCenter)) * t = 1 := by
        field_simp [ht.ne', hg.ne']
      rw [h2, one_smul, add_sub_cancel]
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    have hraw : Continuous (fun v : E2 => if v = 0 then (0 : E2) else (‖v‖ / ptGauge triCenter v) • v) := by
      rw [continuous_iff_continuousAt]
      intro v
      by_cases hv : v = 0
      · subst hv
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun w hw => ?_⟩
        rw [dist_zero_right] at hw
        rw [if_pos rfl, dist_zero_right]
        by_cases hw0 : w = 0
        · simp [hw0, hε]
        · rw [if_neg hw0, norm_smul,
            Real.norm_of_nonneg (div_nonneg (norm_nonneg w) (ptGauge_pos triCenter_mem_int hw0).le)]
          have hle : ‖w‖ / ptGauge triCenter w ≤ 1 :=
            (div_le_one (ptGauge_pos triCenter_mem_int hw0)).mpr (norm_le_ptGauge_center w)
          nlinarith [norm_nonneg w]
      · have hc : ContinuousAt (fun w : E2 => (‖w‖ / ptGauge triCenter w) • w) v :=
          (continuous_norm.continuousAt.div (continuous_ptGauge triCenter).continuousAt
            (ptGauge_pos triCenter_mem_int hv).ne').smul continuousAt_id
        refine hc.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hv] with w hw
        exact (if_neg hw).symm
    exact hraw.comp continuous_subtype_val
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    have hraw : Continuous (fun w : E2 => if w = 0 then (0 : E2) else (ptGauge triCenter w / ‖w‖) • w) := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hw : w = 0
      · subst hw
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / 6, by linarith, fun z hz => ?_⟩
        rw [dist_zero_right] at hz
        rw [if_pos rfl, dist_zero_right]
        by_cases hz0 : z = 0
        · simp [hz0, hε]
        · rw [if_neg hz0, norm_smul,
            Real.norm_of_nonneg (div_nonneg (ptGauge_pos triCenter_mem_int hz0).le (norm_nonneg z)),
            div_mul_cancel₀ _ (norm_pos_iff.mpr hz0).ne']
          have := ptGauge_center_le_six_norm z
          linarith
      · have hc : ContinuousAt (fun z : E2 => (ptGauge triCenter z / ‖z‖) • z) w :=
          ((continuous_ptGauge triCenter).continuousAt.div continuous_norm.continuousAt
            (norm_pos_iff.mpr hw).ne').smul continuousAt_id
        refine hc.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hw] with z hz
        exact (if_neg hz).symm
    exact hraw.comp (continuous_subtype_val.sub continuous_const)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

private lemma diskToTri_bdry_iff (x : Metric.closedBall (0 : E2) 1) :
    (diskToTri x).1 ∈ stdTriangleBdry ↔ ‖x.1‖ = 1 := by
  rw [← ptGauge_eq_one_iff triCenter_mem_int]
  change ptGauge triCenter ((triCenter + if x.1 = 0 then 0
    else (‖x.1‖ / ptGauge triCenter x.1) • x.1) - triCenter) = 1 ↔ ‖x.1‖ = 1
  rw [add_sub_cancel_left]
  by_cases hx : x.1 = 0
  · simp [hx, ptGauge]
  · rw [if_neg hx]
    have hg : 0 < ptGauge triCenter x.1 := ptGauge_pos triCenter_mem_int hx
    rw [ptGauge_smul (div_nonneg (norm_nonneg x.1) hg.le), div_mul_cancel₀ _ hg.ne']

/-- Surjectivity onto `stdTriangle` of any continuous map fixing `stdTriangleBdry` pointwise. -/
private lemma stdTriangle_subset_range_of_id_bdry (f : stdTriangle → E2) (hf : Continuous f)
    (hbd : ∀ z : stdTriangle, z.1 ∈ stdTriangleBdry → f z = z.1) :
    stdTriangle ⊆ Set.range f := by
  intro q hq
  by_contra hq_not
  have hq_not_bd : q ∉ stdTriangleBdry := fun hbdq =>
    hq_not ⟨⟨q, hq⟩, hbd ⟨q, hq⟩ hbdq⟩
  have hq_int : q ∈ stdTriangleInt := by
    rcases hq with ⟨h0, h1, h2⟩
    refine ⟨lt_of_le_of_ne h0 fun he => hq_not_bd ⟨⟨h0, h1, h2⟩, Or.inl he.symm⟩,
      lt_of_le_of_ne h1 fun he => hq_not_bd ⟨⟨h0, h1, h2⟩, Or.inr (Or.inl he.symm)⟩,
      lt_of_le_of_ne h2 fun he => hq_not_bd ⟨⟨h0, h1, h2⟩, Or.inr (Or.inr he)⟩⟩
  let ρ : stdTriangle → stdTriangle := fun z =>
    ⟨q + (ptGauge q (f z - q))⁻¹ • (f z - q), by
      have hne : f z - q ≠ 0 := sub_ne_zero.mpr fun he => hq_not ⟨z, he⟩
      have hg : 0 < ptGauge q (f z - q) := ptGauge_pos hq_int hne
      rw [← ptGauge_le_one_iff hq_int, add_sub_cancel_left,
        ptGauge_smul (inv_nonneg.mpr hg.le), inv_mul_cancel₀ hg.ne']⟩
  have hρ_cont : Continuous ρ := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    refine Continuous.smul (f := fun z : stdTriangle => (ptGauge q (f z - q))⁻¹)
      (g := fun z : stdTriangle => f z - q) ?_ (hf.sub continuous_const)
    refine Continuous.inv₀ ((continuous_ptGauge q).comp (hf.sub continuous_const)) fun z => ?_
    exact (ptGauge_pos hq_int (sub_ne_zero.mpr fun he => hq_not ⟨z, he⟩)).ne'
  have hρ_bd : ∀ z : stdTriangle, (ρ z).1 ∈ stdTriangleBdry := by
    intro z
    rw [← ptGauge_eq_one_iff hq_int]
    change ptGauge q ((q + (ptGauge q (f z - q))⁻¹ • (f z - q)) - q) = 1
    rw [add_sub_cancel_left]
    have hne : f z - q ≠ 0 := sub_ne_zero.mpr fun he => hq_not ⟨z, he⟩
    have hg : 0 < ptGauge q (f z - q) := ptGauge_pos hq_int hne
    rw [ptGauge_smul (inv_nonneg.mpr hg.le), inv_mul_cancel₀ hg.ne']
  have hρ_id : ∀ z : stdTriangle, z.1 ∈ stdTriangleBdry → ρ z = z := by
    intro z hz
    apply Subtype.ext
    change q + (ptGauge q (f z - q))⁻¹ • (f z - q) = z.1
    rw [hbd z hz, (ptGauge_eq_one_iff hq_int).mpr hz, inv_one, one_smul, add_sub_cancel]
  let r : Metric.closedBall (0 : E2) 1 → Metric.sphere (0 : E2) 1 := fun x =>
    ⟨(diskToTri.symm (ρ (diskToTri x))).1, by
      rw [mem_sphere_zero_iff_norm, ← diskToTri_bdry_iff, diskToTri.apply_symm_apply]
      exact hρ_bd (diskToTri x)⟩
  have hr_cont : Continuous r :=
    (continuous_subtype_val.comp (diskToTri.symm.continuous.comp (hρ_cont.comp diskToTri.continuous))).subtype_mk _
  apply no_retraction_closedBall_sphere
  refine ⟨r, hr_cont, fun x hx => ?_⟩
  change (diskToTri.symm (ρ (diskToTri x))).1 = x.1
  have hbdx : (diskToTri x).1 ∈ stdTriangleBdry := (diskToTri_bdry_iff x).mpr hx
  rw [hρ_id (diskToTri x) hbdx, diskToTri.symm_apply_apply]

/-- An injective continuous map `stdTriangle → E2` fixing `stdTriangleBdry` has range `stdTriangle`. -/
private lemma range_eq_stdTriangle_of_inj_id_bdry (φ : stdTriangle → E2)
    (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    (hbd : ∀ z : stdTriangle, z.1 ∈ stdTriangleBdry → φ z = z.1) :
    Set.range φ = stdTriangle := by
  have hsub : stdTriangle ⊆ Set.range φ :=
    stdTriangle_subset_range_of_id_bdry φ hφ_cont hbd
  refine subset_antisymm ?_ hsub
  rintro _ ⟨x₀, rfl⟩
  let A : Set stdTriangle := φ ⁻¹' stdTriangle
  have hstd_closed : IsClosed stdTriangle := by
    have h0 : Continuous (fun v : E2 => v 0) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
    have h1 : Continuous (fun v : E2 => v 1) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
    exact (isClosed_le continuous_const h0).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le (h0.add h1) continuous_const))
  have hA_closed : IsClosed A := hstd_closed.preimage hφ_cont
  have : CompactSpace (Metric.closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace stdTriangle := diskToTri.compactSpace
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_closed.isCompact
  let φA : A → stdTriangle := fun a => ⟨φ a.1, a.2⟩
  have hφA_cont : Continuous φA := (hφ_cont.comp continuous_subtype_val).subtype_mk _
  have hφA_bij : Function.Bijective φA := by
    refine ⟨fun a b h => Subtype.ext (hφ_inj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsub y.2
    exact ⟨⟨x, show φ x ∈ stdTriangle by rw [hx]; exact y.2⟩, Subtype.ext hx⟩
  let e : A ≃ₜ stdTriangle := hφA_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φA hφA_bij)
  let ψ : stdTriangle → E2 := fun y => (e.symm y).1.1
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous)
  have hψ_bd : ∀ z : stdTriangle, z.1 ∈ stdTriangleBdry → ψ z = z.1 := by
    intro z hz
    have hzA : z ∈ A := by
      show φ z ∈ stdTriangle
      rw [hbd z hz]
      exact z.2
    have hez : e ⟨z, hzA⟩ = z := by
      apply Subtype.ext
      exact hbd z hz
    have hsym : e.symm z = ⟨z, hzA⟩ := e.symm_apply_eq.mpr hez.symm
    change (e.symm z).1.1 = z.1
    rw [hsym]
  have hψ_surj : stdTriangle ⊆ Set.range ψ :=
    stdTriangle_subset_range_of_id_bdry ψ hψ_cont hψ_bd
  obtain ⟨y, hy⟩ := hψ_surj x₀.2
  have hx₀A : x₀ = (e.symm y).1 := Subtype.ext hy.symm
  rw [hx₀A]
  exact (e.symm y).2

private lemma card_three_eq {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) :
    ∃ u v w : α, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ t = {u, v, w} := by
  rw [Finset.card_eq_three] at ht
  exact ht

private lemma det2_ne_zero_of_inj_edges {u v w : E2}
    (hcol : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      (a = 0 ∨ b = 0 ∨ c = 0) →
      ∀ (a' b' c' : ℝ), 0 ≤ a' → 0 ≤ b' → 0 ≤ c' → a' + b' + c' = 1 →
      (a' = 0 ∨ b' = 0 ∨ c' = 0) →
      a • u + b • v + c • w = a' • u + b' • v + c' • w → a = a' ∧ b = b' ∧ c = c') :
    (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0 := by
  intro hdet
  have huv : u ≠ v := by
    intro h
    have := hcol 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))
      0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
      (by simp [h])
    linarith
  have hdu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hlin : ∃ s : ℝ, w - u = s • (v - u) := by
    by_cases h0 : v 0 - u 0 ≠ 0
    · refine ⟨(w 0 - u 0) / (v 0 - u 0), e2_ext ?_ ?_⟩
      · change w 0 - u 0 = ((w 0 - u 0) / (v 0 - u 0)) * (v 0 - u 0)
        rw [div_mul_cancel₀ _ h0]
      · change w 1 - u 1 = ((w 0 - u 0) / (v 0 - u 0)) * (v 1 - u 1)
        have : (w 1 - u 1) * (v 0 - u 0) = (w 0 - u 0) * (v 1 - u 1) := by linarith
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : v 1 - u 1 ≠ 0 := by
        intro h1'
        exact hdu (e2_ext h0 h1')
      have hw0 : w 0 - u 0 = 0 := by
        have : (v 1 - u 1) * (w 0 - u 0) = 0 := by rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        exact (mul_eq_zero.mp this).resolve_left h1
      refine ⟨(w 1 - u 1) / (v 1 - u 1), e2_ext ?_ ?_⟩
      · change w 0 - u 0 = ((w 1 - u 1) / (v 1 - u 1)) * (v 0 - u 0)
        rw [h0, hw0, mul_zero]
      · change w 1 - u 1 = ((w 1 - u 1) / (v 1 - u 1)) * (v 1 - u 1)
        rw [div_mul_cancel₀ _ h1]
  obtain ⟨s, hs⟩ := hlin
  by_cases hs0 : s < 0
  · let t : ℝ := (-s) / (1 - s)
    have h1s : 0 < 1 - s := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h1s.le
    have ht1 : t ≤ 1 := (div_le_one h1s).mpr (by linarith)
    have heq : (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w = (0 : ℝ) • u + t • v + (1 - t) • w := by
      have hwu : w = u + s • (v - u) := by rw [← hs, add_sub_cancel]
      rw [hwu]
      apply e2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        dsimp only [t]
        field_simp [h1s.ne']
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        dsimp only [t]
        field_simp [h1s.ne']
        ring
    have := hcol 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))
      0 t (1 - t) (by norm_num) ht0 (by linarith) (by ring) (Or.inl rfl) heq
    linarith
  · by_cases hs1 : s ≤ 1
    · have heq : (0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w = (1 - s) • u + s • v + (0 : ℝ) • w := by
        have hwu : w = u + s • (v - u) := by rw [← hs, add_sub_cancel]
        rw [hwu]
        apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          ring
      have := hcol 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
        (1 - s) s 0 (by linarith) (by linarith) (by norm_num) (by ring) (Or.inr (Or.inr rfl)) heq
      linarith
    · push Not at hs1
      have hspos : 0 < s := by linarith
      let t : ℝ := 1 / s
      have ht0 : 0 ≤ t := div_nonneg (by norm_num) hspos.le
      have ht1 : t ≤ 1 := (div_le_one hspos).mpr hs1.le
      have heq : (0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • w = (1 - t) • u + (0 : ℝ) • v + t • w := by
        have hwu : w = u + s • (v - u) := by rw [← hs, add_sub_cancel]
        rw [hwu]
        apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          dsimp only [t]
          field_simp [hspos.ne']
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          dsimp only [t]
          field_simp [hspos.ne']
          ring
      have := hcol 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
        (1 - t) 0 t (by linarith) (by norm_num) ht0 (by ring) (Or.inr (Or.inl rfl)) heq
      linarith

/-- Invertible affine map sending `(0, 0), (1, 0), (0, 1)` to `u, v, w`. -/
private noncomputable def affineTriHomeo (u v w : E2)
    (hdet : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0) : E2 ≃ₜ E2 := by
  let a : ℝ := v 0 - u 0
  let b : ℝ := w 0 - u 0
  let c : ℝ := v 1 - u 1
  let d : ℝ := w 1 - u 1
  let D : ℝ := a * d - c * b
  have hD : D ≠ 0 := hdet
  let toFun : E2 → E2 := fun q => u + q 0 • (v - u) + q 1 • (w - u)
  let invFun : E2 → E2 := fun y =>
    WithLp.toLp 2 ![(d * (y 0 - u 0) - b * (y 1 - u 1)) / D,
      (-c * (y 0 - u 0) + a * (y 1 - u 1)) / D]
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    apply e2_ext
    · change (d * ((u 0 + q 0 * a + q 1 * b) - u 0) - b * ((u 1 + q 0 * c + q 1 * d) - u 1)) / D = q 0
      rw [div_eq_iff hD]
      dsimp only [D]
      ring
    · change (-c * ((u 0 + q 0 * a + q 1 * b) - u 0) + a * ((u 1 + q 0 * c + q 1 * d) - u 1)) / D = q 1
      rw [div_eq_iff hD]
      dsimp only [D]
      ring
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply e2_ext
    · change u 0 + ((d * (y 0 - u 0) - b * (y 1 - u 1)) / D) * a +
        ((-c * (y 0 - u 0) + a * (y 1 - u 1)) / D) * b = y 0
      have hmul : (u 0 + ((d * (y 0 - u 0) - b * (y 1 - u 1)) / D) * a +
          ((-c * (y 0 - u 0) + a * (y 1 - u 1)) / D) * b) * D = y 0 * D := by
        rw [add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hD,
          mul_right_comm, div_mul_cancel₀ _ hD]
        dsimp only [D]; ring
      exact mul_right_cancel₀ hD hmul
    · change u 1 + ((d * (y 0 - u 0) - b * (y 1 - u 1)) / D) * c +
        ((-c * (y 0 - u 0) + a * (y 1 - u 1)) / D) * d = y 1
      have hmul : (u 1 + ((d * (y 0 - u 0) - b * (y 1 - u 1)) / D) * c +
          ((-c * (y 0 - u 0) + a * (y 1 - u 1)) / D) * d) * D = y 1 * D := by
        rw [add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hD,
          mul_right_comm, div_mul_cancel₀ _ hD]
        dsimp only [D]; ring
      exact mul_right_cancel₀ hD hmul
  have h0 : Continuous (fun q : E2 => q 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun q : E2 => q 1) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const)
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact ((continuous_const.mul (h0.sub continuous_const)).sub
            (continuous_const.mul (h1.sub continuous_const))).div_const D
        · exact ((continuous_const.mul (h0.sub continuous_const)).add
            (continuous_const.mul (h1.sub continuous_const))).div_const D }

private lemma continuous_piecewise_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ)
    {f : X → Y} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact hfA.union_of_isClosed hfB hA hB

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 m T g hTne hTcard hTused hg
  -- Step 1: Restrict `g` to the 1-skeleton `GraphReal m (oneSkeleton T)` and apply `h1`.
  let ι₁ : GraphReal m (oneSkeleton T) → GeomReal m T := fun x =>
    ⟨x.1, x.2.1, x.2.2.1, by
      obtain ⟨u, v, huv, hsupp⟩ := x.2.2.2
      rcases huv with rfl | ⟨_, t, ht, hu, hv⟩
      · obtain ⟨t, ht, hu⟩ := hTused u
        exact ⟨t, ht, fun w hw => by
          rcases hsupp w hw with rfl | rfl <;> exact hu⟩
      · exact ⟨t, ht, fun w hw => by
          rcases hsupp w hw with rfl | rfl
          · exact hu
          · exact hv⟩⟩
  have hι₁_emb : Topology.IsEmbedding ι₁ := by
    have hcomp : (Subtype.val : GeomReal m T → Fin m → ℝ) ∘ ι₁ = Subtype.val := rfl
    exact (Topology.IsEmbedding.of_comp (f := ι₁) (g := Subtype.val)
      (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      (hcomp ▸ Topology.IsEmbedding.subtypeVal))
  obtain ⟨H, p, hHp⟩ := h1 m (oneSkeleton T) (g ∘ ι₁) (hg.comp hι₁_emb)
  let g₀ : GeomReal m T → E2 := H ∘ g
  have hg₀_emb : Topology.IsEmbedding g₀ := H.isEmbedding.comp hg
  have hg₀_cont : Continuous g₀ := hg₀_emb.continuous
  have hg₀_inj : Function.Injective g₀ := hg₀_emb.injective
  have hg₀_skel : ∀ (x : GeomReal m T) (u v : Fin m),
      (u = v ∨ (oneSkeleton T).Adj u v) → (∀ w, x.1 w ≠ 0 → w = u ∨ w = v) →
      g₀ x = affineMap (T := T) p x := by
    intro x u v huv hsupp
    let y : GraphReal m (oneSkeleton T) := ⟨x.1, x.2.1, x.2.2.1, ⟨u, v, huv, hsupp⟩⟩
    have hιy : ι₁ y = x := Subtype.ext rfl
    have := hHp y
    simpa [g₀, hιy, affineMap, y] using this
  -- Step 2: For each triangle `t ∈ T`, `p` is affinely independent on `t` and `g₀` maps `simplexSet t`
  -- onto `affineMap p '' simplexSet t`.
  have htri_prop : ∀ t ∈ T,
      g₀ '' {x : GeomReal m T | ∀ v, x.1 v ≠ 0 → v ∈ t} =
        affineMap (T := T) p '' {x : GeomReal m T | ∀ v, x.1 v ≠ 0 → v ∈ t} ∧
      Set.InjOn (affineMap (T := T) p) {x : GeomReal m T | ∀ v, x.1 v ≠ 0 → v ∈ t} ∧
      ∀ x : GeomReal m T, (∀ v, x.1 v ≠ 0 → v ∈ t) →
        ((∀ v ∈ t, x.1 v ≠ 0) ↔
          ∀ y : GeomReal m T, (∀ v, y.1 v ≠ 0 → v ∈ t) →
            (∃ u v : Fin m, (u = v ∨ (oneSkeleton T).Adj u v) ∧ ∀ w, y.1 w ≠ 0 → w = u ∨ w = v) →
            g₀ x ≠ affineMap (T := T) p y) := by
    intro t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_three_eq (hTcard t ht)
    have hmk : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        ∃ x : GeomReal m T, x.1 u = a ∧ x.1 v = b ∧ x.1 w = c ∧
          ∀ z, z ≠ u → z ≠ v → z ≠ w → x.1 z = 0 := by
      intro a b c ha hb hc habc
      let f : Fin m → ℝ := fun z => if z = u then a else if z = v then b else if z = w then c else 0
      have hf0 : ∀ z, 0 ≤ f z := by
        intro z; dsimp only [f]; split_ifs <;> linarith
      have hfsum : ∑ z : Fin m, f z = 1 := by
        have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m)), f z = ∑ z : Fin m, f z := by
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          dsimp only [f]
          rw [if_neg hz.1, if_neg hz.2.1, if_neg hz.2.2]
        rw [← hsub, Finset.sum_insert (by simp [huv, huw]),
          Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
        dsimp only [f]
        rw [if_pos rfl, if_neg huv.symm, if_pos rfl, if_neg huw.symm, if_neg hvw.symm, if_pos rfl]
        linarith
      have hfsupp : ∀ z, f z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m)) := by
        intro z hz
        dsimp only [f] at hz
        by_cases hzu : z = u
        · simp [hzu]
        · by_cases hzv : z = v
          · simp [hzv]
          · by_cases hzw : z = w
            · simp [hzw]
            · rw [if_neg hzu, if_neg hzv, if_neg hzw] at hz
              exact absurd rfl hz
      refine ⟨⟨f, hf0, hfsum, ⟨{u, v, w}, ht, hfsupp⟩⟩, ?_, ?_, ?_, ?_⟩
      · dsimp only [f]; rw [if_pos rfl]
      · dsimp only [f]; rw [if_neg huv.symm, if_pos rfl]
      · dsimp only [f]; rw [if_neg huw.symm, if_neg hvw.symm, if_pos rfl]
      · intro z hzu hzv hzw; dsimp only [f]; rw [if_neg hzu, if_neg hzv, if_neg hzw]
    have haff_eval : ∀ x : GeomReal m T, (∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))) →
        affineMap (T := T) p x = x.1 u • p u + x.1 v • p v + x.1 w • p w := by
      intro x hx
      unfold affineMap
      have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m)), x.1 z • p z = ∑ z : Fin m, x.1 z • p z := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hx0 : x.1 z = 0 := by
          by_contra hne
          exact hz (hx z hne)
        simp [hx0]
      rw [← hsub, Finset.sum_insert (by simp [huv, huw]),
        Finset.sum_insert (by simp [hvw]), Finset.sum_singleton, add_assoc]
    have hsum_eval : ∀ x : GeomReal m T, (∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))) →
        x.1 u + x.1 v + x.1 w = 1 := by
      intro x hx
      have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m)), x.1 z = ∑ z : Fin m, x.1 z := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        by_contra hne
        exact hz (hx z hne)
      have hxsum : ∑ z : Fin m, x.1 z = 1 := x.2.2.1
      rw [Finset.sum_insert (by simp [huv, huw]),
        Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hsub
      linarith
    have hadj_uv : (oneSkeleton T).Adj u v := ⟨huv, {u, v, w}, ht, by simp, by simp⟩
    have hadj_uw : (oneSkeleton T).Adj u w := ⟨huw, {u, v, w}, ht, by simp, by simp⟩
    have hadj_vw : (oneSkeleton T).Adj v w := ⟨hvw, {u, v, w}, ht, by simp, by simp⟩
    have hbd_skel : ∀ x : GeomReal m T, (∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))) →
        (x.1 u = 0 ∨ x.1 v = 0 ∨ x.1 w = 0) →
        g₀ x = affineMap (T := T) p x := by
      intro x hx h0
      rcases h0 with hu0 | hv0 | hw0
      · exact hg₀_skel x v w (Or.inr hadj_vw) fun z hz => by
          have := hx z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hu0 hz
          · exact Or.inl rfl
          · exact Or.inr rfl
      · exact hg₀_skel x u w (Or.inr hadj_uw) fun z hz => by
          have := hx z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hv0 hz
          · exact Or.inr rfl
      · exact hg₀_skel x u v (Or.inr hadj_uv) fun z hz => by
          have := hx z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw0 hz
    have hdet : (p v 0 - p u 0) * (p w 1 - p u 1) - (p v 1 - p u 1) * (p w 0 - p u 0) ≠ 0 := by
      apply det2_ne_zero_of_inj_edges
      intro a b c ha hb hc habc h0 a' b' c' ha' hb' hc' habc' h0' heq
      obtain ⟨x, hxu, hxv, hxw, hxrest⟩ := hmk a b c ha hb hc habc
      obtain ⟨y, hyu, hyv, hyw, hyrest⟩ := hmk a' b' c' ha' hb' hc' habc'
      have hx_supp : ∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m)) := by
        intro z hz
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hz (hxrest z hnot.1 hnot.2.1 hnot.2.2)
      have hy_supp : ∀ z, y.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m)) := by
        intro z hz
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hz (hyrest z hnot.1 hnot.2.1 hnot.2.2)
      have hgx : g₀ x = a • p u + b • p v + c • p w := by
        rw [hbd_skel x hx_supp (by rwa [hxu, hxv, hxw]), haff_eval x hx_supp, hxu, hxv, hxw]
      have hgy : g₀ y = a' • p u + b' • p v + c' • p w := by
        rw [hbd_skel y hy_supp (by rwa [hyu, hyv, hyw]), haff_eval y hy_supp, hyu, hyv, hyw]
      have hxy : x = y := hg₀_inj (hgx.trans (heq.trans hgy.symm))
      exact ⟨by rw [← hxu, ← hyu, hxy], by rw [← hxv, ← hyv, hxy], by rw [← hxw, ← hyw, hxy]⟩
    let A := affineTriHomeo (p u) (p v) (p w) hdet
    let σ : stdTriangle → GeomReal m T := fun q =>
      ⟨fun z => if z = u then 1 - q.1 0 - q.1 1 else if z = v then q.1 0 else if z = w then q.1 1 else 0,
        fun z => by
          dsimp only
          split_ifs
          · linarith [q.2.2.2]
          · exact q.2.1
          · exact q.2.2.1
          · exact le_rfl,
        by
          let f : Fin m → ℝ := fun z =>
            if z = u then 1 - q.1 0 - q.1 1 else if z = v then q.1 0 else if z = w then q.1 1 else 0
          have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m)), f z = ∑ z : Fin m, f z := by
            refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            dsimp only [f]
            rw [if_neg hz.1, if_neg hz.2.1, if_neg hz.2.2]
          change ∑ z : Fin m, f z = 1
          rw [← hsub, Finset.sum_insert (by simp [huv, huw]),
            Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
          dsimp only [f]
          rw [if_pos rfl, if_neg huv.symm, if_pos rfl, if_neg huw.symm, if_neg hvw.symm, if_pos rfl]
          ring,
        ⟨{u, v, w}, ht, fun z hz => by
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only at hz
          rw [if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2] at hz
          exact hz rfl⟩⟩
    have hσ_cont : Continuous σ := by
      have h0 : Continuous (fun q : stdTriangle => q.1 0) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val
      have h1 : Continuous (fun q : stdTriangle => q.1 1) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val
      refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
      by_cases hzu : z = u
      · simp only [if_pos hzu]
        exact (continuous_const.sub h0).sub h1
      · by_cases hzv : z = v
        · simp only [if_neg hzu, if_pos hzv]
          exact h0
        · by_cases hzw : z = w
          · simp only [if_neg hzu, if_neg hzv, if_pos hzw]
            exact h1
          · simp only [if_neg hzu, if_neg hzv, if_neg hzw]
            exact continuous_const
    have hσ_supp : ∀ q : stdTriangle, ∀ z, (σ q).1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m)) := by
      intro q z hz
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp only [σ] at hz
      rw [if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2] at hz
      exact hz rfl
    have hσ_eval : ∀ q : stdTriangle,
        (σ q).1 u = 1 - q.1 0 - q.1 1 ∧ (σ q).1 v = q.1 0 ∧ (σ q).1 w = q.1 1 := by
      intro q
      refine ⟨by dsimp [σ]; rw [if_pos rfl],
        by dsimp [σ]; rw [if_neg huv.symm, if_pos rfl],
        by dsimp [σ]; rw [if_neg huw.symm, if_neg hvw.symm, if_pos rfl]⟩
    have hσ_inj : Function.Injective σ := by
      intro q₁ q₂ h
      apply Subtype.ext
      apply e2_ext
      · have := congrArg (fun x : GeomReal m T => x.1 v) h
        rw [(hσ_eval q₁).2.1, (hσ_eval q₂).2.1] at this
        exact this
      · have := congrArg (fun x : GeomReal m T => x.1 w) h
        rw [(hσ_eval q₁).2.2, (hσ_eval q₂).2.2] at this
        exact this
    have hσ_range : Set.range σ = {x : GeomReal m T | ∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))} := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact hσ_supp q
      · intro hx
        have hsum := hsum_eval x hx
        let q : stdTriangle := ⟨WithLp.toLp 2 ![x.1 v, x.1 w],
          ⟨x.2.1 v, x.2.1 w, show x.1 v + x.1 w ≤ 1 by linarith [x.2.1 u]⟩⟩
        refine ⟨q, Subtype.ext (funext fun z => ?_)⟩
        dsimp only [σ, q]
        by_cases hzu : z = u
        · rw [hzu, if_pos rfl]; change 1 - x.1 v - x.1 w = x.1 u; linarith
        · by_cases hzv : z = v
          · rw [if_neg hzu, if_pos hzv, hzv]; rfl
          · by_cases hzw : z = w
            · rw [if_neg hzu, if_neg hzv, if_pos hzw, hzw]; rfl
            · rw [if_neg hzu, if_neg hzv, if_neg hzw]
              symm
              by_contra hne
              have := hx z hne
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> contradiction
    have haff_σ : ∀ q : stdTriangle, affineMap (T := T) p (σ q) = A q.1 := by
      intro q
      rw [haff_eval (σ q) (hσ_supp q), (hσ_eval q).1, (hσ_eval q).2.1, (hσ_eval q).2.2]
      change (1 - q.1 0 - q.1 1) • p u + q.1 0 • p v + q.1 1 • p w =
        p u + q.1 0 • (p v - p u) + q.1 1 • (p w - p u)
      apply e2_ext
      · change (1 - q.1 0 - q.1 1) * p u 0 + q.1 0 * p v 0 + q.1 1 * p w 0 =
          p u 0 + q.1 0 * (p v 0 - p u 0) + q.1 1 * (p w 0 - p u 0)
        ring
      · change (1 - q.1 0 - q.1 1) * p u 1 + q.1 0 * p v 1 + q.1 1 * p w 1 =
          p u 1 + q.1 0 * (p v 1 - p u 1) + q.1 1 * (p w 1 - p u 1)
        ring
    let φ : stdTriangle → E2 := fun q => A.symm (g₀ (σ q))
    have hφ_range : Set.range φ = stdTriangle := by
      refine range_eq_stdTriangle_of_inj_id_bdry φ
        (A.symm.continuous.comp (hg₀_cont.comp hσ_cont))
        (A.symm.injective.comp (hg₀_inj.comp hσ_inj)) fun q hq => ?_
      have h0 : (σ q).1 u = 0 ∨ (σ q).1 v = 0 ∨ (σ q).1 w = 0 := by
        rw [(hσ_eval q).1, (hσ_eval q).2.1, (hσ_eval q).2.2]
        rcases hq.2 with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl (by linarith)
      change A.symm (g₀ (σ q)) = q.1
      rw [hbd_skel (σ q) (hσ_supp q) h0, haff_σ q, A.symm_apply_apply]
    have himg_eq : g₀ '' {x : GeomReal m T | ∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))} =
        affineMap (T := T) p '' {x : GeomReal m T | ∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))} := by
      rw [← hσ_range, ← Set.range_comp, ← Set.range_comp]
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        have hmem : A.symm (g₀ (σ q)) ∈ stdTriangle := by
          rw [← hφ_range]
          exact ⟨q, rfl⟩
        refine ⟨⟨A.symm (g₀ (σ q)), hmem⟩, ?_⟩
        change affineMap (T := T) p (σ ⟨A.symm (g₀ (σ q)), hmem⟩) = g₀ (σ q)
        rw [haff_σ, A.apply_symm_apply]
      · rintro ⟨q, rfl⟩
        have hmem : q.1 ∈ Set.range φ := hφ_range.symm ▸ q.2
        obtain ⟨q', hq'⟩ := hmem
        refine ⟨q', ?_⟩
        change g₀ (σ q') = affineMap (T := T) p (σ q)
        rw [haff_σ]
        exact (A.symm_apply_eq.mp hq')
    have hinj_on : Set.InjOn (affineMap (T := T) p)
        {x : GeomReal m T | ∀ z, x.1 z ≠ 0 → z ∈ ({u, v, w} : Finset (Fin m))} := by
      intro x hx y hy hxy
      rw [← hσ_range] at hx hy
      obtain ⟨qx, rfl⟩ := hx
      obtain ⟨qy, rfl⟩ := hy
      rw [haff_σ qx, haff_σ qy] at hxy
      have hq : qx = qy := Subtype.ext (A.injective hxy)
      rw [hq]
    refine ⟨himg_eq, hinj_on, fun x hx => ?_⟩
    constructor
    · intro hall y hy hyskel heq
      have hgy : g₀ y = affineMap (T := T) p y := by
        obtain ⟨a, b, hab, hys⟩ := hyskel
        exact hg₀_skel y a b hab hys
      have hxy : x = y := hg₀_inj (heq.trans hgy.symm)
      subst hxy
      obtain ⟨a, b, _, hxs⟩ := hyskel
      have hu : u = a ∨ u = b := hxs u (hall u (by simp))
      have hv : v = a ∨ v = b := hxs v (hall v (by simp))
      have hw : w = a ∨ w = b := hxs w (hall w (by simp))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
        first | exact huv rfl | exact huw rfl | exact hvw rfl
    · intro hno z hz hxz
      have h0 : x.1 u = 0 ∨ x.1 v = 0 ∨ x.1 w = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl hxz
        · exact Or.inr (Or.inl hxz)
        · exact Or.inr (Or.inr hxz)
      have hskel : ∃ a b : Fin m, (a = b ∨ (oneSkeleton T).Adj a b) ∧
          ∀ c, x.1 c ≠ 0 → c = a ∨ c = b := by
        rcases h0 with hu0 | hv0 | hw0
        · refine ⟨v, w, Or.inr hadj_vw, fun c hc => ?_⟩
          have := hx c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hu0 hc
          · exact Or.inl rfl
          · exact Or.inr rfl
        · refine ⟨u, w, Or.inr hadj_uw, fun c hc => ?_⟩
          have := hx c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hv0 hc
          · exact Or.inr rfl
        · refine ⟨u, v, Or.inr hadj_uv, fun c hc => ?_⟩
          have := hx c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw0 hc
      exact hno x hx hskel (hbd_skel x hx h0)
  -- Step 3: Prove `affineMap (T := T) p` is globally injective on `GeomReal m T`.
  have hp_inj : Function.Injective (affineMap (T := T) p) := by
    intro x y hxy
    obtain ⟨tx, htx, hxs⟩ := x.2.2.2
    obtain ⟨ty, hty, hys⟩ := y.2.2.2
    have htx_img := (htri_prop tx htx).1
    have hty_img := (htri_prop ty hty).1
    have hx_mem : affineMap (T := T) p x ∈ g₀ '' {z : GeomReal m T | ∀ v, z.1 v ≠ 0 → v ∈ tx} := by
      rw [htx_img]; exact ⟨x, hxs, rfl⟩
    have hy_mem : affineMap (T := T) p y ∈ g₀ '' {z : GeomReal m T | ∀ v, z.1 v ≠ 0 → v ∈ ty} := by
      rw [hty_img]; exact ⟨y, hys, rfl⟩
    obtain ⟨x', hx's, hx'eq⟩ := hx_mem
    obtain ⟨y', hy's, hy'eq⟩ := hy_mem
    have hx'y' : x' = y' := hg₀_inj (hx'eq.trans (hxy.trans hy'eq.symm))
    subst hx'y'
    by_cases hfull : ∀ v ∈ tx, x'.1 v ≠ 0
    · have hsub : tx ⊆ ty := fun v hv => hy's v (hfull v hv)
      have hteq : tx = ty := Finset.eq_of_subset_of_card_le hsub
        (by rw [hTcard tx htx, hTcard ty hty])
      subst hteq
      exact (htri_prop tx htx).2.1 hxs hys hxy
    · push Not at hfull
      obtain ⟨v₀, hv₀t, hv₀x'⟩ := hfull
      have hskel_x' : ∃ a b : Fin m, (a = b ∨ (oneSkeleton T).Adj a b) ∧
          ∀ w, x'.1 w ≠ 0 → w = a ∨ w = b := by
        obtain ⟨u, v, w, huv, huw, hvw, htxeq⟩ := card_three_eq (hTcard tx htx)
        rw [htxeq] at hv₀t hx's htx
        have hadj_uv : (oneSkeleton T).Adj u v := ⟨huv, {u, v, w}, htx, by simp, by simp⟩
        have hadj_uw : (oneSkeleton T).Adj u w := ⟨huw, {u, v, w}, htx, by simp, by simp⟩
        have hadj_vw : (oneSkeleton T).Adj v w := ⟨hvw, {u, v, w}, htx, by simp, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀t
        rcases hv₀t with rfl | rfl | rfl
        · exact ⟨v, w, Or.inr hadj_vw, fun c hc => by
            have := hx's c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact absurd hv₀x' hc
            · exact Or.inl rfl
            · exact Or.inr rfl⟩
        · exact ⟨u, w, Or.inr hadj_uw, fun c hc => by
            have := hx's c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hv₀x' hc
            · exact Or.inr rfl⟩
        · exact ⟨u, v, Or.inr hadj_uv, fun c hc => by
            have := hx's c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hv₀x' hc⟩
      obtain ⟨a, b, hab, hsab⟩ := hskel_x'
      have haff_x' : affineMap (T := T) p x' = g₀ x' := (hg₀_skel x' a b hab hsab).symm
      have hx_eq : x = x' := (htri_prop tx htx).2.1 hxs hx's (hx'eq.symm.trans haff_x'.symm)
      have hy_eq : y = x' := (htri_prop ty hty).2.1 hys hy's (hy'eq.symm.trans haff_x'.symm)
      exact hx_eq.trans hy_eq.symm
  -- Step 4: Apply `h2` (straight-line triangulation completion) to `(m, T, p)`.
  obtain ⟨m', hm, T', outer, p', houter_card, houter_notmem, hsphere, hT_lift, hp'_ext, hp'_inj⟩ :=
    h2 m T p hTne hTcard hTused hp_inj
  -- Step 5: Assemble piecewise map `f' : GeomReal m' T' → E2` agreeing with `g₀` on `T`
  -- and with `affineMap p'` on `T' \ T`.
  let T_old : Finset (Finset (Fin m')) := T.image (Finset.image (Fin.castLE hm))
  let C_old : Set (GeomReal m' T') :=
    ⋃ t' ∈ T_old, {x' : GeomReal m' T' | ∀ v, x'.1 v ≠ 0 → v ∈ t'}
  let C_new : Set (GeomReal m' T') :=
    ⋃ t' ∈ T' \ T_old, {x' : GeomReal m' T' | ∀ v, x'.1 v ≠ 0 → v ∈ t'}
  have hCold_closed : IsClosed C_old :=
    T_old.finite_toSet.isClosed_biUnion fun t' _ => isClosed_simplexSet t'
  have hCnew_closed : IsClosed C_new :=
    (T' \ T_old).finite_toSet.isClosed_biUnion fun t' _ => isClosed_simplexSet t'
  have hC_cover : C_old ∪ C_new = Set.univ := by
    ext x'
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨t', ht', hsupp⟩ := x'.2.2.2
    by_cases hmem : t' ∈ T_old
    · left; exact mem_biUnion hmem hsupp
    · right; exact mem_biUnion (Finset.mem_sdiff.mpr ⟨ht', hmem⟩) hsupp
  have hCold_vanish : ∀ x' ∈ C_old, ∀ v : Fin m', ¬ v.val < m → x'.1 v = 0 := by
    intro x' hx' v hv
    obtain ⟨t', ht', hsupp⟩ := mem_iUnion₂.mp hx'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht'
    by_contra hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hsupp v hne)
    exact hv u.isLt
  have hCold_pull_sum : ∀ x' ∈ C_old, ∑ u : Fin m, x'.1 (Fin.castLE hm u) = 1 := by
    intro x' hx'
    have h1 : ∑ v ∈ Finset.univ.image (Fin.castLE hm), x'.1 v = ∑ v : Fin m', x'.1 v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      apply hCold_vanish x' hx' v
      intro hlt
      exact hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hxsum : ∑ v : Fin m', x'.1 v = 1 := x'.2.2.1
    rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)] at h1
    exact h1.trans hxsum
  have hCold_pull_supp : ∀ x' ∈ C_old, ∃ t ∈ T, ∀ u : Fin m, x'.1 (Fin.castLE hm u) ≠ 0 → u ∈ t := by
    intro x' hx'
    obtain ⟨t', ht', hsupp⟩ := mem_iUnion₂.mp hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    refine ⟨t, ht, fun u hu => ?_⟩
    obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp (Fin.castLE hm u) hu)
    exact (Fin.castLE_injective hm heq) ▸ hu'
  let pullOld : (x' : GeomReal m' T') → x' ∈ C_old → GeomReal m T := fun x' hx' =>
    ⟨fun u => x'.1 (Fin.castLE hm u), fun u => x'.2.1 _, hCold_pull_sum x' hx', hCold_pull_supp x' hx'⟩
  have haff_pull : ∀ (x' : GeomReal m' T') (hx' : x' ∈ C_old),
      affineMap (T := T) p (pullOld x' hx') = affineMap (T := T') p' x' := by
    intro x' hx'
    unfold affineMap pullOld
    have h1 : ∑ v ∈ Finset.univ.image (Fin.castLE hm), x'.1 v • p' v = ∑ v : Fin m', x'.1 v • p' v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      have hv0 : x'.1 v = 0 := hCold_vanish x' hx' v fun hlt =>
        hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hv0]
    rw [← h1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hp'_ext u]
  have hagree : ∀ (x' : GeomReal m' T') (hx' : x' ∈ C_old), x' ∈ C_new →
      g₀ (pullOld x' hx') = affineMap (T := T') p' x' := by
    intro x' hx' hx'new
    obtain ⟨t', ht'old, hsupp_old⟩ := mem_iUnion₂.mp hx'
    obtain ⟨s', hs'new, hsupp_new⟩ := mem_iUnion₂.mp hx'new
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'old
    have hs'T' : s' ∈ T' := (Finset.mem_sdiff.mp hs'new).1
    have hne : t.image (Fin.castLE hm) ≠ s' := fun h =>
      (Finset.mem_sdiff.mp hs'new).2 (h ▸ Finset.mem_image_of_mem _ ht)
    have hcard_t' : (t.image (Fin.castLE hm)).card = 3 := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), hTcard t ht]
    have hcard_s' : s'.card = 3 := hsphere.1 s' (Finset.mem_insert_of_mem hs'T')
    have hnot_sub : ¬ t.image (Fin.castLE hm) ⊆ s' := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_t', hcard_s']))
    obtain ⟨v₀, hv₀t', hv₀ns'⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨u₀, hu₀t, rfl⟩ := Finset.mem_image.mp hv₀t'
    have hu₀_zero : (pullOld x' hx').1 u₀ = 0 := by
      by_contra hne0
      exact hv₀ns' (hsupp_new (Fin.castLE hm u₀) hne0)
    have hp_supp : ∀ u, (pullOld x' hx').1 u ≠ 0 → u ∈ t := by
      intro u hu
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp_old (Fin.castLE hm u) hu)
      exact (Fin.castLE_injective hm heq) ▸ hu'
    obtain ⟨u, v, w, huv, huw, hvw, hteq⟩ := card_three_eq (hTcard t ht)
    rw [hteq] at hu₀t hp_supp ht
    have hadj_uv : (oneSkeleton T).Adj u v := ⟨huv, {u, v, w}, ht, by simp, by simp⟩
    have hadj_uw : (oneSkeleton T).Adj u w := ⟨huw, {u, v, w}, ht, by simp, by simp⟩
    have hadj_vw : (oneSkeleton T).Adj v w := ⟨hvw, {u, v, w}, ht, by simp, by simp⟩
    rw [← haff_pull x' hx']
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀t
    rcases hu₀t with rfl | rfl | rfl
    · exact hg₀_skel (pullOld x' hx') v w (Or.inr hadj_vw) fun c hc => by
        have := hp_supp c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact absurd hu₀_zero hc
        · exact Or.inl rfl
        · exact Or.inr rfl
    · exact hg₀_skel (pullOld x' hx') u w (Or.inr hadj_uw) fun c hc => by
        have := hp_supp c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu₀_zero hc
        · exact Or.inr rfl
    · exact hg₀_skel (pullOld x' hx') u v (Or.inr hadj_uv) fun c hc => by
        have := hp_supp c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hu₀_zero hc
  let f' : GeomReal m' T' → E2 := fun x' =>
    if hx' : x' ∈ C_old then g₀ (pullOld x' hx') else affineMap (T := T') p' x'
  have hf'_cont : Continuous f' := by
    refine continuous_piecewise_closed hCold_closed hCnew_closed hC_cover ?_ ?_
    · have hpull_cont : Continuous (fun x' : C_old => pullOld x'.1 x'.2) :=
        Continuous.subtype_mk
          (continuous_pi fun u => (continuous_apply (Fin.castLE hm u)).comp
            ((continuous_subtype_val : Continuous (Subtype.val : GeomReal m' T' → Fin m' → ℝ)).comp
              (continuous_subtype_val : Continuous (Subtype.val : C_old → GeomReal m' T')))) _
      have hcont_sub : Continuous (fun x' : C_old => g₀ (pullOld x'.1 x'.2)) :=
        hg₀_cont.comp hpull_cont
      rw [continuousOn_iff_continuous_restrict]
      refine hcont_sub.congr fun x' => ?_
      change g₀ (pullOld x'.1 x'.2) = f' x'.1
      dsimp only [f']
      rw [dif_pos x'.2]
    · refine (continuous_affineMap (T := T') p').continuousOn.congr fun x' hx' => ?_
      dsimp only [f']
      by_cases hmem : x' ∈ C_old
      · rw [dif_pos hmem]
        exact hagree x' hmem hx'
      · rw [dif_neg hmem]
  have hf'_inj : Function.Injective f' := by
    intro x' y' hxy
    by_cases hx : x' ∈ C_old
    · by_cases hy : y' ∈ C_old
      · dsimp only [f'] at hxy
        rw [dif_pos hx, dif_pos hy] at hxy
        have hp_eq : pullOld x' hx = pullOld y' hy := hg₀_inj hxy
        apply Subtype.ext
        funext v
        by_cases hv : v.val < m
        · have hv' : v = Fin.castLE hm ⟨v.val, hv⟩ := Fin.ext rfl
          rw [hv']
          exact congrArg (fun z : GeomReal m T => z.1 ⟨v.val, hv⟩) hp_eq
        · rw [hCold_vanish x' hx v hv, hCold_vanish y' hy v hv]
      · exfalso
        dsimp only [f'] at hxy
        rw [dif_pos hx, dif_neg hy] at hxy
        obtain ⟨t', ht'old, hsupp_old⟩ := mem_iUnion₂.mp hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'old
        have hp_supp : ∀ u, (pullOld x' hx).1 u ≠ 0 → u ∈ t := by
          intro u hu
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp_old (Fin.castLE hm u) hu)
          exact (Fin.castLE_injective hm heq) ▸ hu'
        have hmem_aff : g₀ (pullOld x' hx) ∈ affineMap (T := T) p '' {z : GeomReal m T | ∀ u, z.1 u ≠ 0 → u ∈ t} := by
          rw [← (htri_prop t ht).1]
          exact ⟨pullOld x' hx, hp_supp, rfl⟩
        obtain ⟨z, hzs, hzeq⟩ := hmem_aff
        let z' : GeomReal m' T' :=
          ⟨fun v => if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0,
            fun v => by dsimp only; split_ifs; exact z.2.1 _; exact le_rfl,
            by
              have h1 : ∑ v ∈ Finset.univ.image (Fin.castLE hm),
                    (if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0) =
                  ∑ v : Fin m', (if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
                have hnot : ¬ v.val < m := fun hlt =>
                  hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                exact dif_neg hnot
              rw [← h1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
              have h2 : ∑ u : Fin m, (if hv : (Fin.castLE hm u).val < m
                  then z.1 ⟨(Fin.castLE hm u).val, hv⟩ else 0) = ∑ u : Fin m, z.1 u := by
                refine Finset.sum_congr rfl fun u _ => ?_
                simp only [Fin.val_castLE, dif_pos u.isLt, Fin.eta]
              rw [h2, z.2.2.1],
            ⟨t.image (Fin.castLE hm), hT_lift t ht, fun v hv => by
              dsimp only at hv
              by_cases hlt : v.val < m
              · rw [dif_pos hlt] at hv
                exact Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, hzs _ hv, Fin.ext rfl⟩
              · exact absurd (dif_neg hlt) hv⟩⟩
        have hz'_old : z' ∈ C_old :=
          mem_biUnion (Finset.mem_image_of_mem _ ht) fun v hv => by
            dsimp only [z'] at hv
            by_cases hlt : v.val < m
            · rw [dif_pos hlt] at hv
              exact Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, hzs _ hv, Fin.ext rfl⟩
            · exact absurd (dif_neg hlt) hv
        have hz'_pull : pullOld z' hz'_old = z := by
          apply Subtype.ext; funext u
          change (if hv : (Fin.castLE hm u).val < m then z.1 ⟨(Fin.castLE hm u).val, hv⟩ else 0) = z.1 u
          simp only [Fin.val_castLE, dif_pos u.isLt, Fin.eta]
        have hz'_aff : affineMap (T := T') p' z' = affineMap (T := T') p' y' := by
          rw [← haff_pull z' hz'_old, hz'_pull, hzeq, hxy]
        exact hy (hp'_inj hz'_aff ▸ hz'_old)
    · by_cases hy : y' ∈ C_old
      · exfalso
        dsimp only [f'] at hxy
        rw [dif_neg hx, dif_pos hy] at hxy
        obtain ⟨t', ht'old, hsupp_old⟩ := mem_iUnion₂.mp hy
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'old
        have hp_supp : ∀ u, (pullOld y' hy).1 u ≠ 0 → u ∈ t := by
          intro u hu
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp_old (Fin.castLE hm u) hu)
          exact (Fin.castLE_injective hm heq) ▸ hu'
        have hmem_aff : g₀ (pullOld y' hy) ∈ affineMap (T := T) p '' {z : GeomReal m T | ∀ u, z.1 u ≠ 0 → u ∈ t} := by
          rw [← (htri_prop t ht).1]
          exact ⟨pullOld y' hy, hp_supp, rfl⟩
        obtain ⟨z, hzs, hzeq⟩ := hmem_aff
        let z' : GeomReal m' T' :=
          ⟨fun v => if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0,
            fun v => by dsimp only; split_ifs; exact z.2.1 _; exact le_rfl,
            by
              have h1 : ∑ v ∈ Finset.univ.image (Fin.castLE hm),
                    (if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0) =
                  ∑ v : Fin m', (if hv : v.val < m then z.1 ⟨v.val, hv⟩ else 0) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
                have hnot : ¬ v.val < m := fun hlt =>
                  hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                exact dif_neg hnot
              rw [← h1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
              have h2 : ∑ u : Fin m, (if hv : (Fin.castLE hm u).val < m
                  then z.1 ⟨(Fin.castLE hm u).val, hv⟩ else 0) = ∑ u : Fin m, z.1 u := by
                refine Finset.sum_congr rfl fun u _ => ?_
                simp only [Fin.val_castLE, dif_pos u.isLt, Fin.eta]
              rw [h2, z.2.2.1],
            ⟨t.image (Fin.castLE hm), hT_lift t ht, fun v hv => by
              dsimp only at hv
              by_cases hlt : v.val < m
              · rw [dif_pos hlt] at hv
                exact Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, hzs _ hv, Fin.ext rfl⟩
              · exact absurd (dif_neg hlt) hv⟩⟩
        have hz'_old : z' ∈ C_old :=
          mem_biUnion (Finset.mem_image_of_mem _ ht) fun v hv => by
            dsimp only [z'] at hv
            by_cases hlt : v.val < m
            · rw [dif_pos hlt] at hv
              exact Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, hzs _ hv, Fin.ext rfl⟩
            · exact absurd (dif_neg hlt) hv
        have hz'_pull : pullOld z' hz'_old = z := by
          apply Subtype.ext; funext u
          change (if hv : (Fin.castLE hm u).val < m then z.1 ⟨(Fin.castLE hm u).val, hv⟩ else 0) = z.1 u
          simp only [Fin.val_castLE, dif_pos u.isLt, Fin.eta]
        have hz'_aff : affineMap (T := T') p' z' = affineMap (T := T') p' x' := by
          rw [← haff_pull z' hz'_old, hz'_pull, hzeq, ← hxy]
        exact hx (hp'_inj hz'_aff ▸ hz'_old)
      · dsimp only [f'] at hxy
        rw [dif_neg hx, dif_neg hy] at hxy
        exact hp'_inj hxy
  have : CompactSpace (GeomReal m' T') := isCompact_geomReal m' T'
  have hf'_emb : Topology.IsEmbedding f' :=
    (hf'_cont.isClosedEmbedding hf'_inj).isEmbedding
  refine ⟨m', hm, T', outer, H.symm ∘ f', houter_card, houter_notmem, hsphere, hT_lift,
    H.symm.isEmbedding.comp hf'_emb, ?_⟩
  intro x x' hmatch hzero
  obtain ⟨t, ht, hxs⟩ := x.2.2.2
  have hx'_old : x' ∈ C_old := by
    refine mem_biUnion (Finset.mem_image_of_mem _ ht) fun v hv => ?_
    by_cases hlt : v.val < m
    · have hv' : v = Fin.castLE hm ⟨v.val, hlt⟩ := Fin.ext rfl
      rw [hv'] at hv ⊢
      rw [hmatch ⟨v.val, hlt⟩] at hv
      exact Finset.mem_image_of_mem _ (hxs ⟨v.val, hlt⟩ hv)
    · exact absurd (hzero v hlt) hv
  have hpull_eq : pullOld x' hx'_old = x := Subtype.ext (funext hmatch)
  change H.symm (f' x') = g x
  dsimp only [f']
  rw [dif_pos hx'_old, hpull_eq]
  exact H.symm_apply_apply (g x)

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
