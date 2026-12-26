import OMAStatements.S_mo_221591

-- After the section argument of @yxchen-leo, with the hyperplane projection
-- inequality of Omri Abas, arXiv 2612.37526, Theorem 6. Statement by @deepqntm.
namespace OMA.R_mo_221591_R2

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
open OMA.S_mo_221591 (meanCurvature)

-- Petty's inverse moment for bounded open sets, including the rank one endpoint.
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ),
    Module.finrank ℝ E = k + 1 →
    ∀ A : Set E, IsOpen A → Bornology.IsBounded A → A.Nonempty →
    let ρ := (volume : Measure E).toSphere
    let P := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1)
    Integrable P ρ ∧ Integrable (fun u => (P u)⁻¹ ^ (k + 1)) ρ ∧
      average ρ (fun u => (P u)⁻¹ ^ (k + 1)) ≤
        (volume.real A / volume.real (Metric.ball (0 : E) 1))⁻¹ ^ k

-- Last exit on oriented lines, with the cosine density normalized at each point.
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
    let A := {x | φ x < 0}
    let Z := φ ⁻¹' {0}
    let σ : Measure E := μH[(n : ℝ) - 1]
    Bornology.IsBounded A → A.Nonempty → IsCompact Z → σ Z < ⊤ →
    let ρ := (volume : Measure E).toSphere
    let S := σ.real (Metric.sphere (0 : E) 1)
    let V := fun x : E =>
      let w := fun u : Metric.sphere (0 : E) 1 => max (fderiv ℝ φ x (u : E)) 0
      (∫ u in {u : Metric.sphere (0 : E) 1 | ∀ t : ℝ, 0 < t → 0 ≤ φ (x + t • (u : E))},
        w u ∂ρ) / (∫ u, w u ∂ρ)
    let P := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1)
    S * average ρ P ≤ ∫ x in Z, V x ∂σ

-- The mass and signed curvature of the omitted parts of planar sections.
-- This statement has neither an exterior radius nor a volume normalization.
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
    let A := {x | φ x < 0}
    let Z := φ ⁻¹' {0}
    let σ : Measure E := μH[(n : ℝ) - 1]
    Bornology.IsBounded A → A.Nonempty → IsCompact Z → σ Z < ⊤ →
    let ρ := (volume : Measure E).toSphere
    let S := σ.real (Metric.sphere (0 : E) 1)
    let V := fun x : E =>
      let w := fun u : Metric.sphere (0 : E) 1 => max (fderiv ℝ φ x (u : E)) 0
      (∫ u in {u : Metric.sphere (0 : E) 1 | ∀ t : ℝ, 0 < t → 0 ≤ φ (x + t • (u : E))},
        w u ∂ρ) / (∫ u, w u ∂ρ)
    let B := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      let T := K.orthogonalProjectionOnto '' A
      average (volume : Measure K).toSphere (fun v =>
        let L := (ℝ ∙ (v : K))ᗮ
        volume.real (L.orthogonalProjectionOnto '' T) / volume.real (Metric.ball (0 : L) 1))
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let p := fun (x : E) (i : Fin n) =>
      e i - (gradient φ x i / ‖gradient φ x‖ ^ 2) • gradient φ x
    Integrable B ρ ∧ ∃ γ : Measure (E × E), IsFiniteMeasure γ ∧
      (∀ᵐ z ∂γ, φ z.1 = 0 ∧ fderiv ℝ φ z.1 z.2 = 0 ∧ ‖z.2‖ = 1) ∧
      γ.real Set.univ + (∫ x in Z, V x ∂σ) ≤ σ.real Z ∧
      ((n : ℝ) - 1) * (S * average ρ B +
        ∫ z, fderiv ℝ (fderiv ℝ φ) z.1 z.2 z.2 / ‖gradient φ z.1‖ ∂γ) ≤
        ∫ x in Z, (∑ i, fderiv ℝ (fderiv ℝ φ) x (p x i) (p x i)) / ‖gradient φ x‖ ∂σ

section Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- If the second derivative were negative there would be a local maximum too.
lemma second_nonneg_at_min {f g : ℝ → ℝ} {b : ℝ}
    (hm : IsLocalMin f 0) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g b 0) : 0 ≤ b := by
  have hfg : deriv f = g := funext fun t => (hf t).deriv
  have hdd : deriv (deriv f) 0 = b := by rw [hfg, hg.deriv]
  by_contra! hb
  have hM : IsLocalMax f 0 :=
    isLocalMax_of_deriv_deriv_neg (hdd.trans_lt hb) hm.deriv_eq_zero (hf 0).continuousAt
  have hlo : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t := hm
  have hhi : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hM
  have he : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => f 0) := by
    filter_upwards [hlo, hhi] with t ht ht' using le_antisymm ht' ht
  have hz : deriv (deriv f) 0 = 0 := by
    rw [he.deriv.deriv_eq]
    simp
  exact hb.ne (hdd.symm.trans hz)

-- A strict quadratic displacement towards the center puts the arc in the ball.
lemma inside_arc {φ : E → ℝ} {x d v : E} {r a : ℝ}
    (hx : φ x = 0) (hr : 0 < r) (hd : ‖d‖ = r)
    (hb : ∀ y ∈ Metric.ball (x + d) r, 0 ≤ φ y)
    (hv : inner ℝ d v = 0) (ha : ‖v‖ ^ 2 / (2 * r ^ 2) < a) :
    IsLocalMin (fun t : ℝ => φ (x + t • v + (t ^ 2 * a) • d)) 0 := by
  have hgap : ‖v‖ ^ 2 < 2 * a * r ^ 2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * r ^ 2)).mp ha]
  have hc : Continuous (fun t : ℝ => t ^ 2 * a ^ 2 * r ^ 2 + ‖v‖ ^ 2) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * a ^ 2 * r ^ 2 + ‖v‖ ^ 2 < 2 * a * r ^ 2 :=
    (hc.tendsto 0).eventually (eventually_lt_nhds (by simpa using hgap))
  change ∀ᶠ t in 𝓝 (0 : ℝ),
    φ (x + (0 : ℝ) • v + ((0 : ℝ) ^ 2 * a) • d) ≤ φ (x + t • v + (t ^ 2 * a) • d)
  filter_upwards [hnear] with t ht
  by_cases h0 : t = 0
  · subst t
    exact le_rfl
  have he0 : x + (0 : ℝ) • v + ((0 : ℝ) ^ 2 * a) • d = x := by simp
  rw [he0, hx]
  apply hb
  rw [Metric.mem_ball, dist_eq_norm_sub]
  have he : x + t • v + (t ^ 2 * a) • d - (x + d) =
      (t ^ 2 * a - 1) • d + t • v := by
    rw [sub_smul, one_smul]
    abel
  rw [he]
  have hs : ‖(t ^ 2 * a - 1) • d + t • v‖ ^ 2 < r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hd]
    linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero h0)]
  exact lt_of_not_ge fun h => hs.not_ge (pow_le_pow_left₀ hr.le h 2)

lemma arc_contact {φ : E → ℝ} {x d v : E} {r a : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hx : φ x = 0) (hr : 0 < r) (hd : ‖d‖ = r)
    (hb : ∀ y ∈ Metric.ball (x + d) r, 0 ≤ φ y)
    (hv : inner ℝ d v = 0) (ha : ‖v‖ ^ 2 / (2 * r ^ 2) < a) :
    fderiv ℝ φ x v = 0 ∧
      0 ≤ fderiv ℝ (fderiv ℝ φ) x v v + 2 * a * fderiv ℝ φ x d := by
  let q := fun t : ℝ => x + t • v + (t ^ 2 * a) • d
  let u := fun t : ℝ => v + (2 * t * a) • d
  have hq (t : ℝ) : HasDerivAt q (u t) t := by
    have h₁ : HasDerivAt (fun z : ℝ => x + z • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have h₂ : HasDerivAt (fun z : ℝ => z ^ 2 * a) (2 * t * a) t := by
      simpa using ((hasDerivAt_id' t).fun_pow 2).mul_const a
    exact h₁.add (h₂.smul_const d)
  have hu : HasDerivAt u ((2 * a) • d) 0 := by
    have h : HasDerivAt (fun z : ℝ => 2 * z * a) (2 * a) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const a
    exact (h.smul_const d).const_add v
  have hmin : IsLocalMin (φ ∘ q) 0 := inside_arc hx hr hd hb hv ha
  obtain ⟨h₁, h₂⟩ := contDiff_infty_iff_fderiv.mp hφ
  have hcomp (t : ℝ) : HasDerivAt (φ ∘ q) (fderiv ℝ φ (q t) (u t)) t :=
    (h₁ (q t)).hasFDerivAt.comp_hasDerivAt t (hq t)
  have hD := ((contDiff_infty_iff_fderiv.mp h₂).1 (q 0)).hasFDerivAt.comp_hasDerivAt 0 (hq 0)
  constructor
  · simpa [q, u] using hmin.hasDerivAt_eq_zero (hcomp 0)
  · simpa [Function.comp_def, q, u, map_smul, smul_eq_mul] using
      second_nonneg_at_min hmin hcomp (hD.clm_apply hu)

-- The radial direction is determined by first contact, without a chart of the level set.
lemma tangent_orthogonal {L : E →L[ℝ] ℝ} {d v : E}
    (hL : L ≠ 0) (hd : 0 < ‖d‖)
    (h : ∀ w, inner ℝ d w = 0 → L w = 0) (hv : L v = 0) :
    inner ℝ d v = 0 := by
  have he (w : E) : ‖d‖ ^ 2 * L w = inner ℝ d w * L d := by
    have hw := h ((‖d‖ ^ 2) • w - inner ℝ d w • d) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring)
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hw
  have hnd : L d ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro w
    have ht := he w
    rw [hz, mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hd.ne')
  have ht := (he v).symm
  rw [hv, mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right hnd

lemma regular_gradient [CompleteSpace E] {φ : E → ℝ} {x : E}
    (h : fderiv ℝ φ x ≠ 0) : gradient φ x ≠ 0 := by
  intro hz
  apply h
  rw [← toDual_gradient, hz, map_zero]

lemma tangent_curvature_lower [CompleteSpace E] {φ : E → ℝ} {x v : E} {r : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hx : φ x = 0) (hreg : fderiv ℝ φ x ≠ 0)
    (hr : 0 < r) (hball : ∃ c, dist c x = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y)
    (hv : fderiv ℝ φ x v = 0) :
    -(‖v‖ ^ 2 / r) ≤ fderiv ℝ (fderiv ℝ φ) x v v / ‖gradient φ x‖ := by
  obtain ⟨c, hc, hb⟩ := hball
  let d := c - x
  have hd : ‖d‖ = r := by simpa only [dist_eq_norm_sub] using hc
  have he : x + d = c := by
    dsimp [d]
    abel
  rw [← he] at hb
  have ht : inner ℝ d v = 0 := by
    refine tangent_orthogonal hreg (hr.trans_eq hd.symm) ?_ hv
    intro w hw
    exact (arc_contact hφ hx hr hd hb hw (lt_add_one _)).1
  let b := ‖v‖ ^ 2 / (2 * r ^ 2)
  let F := fun a : ℝ => fderiv ℝ (fderiv ℝ φ) x v v + 2 * a * fderiv ℝ φ x d
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hlim : 0 ≤ F b := by
    apply ge_of_tendsto (hF.continuousWithinAt (s := Set.Ioi b) (x := b))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (arc_contact hφ hx hr hd hb ht ha).2
  have hub : fderiv ℝ φ x d ≤ ‖gradient φ x‖ * r := by
    simpa only [inner_gradient_left, hd] using real_inner_le_norm (gradient φ x) d
  have hb0 : 0 ≤ b := by
    unfold b
    positivity
  have hu : 2 * b * fderiv ℝ φ x d ≤ ‖v‖ ^ 2 / r * ‖gradient φ x‖ := by
    refine (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ 2 * b)).trans_eq ?_
    unfold b
    field_simp <;> ring
  rw [le_div_iff₀ (norm_pos_iff.mpr (regular_gradient hreg))]
  unfold F at hlim
  linarith only [hlim, hu]

end Contact

section Trace

variable {n : ℕ}

-- The projected coordinate vectors need not be linearly independent.
-- Contracting a bilinear form against them removes exactly one normal term.
lemma frame_trace {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let p := fun i : Fin n => e i - (g i / ‖g‖ ^ 2) • g
    (∑ i, B (p i) (p i)) = (∑ i, B (e i) (e i)) - B g g / ‖g‖ ^ 2 := by
  intro e p
  have he : ∑ i, g i • e i = g := e.sum_repr g
  have hne : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  have hp : ∑ i, g i • p i = 0 := by
    calc
      _ = (∑ i, g i • e i) - (∑ i, g i ^ 2 / ‖g‖ ^ 2) • g := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [p]
        rw [smul_sub, smul_smul, ← mul_div_assoc, ← pow_two]
      _ = 0 := by
        rw [he, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self hne,
          one_smul, sub_self]
  have act (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
      L (p i) = L (e i) - g i * L g / ‖g‖ ^ 2 := by
    dsimp only [p]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_eq_mul_div]
  have contract (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (v : Fin n → EuclideanSpace ℝ (Fin n)) :
      (∑ i, g i * L (v i) / ‖g‖ ^ 2) = L (∑ i, g i • v i) / ‖g‖ ^ 2 := by
    rw [map_sum, Finset.sum_div]
    simp only [map_smul, smul_eq_mul]
  calc
    _ = (∑ i, B (e i) (e i)) - (∑ i, g i * B.flip g (e i) / ‖g‖ ^ 2) -
        (∑ i, g i * B g (p i) / ‖g‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = B (e i) (p i) - g i * B g (p i) / ‖g‖ ^ 2 := act (B.flip (p i)) i
        _ = _ := congrArg (fun a => a - g i * B g (p i) / ‖g‖ ^ 2) (act (B (e i)) i)
    _ = _ := by
      rw [contract (B.flip g) e, contract (B g) p, he, hp, map_zero, zero_div,
        sub_zero, ContinuousLinearMap.flip_apply]

lemma trace_curvature {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : fderiv ℝ φ x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let p := fun i : Fin n => e i - (gradient φ x i / ‖gradient φ x‖ ^ 2) • gradient φ x
    (∑ i, fderiv ℝ (fderiv ℝ φ) x (p i) (p i)) / ‖gradient φ x‖ =
      meanCurvature φ x := by
  intro e p
  let B := fderiv ℝ (fderiv ℝ φ) x
  have ht : (∑ i, B (p i) (p i)) =
      (∑ i, B (e i) (e i)) - B (gradient φ x) (gradient φ x) / ‖gradient φ x‖ ^ 2 :=
    frame_trace (regular_gradient h) B
  have hg := norm_ne_zero_iff.mpr (regular_gradient h)
  change (∑ i, B (p i) (p i)) / ‖gradient φ x‖ = _
  rw [ht]
  unfold meanCurvature
  simp only [B, e, EuclideanSpace.basisFun_apply]
  field_simp <;> ring

-- An unconditional consequence, useful even without any projection inequality.
lemma shifted_curvature_nonneg {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hx : φ x = 0) (hreg : fderiv ℝ φ x ≠ 0) (hr : 0 < r)
    (hball : ∃ c, dist c x = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y) :
    0 ≤ meanCurvature φ x + ((n : ℝ) - 1) / r := by
  let g := gradient φ x
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let p := fun i : Fin n => e i - (g i / ‖g‖ ^ 2) • g
  have hg : g ≠ 0 := regular_gradient hreg
  have hne : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  have htan (i : Fin n) : fderiv ℝ φ x (p i) = 0 := by
    rw [← inner_gradient_left]
    change inner ℝ g (e i - (g i / ‖g‖ ^ 2) • g) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hne]
    exact sub_eq_zero.mpr (EuclideanSpace.inner_basisFun_real (Fin n) g i)
  have hnorm : (∑ i, ‖p i‖ ^ 2) = (n : ℝ) - 1 := by
    have ht : (∑ i, inner ℝ (p i) (p i)) =
        (∑ i, inner ℝ (e i) (e i)) - inner ℝ g g / ‖g‖ ^ 2 :=
      frame_trace hg (innerSL ℝ)
    simpa only [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hne] using ht
  have hsum : (∑ i : Fin n, -(‖p i‖ ^ 2 / r)) ≤
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (p i) (p i) / ‖gradient φ x‖ :=
    Finset.sum_le_sum fun i _ => tangent_curvature_lower hφ hx hreg hr hball (htan i)
  have ht : (∑ i, fderiv ℝ (fderiv ℝ φ) x (p i) (p i)) / ‖gradient φ x‖ =
      meanCurvature φ x := trace_curvature hreg
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div, hnorm, ht] at hsum
  linarith only [hsum]

end Trace

section Surface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma compact_level {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hbd : Bornology.IsBounded {x | φ x < 0}) : IsCompact (φ ⁻¹' {0}) := by
  refine hbd.isCompact_closure.of_isClosed_subset
    (isClosed_singleton.preimage hφ.continuous) ?_
  intro x hx
  change φ x = 0 at hx
  rw [mem_closure_iff_frequently]
  by_contra hn
  have hm : IsLocalMin φ x := by
    change ∀ᶠ y in 𝓝 x, φ x ≤ φ y
    rw [hx]
    exact (not_frequently.mp hn).mono fun y hy => le_of_not_gt hy
  exact hreg x hx hm.fderiv_eq_zero

lemma large_projection {g z : E} (hg : g ≠ 0)
    (h : |inner ℝ g z| ≤ ‖g‖ / 2 * ‖z‖) :
    ‖z‖ ≤ 2 * ‖(ℝ ∙ g)ᗮ.orthogonalProjectionOnto z‖ := by
  have hp := norm_pos_iff.mpr hg
  have hc : ‖(ℝ ∙ g).starProjection z‖ ≤ ‖z‖ / 2 := by
    rw [Submodule.starProjection_singleton ℝ, norm_smul, Real.norm_eq_abs]
    change |inner ℝ g z / ‖g‖ ^ 2| * ‖g‖ ≤ ‖z‖ / 2
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖g‖)]
    calc
      _ = |inner ℝ g z| / ‖g‖ := by field_simp <;> ring
      _ ≤ _ := (div_le_iff₀ hp).mpr (by linarith only [h])
  change ‖z‖ ≤ 2 * ‖(ℝ ∙ g)ᗮ.starProjection z‖
  rw [Submodule.starProjection_orthogonal_val]
  linarith only [hc, norm_sub_norm_le z ((ℝ ∙ g).starProjection z)]

lemma finite_projected_patch (K : Submodule ℝ E) {s : Set E}
    (hs : Bornology.IsBounded s)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y - z‖ ≤ 2 * ‖K.orthogonalProjectionOnto (y - z)‖) :
    μH[(Module.finrank ℝ K : ℝ)] s < ⊤ := by
  let P : s → K := fun y => K.orthogonalProjectionOnto (y : E)
  have hP : AntilipschitzWith 2 P := by
    apply AntilipschitzWith.of_le_mul_dist
    intro y z
    change dist (y : E) (z : E) ≤ ((2 : ℝ≥0) : ℝ) *
      dist (K.orthogonalProjectionOnto (y : E)) (K.orthogonalProjectionOnto (z : E))
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub K.orthogonalProjectionOnto]
    simpa using h y y.property z z.property
  have hd : 0 ≤ (Module.finrank ℝ K : ℝ) := Nat.cast_nonneg _
  have he := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl hd) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at he
  rw [he]
  refine (hP.le_hausdorffMeasure_image hd Set.univ).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · rw [ENNReal.rpow_natCast]
    exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  · have hsub : P '' Set.univ ⊆ K.orthogonalProjectionOnto '' s := by
      rintro _ ⟨y, _, rfl⟩
      exact ⟨y, y.property, rfl⟩
    exact (measure_mono hsub).trans_lt
      (K.lipschitzWith_orthogonalProjectionOnto.isBounded_image hs).measure_lt_top

lemma hyperplane_dimension {u : E} (hu : u ≠ 0) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ + 1 = Module.finrank ℝ E := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, add_comm] at h
  exact h

-- Use the strong derivative on a whole neighborhood, so the chord estimate is
-- uniform over all pairs of points in the patch.
lemma finite_level {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) (hk : IsCompact (φ ⁻¹' {0})) :
    μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) < ⊤ := by
  apply hk.measure_lt_top_of_nhdsWithin
  intro x hx
  have hg := regular_gradient (hreg x hx)
  let c : ℝ≥0 := ⟨‖gradient φ x‖ / 2, by positivity⟩
  have hc : 0 < c := show (0 : ℝ) < ‖gradient φ x‖ / 2 from
    half_pos (norm_pos_iff.mpr hg)
  have hd : HasStrictFDerivAt φ (fderiv ℝ φ x) x := hφ.hasStrictFDerivAt (by simp)
  obtain ⟨U, hU, happrox⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨(φ ⁻¹' {0}) ∩ U, inter_mem_nhdsWithin _ hU, ?_⟩
  have ed : (Module.finrank ℝ E : ℝ) - 1 =
      (Module.finrank ℝ (ℝ ∙ gradient φ x)ᗮ : ℝ) := by
    rw [← hyperplane_dimension hg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [ed]
  refine finite_projected_patch (ℝ ∙ gradient φ x)ᗮ
    (hk.isBounded.subset Set.inter_subset_left) ?_
  rintro y ⟨hy, hyU⟩ z ⟨hz, hzU⟩
  change φ y = 0 at hy
  change φ z = 0 at hz
  apply large_projection hg
  rw [inner_gradient_left]
  have hh := happrox y hyU z hzU
  rw [hy, hz, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hh
  exact hh

end Surface

lemma integrable_curvature {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact (φ ⁻¹' {0})) (hf : μH[(n : ℝ) - 1] (φ ⁻¹' {0}) < ⊤) :
    IntegrableOn (meanCurvature φ) (φ ⁻¹' {0}) μH[(n : ℝ) - 1] := by
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have hD := (contDiff_infty_iff_fderiv.mp hd).2.continuous
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hd.continuous
  have ht : Continuous (fun x => ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
    continuous_finsetSum _ fun i _ => (hD.clm_apply continuous_const).clm_apply continuous_const
  have hC : ContinuousOn (meanCurvature φ) (φ ⁻¹' {0}) := by
    unfold meanCurvature
    exact ((ht.mul (hg.norm.pow 2)).sub ((hD.clm_apply hg).clm_apply hg)).continuousOn.div
      (hg.norm.pow 3).continuousOn fun x hx =>
        pow_ne_zero _ (norm_ne_zero_iff.mpr (regular_gradient (hreg x hx)))
  exact hC.integrableOn_of_subset_isCompact hk hk.measurableSet Set.Subset.rfl hf.ne

section Averages

-- Two supporting lines are enough. No Jensen step for a concave positive power.
lemma reciprocal_support {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  refine le_of_mul_le_mul_left ?_ hx
  linarith only [sq_nonneg (x - 1), mul_inv_cancel₀ hx.ne']

lemma inverse_support {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (j : ℝ) + 1 ≤ j * x + x⁻¹ ^ j := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ x⁻¹ by linarith [inv_pos.mpr hx]) j
  have h' := mul_le_mul_of_nonneg_left (reciprocal_support hx) (by positivity : 0 ≤ (j : ℝ))
  linarith only [h, h']

lemma power_comparison {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ((k : ℝ) + 2) * x⁻¹ ^ k ≤ 2 + k * x⁻¹ ^ (k + 2) := by
  have h₀ : (1 + (k : ℝ) * (x - 1)) * x⁻¹ ^ k ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right
      (one_add_mul_sub_le_pow (show -1 ≤ x by linarith) k)
      (by positivity : 0 ≤ x⁻¹ ^ k)).trans_eq ?_
    rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
  have h₁ : 3 - 2 * x ≤ x⁻¹ ^ 2 := by
    linarith only [reciprocal_support hx, sq_nonneg (x⁻¹ - 1)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (k : ℝ) * x⁻¹ ^ k)
  rw [pow_add]
  linarith only [h₀, h₂]

lemma second_support {x y : ℝ} {k : ℕ} (hx : 0 < x)
    (h : ((k : ℝ) + 1) + 1 ≤ ((k : ℝ) + 1) * y + x⁻¹ ^ k) :
    ((k : ℝ) + 2) * ((k : ℝ) + 1) + k ≤
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * y + k * x⁻¹ ^ (k + 2) := by
  linarith only [power_comparison hx k,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ) + 2)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

lemma average_support {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a b : ℝ} (h : ∀ x, a + b ≤ a * f x + b * g x) :
    a + b ≤ a * average μ f + b * average μ g := by
  have hint := integral_mono (μ := μ) (integrable_const (a + b))
    ((hf.const_mul a).fun_add (hg.const_mul b)) h
  rw [integral_const, integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, smul_eq_mul] at hint
  refine le_of_mul_le_mul_left ?_ (measureReal_univ_pos (μ := μ))
  rw [mul_add (μ.real Set.univ) (a * _) (b * _),
    mul_left_comm (μ.real Set.univ) a, mul_left_comm (μ.real Set.univ) b]
  have hf' := measure_smul_average μ f
  have hg' := measure_smul_average μ g
  rw [smul_eq_mul] at hf' hg'
  rw [hf', hg']
  exact hint

lemma average_of_inverse_bound {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hm : average μ g ≤ 1)
    (h : ∀ x, a + b ≤ a * f x + b * g x) :
    1 ≤ average μ f := by
  refine le_of_mul_le_mul_left ?_ ha
  linarith only [average_support hf hg h, mul_le_mul_of_nonneg_left hm hb]

end Averages

section Shadows

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : Set E}

lemma unit_volume_positive (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (Metric.ball (0 : E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
    measure_ball_ne_top

lemma image_open (K : Submodule ℝ E) (ho : IsOpen A) :
    IsOpen (K.orthogonalProjectionOnto '' A) := by
  have hs : Function.Surjective K.orthogonalProjectionOnto :=
    fun y => ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  exact K.orthogonalProjectionOnto.isOpenMap hs A ho

lemma projection_positive (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (ha : A.Nonempty) (K : Submodule ℝ E) :
    0 < volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1) :=
  div_pos (ENNReal.toReal_pos ((image_open K ho).measure_pos volume (ha.image _)).ne'
    (K.lipschitzWith_orthogonalProjectionOnto.isBounded_image hb).measure_lt_top.ne)
    (unit_volume_positive K)

-- A lower supporting line at the ball for a single hyperplane projection.
lemma projection_support (h : H1) {k : ℕ} (hE : Module.finrank ℝ E = k + 1)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (ha : A.Nonempty) :
    let ρ := (volume : Measure E).toSphere
    let P := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1)
    ((k : ℝ) + 1) + 1 ≤ ((k : ℝ) + 1) * average ρ P +
      (volume.real A / volume.real (Metric.ball (0 : E) 1))⁻¹ ^ k := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  letI : NeZero (volume : Measure E).toSphere :=
    ⟨Measure.toSphere_ne_zero (volume : Measure E)⟩
  obtain ⟨hp, hi, hm⟩ := h E k hE A ho hb ha
  have hl := average_support hp hi (a := (k : ℝ) + 1) (b := 1) (by
    intro u
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using
      inverse_support (projection_positive ho hb ha (ℝ ∙ (u : E))ᗮ) (k + 1))
  rw [one_mul] at hl
  exact hl.trans (add_le_add le_rfl hm)

-- Apply the same hyperplane theorem inside each first projection. The common
-- inverse moment bounds the averages in both codimensions.
lemma two_shadows (h : H1) {k : ℕ} (hE : Module.finrank ℝ E = k + 2)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (ha : A.Nonempty)
    (hvol : volume A = volume (Metric.ball (0 : E) 1)) :
    let ρ := (volume : Measure E).toSphere
    let P := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1)
    let B := fun u : Metric.sphere (0 : E) 1 =>
      let K := (ℝ ∙ (u : E))ᗮ
      let T := K.orthogonalProjectionOnto '' A
      average (volume : Measure K).toSphere (fun v =>
        let L := (ℝ ∙ (v : K))ᗮ
        volume.real (L.orthogonalProjectionOnto '' T) / volume.real (Metric.ball (0 : L) 1))
    Integrable B ρ → 1 ≤ average ρ P ∧ 1 ≤ average ρ B := by
  intro ρ P B hB
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  letI : NeZero ρ := ⟨Measure.toSphere_ne_zero (volume : Measure E)⟩
  obtain ⟨hp, hi, hm⟩ := h E (k + 1) hE A ho hb ha
  have hnorm : volume.real A / volume.real (Metric.ball (0 : E) 1) = 1 := by
    have he : volume.real A = volume.real (Metric.ball (0 : E) 1) := by
      rw [measureReal_def, measureReal_def, hvol]
    rw [he, div_self (unit_volume_positive E).ne']
  rw [hnorm, inv_one, one_pow] at hm
  have hpos (u : Metric.sphere (0 : E) 1) : 0 < P u :=
    projection_positive ho hb ha (ℝ ∙ (u : E))ᗮ
  constructor
  · refine average_of_inverse_bound hp hi
      (show 0 < ((k + 2 : ℕ) : ℝ) by positivity) zero_le_one hm ?_
    intro u
    simpa only [one_mul] using inverse_support (hpos u) (k + 2)
  · refine average_of_inverse_bound hB hi
      (show 0 < ((k : ℝ) + 2) * ((k : ℝ) + 1) by positivity) (by positivity : 0 ≤ (k : ℝ)) hm ?_
    intro u
    let K := (ℝ ∙ (u : E))ᗮ
    have hdim : Module.finrank ℝ K = k + 1 :=
      Nat.add_right_cancel ((hyperplane_dimension (ne_zero_of_mem_unit_sphere u)).trans hE)
    apply second_support (hpos u)
    exact projection_support h hdim (image_open K ho)
      (K.lipschitzWith_orthogonalProjectionOnto.isBounded_image hb) (ha.image _)

end Shadows

-- A finite measure on unit tangents sees only a compact subset of E × E.
lemma omitted_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact (φ ⁻¹' {0})) {r : ℝ} (hr : 0 < r)
    (hball : ∀ x, φ x = 0 → ∃ c, dist c x = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y)
    {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hs : ∀ᵐ z ∂γ, φ z.1 = 0 ∧ fderiv ℝ φ z.1 z.2 = 0 ∧ ‖z.2‖ = 1) :
    γ.real Set.univ * (-(1 / r)) ≤
      ∫ z, fderiv ℝ (fderiv ℝ φ) z.1 z.2 z.2 / ‖gradient φ z.1‖ ∂γ := by
  let K := (φ ⁻¹' {0}) ×ˢ Metric.sphere (0 : E) 1
  let f := fun z : E × E => fderiv ℝ (fderiv ℝ φ) z.1 z.2 z.2 / ‖gradient φ z.1‖
  have hK : IsCompact K := hk.prod (isCompact_sphere _ _)
  have hu : ∀ᵐ z ∂γ, z ∈ K := by
    filter_upwards [hs] with z hz
    exact ⟨hz.1, Metric.mem_sphere.mpr (by rw [dist_zero_right, hz.2.2])⟩
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have hD := (contDiff_infty_iff_fderiv.mp hd).2.continuous
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp hd.continuous
  have hC : ContinuousOn f K := by
    have h₂ : Continuous (fun z : E × E => fderiv ℝ (fderiv ℝ φ) z.1 z.2 z.2) :=
      ((hD.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    exact h₂.continuousOn.div (hg.norm.comp continuous_fst).continuousOn
      fun z hz => norm_ne_zero_iff.mpr (regular_gradient (hreg z.1 hz.1))
  have hi : Integrable f γ := by
    have h := hC.integrableOn_compact (μ := γ) hK
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hu] at h
  have hlo : (fun _ => -(1 / r)) ≤ᵐ[γ] f := by
    filter_upwards [hs] with z hz
    have h := tangent_curvature_lower hφ hz.1 (hreg z.1 hz.1) hr (hball z.1 hz.1) hz.2.1
    rw [hz.2.2, one_pow] at h
    exact h
  have h := integral_mono_ae (integrable_const _) hi hlo
  rw [integral_const, smul_eq_mul] at h
  exact h

lemma balance {m r S P B V D C A I : ℝ}
    (hm : 0 ≤ m) (hr : 0 < r) (hS : 0 ≤ S) (hp : 1 ≤ P) (hb : 1 ≤ B)
    (hv : S * P ≤ V) (ha : D + V ≤ A)
    (hi : m * (S * B + C) ≤ I) (hc : D * (-(1 / r)) ≤ C) :
    (m + m / r) * S ≤ I + A * (m / r) := by
  have hd : D + S ≤ A := (add_le_add le_rfl ((le_mul_of_one_le_right hS hp).trans hv)).trans ha
  have ht : m * (S + C) ≤ I :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right hS hb) le_rfl) hm).trans hi
  have hx := mul_le_mul_of_nonneg_left hc hm
  have hy := mul_le_mul_of_nonneg_right hd (div_nonneg hm hr.le)
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [ht, hx, hy]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_221591.main := by
  intro h₁ h₂ h₃ n hn r hr φ hφ hreg hb hvol hball
  have ho : IsOpen {x | φ x < 0} := isOpen_lt hφ.continuous continuous_const
  have ha : {x | φ x < 0}.Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [hvol]
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
  have hk := compact_level hφ hreg hb
  have hf : μH[(n : ℝ) - 1] (φ ⁻¹' {0}) < ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using finite_level hφ hreg hk
  have hv := h₂ n hn φ hφ hreg hb ha hk hf
  obtain ⟨hint, γ, hγ, hs, hd, hi⟩ := h₃ n hn φ hφ hreg hb ha hk hf
  letI : IsFiniteMeasure γ := hγ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 2 + 2 := by
    rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hn]
  obtain ⟨hp, hq⟩ := two_shadows h₁ hdim ho hb ha hvol hint
  have hc := omitted_lower hφ hreg hk hr hball hs
  have hm : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hconst : IntegrableOn (fun _ => ((n : ℝ) - 1) / r) (φ ⁻¹' {0}) μH[(n : ℝ) - 1] :=
    integrableOn_const hf.ne
  rw [integral_add (integrable_curvature hφ hreg hk hf) hconst, setIntegral_const, smul_eq_mul]
  have hS : 0 ≤ (μH[(n : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_nonneg
  refine balance hm hr hS hp hq hv hd ?_ hc
  refine hi.trans_eq ?_
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  exact trace_curvature (hreg x hx)

end OMA.R_mo_221591_R2
