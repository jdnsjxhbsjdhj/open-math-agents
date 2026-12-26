import OMAReductions.R_wp_reinhardt_s_conjecture_R2

-- Credit: @bigdegenenergy

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture
open scoped Pointwise

namespace ReinhardtEllipse

private noncomputable def e : Module.Basis (Fin 2) ℝ E :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private theorem det_pair (u v : E) : |e.det ![u, v]| = covol u v := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  change |u 0 * v 1 - v 0 * u 1| = covol u v
  rw [covol, mul_comm (v 0)]

private theorem interior_translate (s : Set E) (v : E) :
    interior ((fun x => x + v) '' s) = (fun x => x + v) '' interior s :=
  ((Homeomorph.addRight v).image_interior s).symm

private theorem interior_affine (s : Set E) (c : E) (A : E ≃L[ℝ] E) :
    interior ((fun x => c + A x) '' s) = (fun x => c + A x) '' interior s :=
  ((A.toHomeomorph.trans (Homeomorph.addLeft c)).image_interior s).symm

private theorem volume_affine (s : Set E) (c : E) (A : E ≃L[ℝ] E) :
    volume ((fun x => c + A x) '' s) =
      ENNReal.ofReal |LinearMap.det (A : E →ₗ[ℝ] E)| * volume s := by
  rw [← Set.image_image]
  have h : MeasurableEmbedding (fun x : E => c + x) :=
    (Homeomorph.addLeft c).isClosedEmbedding.measurableEmbedding
  have hp := measurePreserving_add_left (volume : Measure E) c
  calc
    volume ((fun x => c + x) '' (A '' s)) = volume (A '' s) := by
      conv_lhs => rw [← hp.map_eq, h.map_apply, Set.preimage_image_eq _ h.injective]
    _ = _ := Measure.addHaar_image_continuousLinearEquiv volume A s

private theorem covol_affine (A : E ≃L[ℝ] E) (u v : E) :
    covol (A u) (A v) = |LinearMap.det (A : E →ₗ[ℝ] E)| * covol u v := by
  rw [← det_pair, ← det_pair]
  have h : (![A u, A v] : Fin 2 → E) = (A : E →ₗ[ℝ] E) ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h, Module.Basis.det_comp, abs_mul]

-- Blichfeldt's theorem bounds the area of the open packing cell by its covolume.
private theorem volume_interior_le (K : Set E) (u v : E) (hn : covol u v ≠ 0)
    (hp : Packs K u v) : volume (interior K) ≤ ENNReal.ofReal (covol u v) := by
  classical
  have hdet : e.det ![u, v] ≠ 0 := fun h => hn (by rw [← det_pair, h, abs_zero])
  have hb := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  let b : Module.Basis (Fin 2) ℝ E := Module.Basis.mk hb.1 (ge_of_eq hb.2)
  have hcoe : (b : Fin 2 → E) = ![u, v] := Module.Basis.coe_mk _ _
  let L := Submodule.span ℤ (Set.range b)
  have hvol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (covol u v) := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume)]
    have he : e.addHaar = (volume : Measure E) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume
    rw [← he, Measure.addHaar_parallelepiped, hcoe, det_pair]
  have : MeasurableVAdd L E := by
    constructor
    intro a
    exact measurable_subtype_coe.add_const a
  have : VAddInvariantMeasure L E (volume : Measure E) := by
    constructor
    intro a s hs
    exact (measurePreserving_add_left (volume : Measure E) (a : E)).measure_preimage hs.nullMeasurableSet
  by_contra! h
  rw [← hvol] at h
  obtain ⟨x, y, hxy, hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b volume) isOpen_interior.measurableSet.nullMeasurableSet h
  have hz : ((x - y : L) : E) ∈ lattice u v := by
    have hz' := (b.mem_span_iff_repr_mem ℤ ((x - y : L) : E)).mp (x - y).property
    obtain ⟨m, hm⟩ := hz' 0
    obtain ⟨n, hn'⟩ := hz' 1
    refine ⟨m, n, ?_⟩
    have hsum := b.sum_repr ((x - y : L) : E)
    rw [Fin.sum_univ_two, ← hm, ← hn'] at hsum
    simpa [show b 0 = u from congrFun hcoe 0, show b 1 = v from congrFun hcoe 1] using hsum.symm
  have hne : ((x - y : L) : E) ≠ 0 := by
    exact fun h0 => hxy (sub_eq_zero.mp (Subtype.ext h0))
  have hp' := hp _ hz hne
  rw [interior_translate, Set.disjoint_left] at hp'
  apply hd
  rw [Set.disjoint_left]
  intro z hx hy
  rcases hx with ⟨p, hp₀, hxp⟩
  rcases hy with ⟨q, hq₀, hyq⟩
  change (x : E) + p = z at hxp
  change (y : E) + q = z at hyq
  apply hp' hq₀
  refine ⟨p, hp₀, ?_⟩
  change p + ((x : E) - (y : E)) = q
  rw [← sub_eq_zero]
  calc
    p + ((x : E) - (y : E)) - q = ((x : E) + p) - ((y : E) + q) := by abel
    _ = 0 := by rw [hxp, hyq, sub_self]

private noncomputable def u : E := WithLp.toLp 2 ![2, 0]
private noncomputable def v : E := WithLp.toLp 2 ![1, Real.sqrt 3]

private theorem tri_covol : covol u v = 2 * Real.sqrt 3 := by
  change |2 * Real.sqrt 3 - 0 * 1| = _
  rw [zero_mul, sub_zero, abs_of_nonneg (by positivity)]

private theorem tri_length (w : E) (hw : w ∈ lattice u v) (hn : w ≠ 0) : 2 ≤ ‖w‖ := by
  obtain ⟨m, n, rfl⟩ := hw
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h
    exact hn (by simp [h.1, h.2])
  have hs : (0 : ℤ) < m ^ 2 + m * n + n ^ 2 := by
    rcases hmn with hm | hn'
    · have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
      nlinarith [sq_nonneg (m + 2*n)]
    · have h2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn'
      nlinarith [sq_nonneg (2*m + n)]
  have hi : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := by omega
  have hr : (1 : ℝ) ≤ (m : ℝ)^2 + (m : ℝ)*(n : ℝ) + (n : ℝ)^2 := by exact_mod_cast hi
  have hsq := EuclideanSpace.real_norm_sq_eq ((m : ℝ) • u + (n : ℝ) • v)
  rw [Fin.sum_univ_two] at hsq
  change ‖(m : ℝ) • u + (n : ℝ) • v‖ ^ 2 =
    ((m : ℝ)*2 + (n : ℝ)*1)^2 + ((m : ℝ)*0 + (n : ℝ)*Real.sqrt 3)^2 at hsq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq' : ‖(m : ℝ) • u + (n : ℝ) • v‖ ^ 2 =
      4 * ((m : ℝ)^2 + (m : ℝ)*(n : ℝ) + (n : ℝ)^2) := by
    rw [hsq, mul_zero, zero_add, mul_pow, hs3]
    ring
  nlinarith [norm_nonneg ((m : ℝ) • u + (n : ℝ) • v)]

private theorem tri_packs (c : E) (A : E ≃L[ℝ] E) :
    Packs ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) (A u) (A v) := by
  intro w hw hn
  obtain ⟨m, n, rfl⟩ := hw
  let t : E := (m : ℝ) • u + (n : ℝ) • v
  have ht : A t = (m : ℝ) • A u + (n : ℝ) • A v := by simp [t]
  rw [← ht] at hn ⊢
  have hl := tri_length t ⟨m, n, rfl⟩ (fun he => hn (by simp [he]))
  rw [interior_translate, interior_affine, interior_closedBall', Set.disjoint_left]
  intro x hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨z, ⟨q, hq, rfl⟩, he⟩ := hy
  have hpq : q + t = p := A.injective (by
    rw [map_add]
    exact add_left_cancel (a := c) (by simpa only [add_assoc] using he))
  have hnorm : ‖t‖ ≤ ‖p‖ + ‖q‖ := by
    have h : t = p - q := by rw [← hpq]; abel
    rw [h]
    exact norm_sub_le _ _
  simp only [Metric.mem_ball, dist_zero_right] at hp hq
  linarith

end ReinhardtEllipse

open ReinhardtEllipse in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_wp_reinhardt_s_conjecture_R2.H1 := by
  intro c A
  let K := (fun x => c + A x) '' Metric.closedBall (0 : E) 1
  let D := |LinearMap.det (A : E →ₗ[ℝ] E)|
  have hD : 0 < D := abs_pos.mpr (by
    rw [← LinearEquiv.coe_det A.toLinearEquiv]
    exact Units.ne_zero _)
  have hball : volume K = ENNReal.ofReal D * ENNReal.ofReal Real.pi := by
    rw [show volume K = _ from volume_affine _ _ _, EuclideanSpace.volume_closedBall_fin_two]
    simp [D]
  have hopen : volume (interior K) = volume K := by
    dsimp only [K]
    rw [interior_affine, interior_closedBall', volume_affine, hball,
      EuclideanSpace.volume_ball_fin_two]
    simp [D]
  have area : (volume K).toReal = D * Real.pi := by
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  change Real.pi / (2 * Real.sqrt 3) ≤ latticePackingDensity K
  unfold latticePackingDensity
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro δ ⟨b₁, b₂, hn, hp, rfl⟩
    have hc : 0 < covol b₁ b₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    have hh := volume_interior_le K b₁ b₂ hn hp
    rw [hopen] at hh
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal hc.le] at hle
    exact (div_le_one hc).2 hle
  · refine ⟨A u, A v, ?_, tri_packs c A, ?_⟩
    · rw [covol_affine, tri_covol]
      exact ne_of_gt (mul_pos hD (by positivity))
    · rw [area, covol_affine, tri_covol]
      exact (mul_div_mul_left _ _ hD.ne').symm
