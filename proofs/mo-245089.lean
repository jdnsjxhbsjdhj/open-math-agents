import OMAStatements.S_mo_245089
import Mathlib

/-!
# Poincaré lemma for locally integrable weakly divergence-free vector fields on convex domains

We prove `OMA.S_mo_245089.main` using the averaged Poincaré homotopy operator.
Given an open convex set `Ω ⊆ ℝ³` (with `Ω = ∅` handled trivially by `g = 0`), choose a closed
ball `B = closedBall x₀ r ⊆ Ω` with `r > 0` and define
```
g x = (volume B).toReal⁻¹ • ∫ a in B, ∫ t in Icc 0 1, t • cross (f (a + t • (x - a))) (x - a).
```
Splitting the `t`-integral at `t = 1/2` gives a Jacobian lower bound of `1/8` on both halves
(changing variables in `a` for `t ≤ 1/2` and in `x` for `t ≥ 1/2`), yielding a uniform `L¹`
estimate on every compact `K ⊆ Ω`:
`∫⁻ x in K, ‖g x‖ₑ ≤ M(B, K) * ∫⁻ y in C, ‖f y‖ₑ`,
where `C` is the compact image of `B × K × [0, 1]` under `(a, x, t) ↦ a + t • (x - a)`.
For a `C¹` divergence-free field `h`, the curl of the kernel is the `t`-derivative of
`t² • h (a + t • (x - a))`, so coordinate integration by parts, Fubini, and the FTC give
`∫ ⟨h, Φ⟩ = ∫ ⟨P_B h, ∇ × Φ⟩`. For general `f ∈ L¹_loc(Ω)`, mollifying `C_δ.indicator f`
with a smooth compactly supported bump function produces `C¹` fields divergence-free on `C`
that converge to `f` in `L¹(C)`, and the uniform `L¹` bound passes the identity to the limit.
-/

namespace MO245089

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
open OMA.S_mo_245089 (partialDeriv dot grad curl IsWeaklyDivFree IsWeakCurlOf)

/-! ### Section 1: Algebraic and calculus helpers on `ℝ³` -/

/-- Projection onto coordinate `j : Fin 3` as a continuous linear map. -/
def proj3 (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j

/-- Standard cross product on `ℝ³`. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Classical divergence of a vector field on `ℝ³`. -/
noncomputable def div (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  partialDeriv 0 (fun y => f y 0) x +
  partialDeriv 1 (fun y => f y 1) x +
  partialDeriv 2 (fun y => f y 2) x

lemma norm_cross_le (u v : Fin 3 → ℝ) : ‖cross u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hu : ∀ j : Fin 3, |u j| ≤ ‖u‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
  have hv : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  fin_cases i <;> simp only [cross, Real.norm_eq_abs]
  · calc |u 1 * v 2 - u 2 * v 1|
        ≤ |u 1 * v 2| + |u 2 * v 1| := abs_sub _ _
      _ = |u 1| * |v 2| + |u 2| * |v 1| := by simp [abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> [exact hu _; exact hv _; exact hu _; exact hv _]
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  · calc |u 2 * v 0 - u 0 * v 2|
        ≤ |u 2 * v 0| + |u 0 * v 2| := abs_sub _ _
      _ = |u 2| * |v 0| + |u 0| * |v 2| := by simp [abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> [exact hu _; exact hv _; exact hu _; exact hv _]
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  · calc |u 0 * v 1 - u 1 * v 0|
        ≤ |u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
      _ = |u 0| * |v 1| + |u 1| * |v 0| := by simp [abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> [exact hu _; exact hv _; exact hu _; exact hv _]
      _ = 2 * ‖u‖ * ‖v‖ := by ring

lemma abs_dot_le (u v : Fin 3 → ℝ) : |dot u v| ≤ 3 * ‖u‖ * ‖v‖ := by
  have hu : ∀ j : Fin 3, |u j| ≤ ‖u‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
  have hv : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  calc |dot u v|
      = |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| := rfl
    _ ≤ |u 0 * v 0 + u 1 * v 1| + |u 2 * v 2| := abs_add_le _ _
    _ ≤ (|u 0 * v 0| + |u 1 * v 1|) + |u 2 * v 2| := by gcongr; exact abs_add_le _ _
    _ = |u 0| * |v 0| + |u 1| * |v 1| + |u 2| * |v 2| := by simp [abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
        gcongr <;> [exact hu _; exact hv _; exact hu _; exact hv _; exact hu _; exact hv _]
    _ = 3 * ‖u‖ * ‖v‖ := by ring

lemma dot_sub_left (u v w : Fin 3 → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply]; ring

lemma dot_add_left (u v w : Fin 3 → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply]; ring

lemma continuous_cross_pair : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => cross p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [cross] <;> fun_prop

lemma continuous_dot_pair : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => dot p.1 p.2) := by
  unfold dot; fun_prop

lemma partialDeriv_eq_of_differentiableAt {i : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i f x = deriv (fun s : ℝ => f (Function.update x i s)) (x i) := by
  unfold partialDeriv
  have hupd : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i 1) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (x i) (x j)
  have hfx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hcomp : HasDerivAt (f ∘ fun s : ℝ => Function.update x i s)
      (fderiv ℝ f x (Pi.single i 1)) (x i) := by
    have h1 := (hfx ▸ hf.hasFDerivAt).comp_hasDerivAt (x i) hupd
    rw [hfx] at h1
    exact h1
  exact hcomp.deriv.symm

lemma partialDeriv_comp_apply {i : Fin 3} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {j : Fin 3}
    {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => f y j) x = (fderiv ℝ f x (Pi.single i 1)) j := by
  unfold partialDeriv
  have hcomp := ((proj3 j).hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  rw [show (fun y => f y j) = (proj3 j) ∘ f from rfl, hcomp.fderiv]
  rfl

lemma partialDeriv_linear_add {i : Fin 3} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [show (fun y => f y + g y) = f + g from rfl, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

lemma partialDeriv_linear_sub {i : Fin 3} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [show (fun y => f y - g y) = f - g from rfl, (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

lemma partialDeriv_linear_mul {i : Fin 3} {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [show (fun y => f y * g y) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_const_mul {i : Fin 3} {c : ℝ} {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  have h : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := (hf.hasFDerivAt.const_mul c).fderiv
  rw [h, smul_apply, smul_eq_mul]

lemma partialDeriv_coord {i j : Fin 3} {x : Fin 3 → ℝ} :
    partialDeriv i (fun y : Fin 3 → ℝ => y j) x = if j = i then 1 else 0 := by
  unfold partialDeriv
  rw [show (fun y : Fin 3 → ℝ => y j) = proj3 j from rfl, (proj3 j).hasFDerivAt.fderiv]
  simp [proj3, Pi.single_apply]

lemma partialDeriv_coord_sub {i j : Fin 3} {a x : Fin 3 → ℝ} :
    partialDeriv i (fun y : Fin 3 → ℝ => y j - a j) x = if j = i then 1 else 0 := by
  rw [partialDeriv_linear_sub (differentiableAt_apply j x) (differentiableAt_const _),
    partialDeriv_coord]
  simp [partialDeriv]

lemma partialDeriv_comp_affine {i : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {a x : Fin 3 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (a + t • (x - a))) :
    partialDeriv i (fun y => f (a + t • (y - a))) x =
      t * partialDeriv i f (a + t • (x - a)) := by
  unfold partialDeriv
  have haff : HasFDerivAt (fun y : Fin 3 → ℝ => a + t • (y - a))
      (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x := by
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y - a)
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x :=
      (hasFDerivAt_id x).sub_const a
    have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => t • (y - a))
        (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x := h1.const_smul t
    simpa [add_comm] using h2.const_add a
  have hcomp := hf.hasFDerivAt.comp x haff
  rw [show (fun y => f (a + t • (y - a))) = f ∘ (fun y => a + t • (y - a)) from rfl, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

lemma continuous_partialDeriv {i : Fin 3} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialDeriv i f) := by
  unfold partialDeriv
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hf.continuous_fderiv one_ne_zero)

lemma continuous_curl {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (curl Φ) := by
  have hcomp : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => Φ y j) := fun j =>
    (proj3 j).contDiff.comp hΦ
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [curl]
  · exact (continuous_partialDeriv (hcomp 2)).sub (continuous_partialDeriv (hcomp 1))
  · exact (continuous_partialDeriv (hcomp 0)).sub (continuous_partialDeriv (hcomp 2))
  · exact (continuous_partialDeriv (hcomp 1)).sub (continuous_partialDeriv (hcomp 0))

lemma tsupport_curl_subset {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    tsupport (curl Φ) ⊆ tsupport Φ := by
  refine closure_minimal ?_ (isClosed_tsupport Φ)
  intro x hx
  by_contra hnot
  have hzero : Φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport Φ).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfderiv : ∀ j : Fin 3, fderiv ℝ (fun y => Φ y j) x = 0 := fun j => by
    have hj : (fun y => Φ y j) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hzero] with y hy; simp [hy]
    rw [hj.fderiv_eq]; simp
  apply hx; ext i
  fin_cases i <;> simp [curl, partialDeriv, hfderiv]

lemma hasCompactSupport_curl {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (curl Φ) :=
  HasCompactSupport.of_support_subset_isCompact hΦ.isCompact
    ((subset_tsupport (curl Φ)).trans tsupport_curl_subset)

lemma norm_smulRight_le_aux (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖L w‖ * ‖v‖ ≤ (‖L‖ * ‖w‖) * ‖v‖ := by gcongr; exact L.le_opNorm w
    _ = ‖L‖ * ‖v‖ * ‖w‖ := by ring

/-! ### Section 2: Coordinate integration by parts on `ℝ³` -/

lemma integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ s : ℝ, deriv g s = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1
  have hvanish : ∀ s : ℝ, M ≤ |s| → g s = 0 ∧ deriv g s = 0 := by
    intro s hs
    have hnot : s ∉ tsupport g := by
      intro hmem
      have := hR hmem
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith [le_max_left R 0]
    have hzero : g =ᶠ[𝓝 s] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    refine ⟨hzero.self_of_nhds, ?_⟩
    rw [hzero.deriv_eq]; simp
  have hM_pos : 0 < M := by positivity
  have hsupp_deriv : Function.support (deriv g) ⊆ Ioc (-M) M := by
    intro s hs
    by_contra hnot
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
    have : M ≤ |s| := by
      rcases hnot with h | h
      · have hs_np : s ≤ 0 := by linarith
        rw [abs_of_nonpos hs_np]; linarith
      · have hs_nn : 0 ≤ s := by linarith
        rw [abs_of_nonneg hs_nn]; linarith
    exact hs (hvanish s this).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-M) M) (fun s hs => by
    by_contra hne; exact hs (hsupp_deriv hne))]
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hg.differentiable one_ne_zero s).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable (-M) M)]
  rw [(hvanish M (by rw [abs_of_nonneg (by linarith)])).1,
    (hvanish (-M) (by rw [abs_neg, abs_of_nonneg (by linarith)])).1, sub_self]

lemma integral_partialDeriv_mul_eq_neg {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport v) :
    ∫ x : Fin 3 → ℝ, u x * partialDeriv i v x = - ∫ x : Fin 3 → ℝ, partialDeriv i u x * v x := by
  have hprod_cd : ContDiff ℝ 1 (fun x => u x * v x) := hu.mul hv
  have hprod_supp : HasCompactSupport (fun x => u x * v x) := hsupp.mul_left
  have h1 : Integrable (fun x => partialDeriv i u x * v x) :=
    ((continuous_partialDeriv hu).mul hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have h2 : Integrable (fun x => u x * partialDeriv i v x) :=
    (hu.continuous.mul (continuous_partialDeriv hv)).integrable_of_hasCompactSupport
      (by
        refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
        intro x hx; by_contra hnot
        have hz : v =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := v) hy
        apply hx; simp [partialDeriv, hz.fderiv_eq])
  have hsum : ∫ x : Fin 3 → ℝ, partialDeriv i (fun y => u y * v y) x = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    rw [← hmp.symm.integral_comp']
    have hint_e : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
        partialDeriv i (fun y => u y * v y) (e.symm p)) := by
      have hcd : Integrable (fun x => partialDeriv i (fun y => u y * v y) x) := by
        refine (continuous_partialDeriv hprod_cd).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact hprod_supp.isCompact ?_
        intro x hx; by_contra hnot
        have hz : (fun y => u y * v y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (fun y => u y * v y)).isOpen_compl.mem_nhds hnot]
            with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun z => u z * v z) hy
        apply hx; simp [partialDeriv, hz.fderiv_eq]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hcd
    rw [show (∫ x : ℝ × (Fin 2 → ℝ), partialDeriv i (fun y => u y * v y) (e.symm x)) =
        ∫ x : ℝ × (Fin 2 → ℝ), partialDeriv i (fun y => u y * v y) (e.symm x) ∂(volume.prod volume) from rfl,
      integral_prod_symm _ hint_e]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have hg_eq : ∀ s : ℝ, partialDeriv i (fun z => u z * v z) (e.symm (s, y)) =
        deriv (fun t : ℝ => u (e.symm (t, y)) * v (e.symm (t, y))) s := by
      intro s
      rw [partialDeriv_eq_of_differentiableAt (hprod_cd.differentiable one_ne_zero _)]
      have hsi : (e.symm (s, y)) i = s := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hsi]
      refine congrArg (fun g : ℝ → ℝ => deriv g s) (funext fun t => congrArg (fun z => u z * v z) ?_)
      ext j
      by_cases hji : j = i
      · subst hji; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.update_of_ne hji]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove]
    simp_rw [hg_eq]
    have hcd1 : ContDiff ℝ 1 (fun t : ℝ => u (e.symm (t, y)) * v (e.symm (t, y))) := by
      have hlin : ContDiff ℝ 1 (fun t : ℝ => e.symm (t, y)) := by
        refine contDiff_pi.2 fun j => ?_
        refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · convert (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)) using 1
          ext t; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · convert (contDiff_const (c := y k) : ContDiff ℝ 1 (fun _ : ℝ => y k)) using 1
          ext t; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact hprod_cd.comp hlin
    have hsupp1 : HasCompactSupport (fun t : ℝ => u (e.symm (t, y)) * v (e.symm (t, y))) := by
      obtain ⟨R, hR⟩ := hprod_supp.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -max R 0) (b := max R 0)) ?_
      intro t ht
      have hmem : e.symm (t, y) ∈ tsupport (fun z => u z * v z) := subset_tsupport _ ht
      have := hR hmem
      simp only [Metric.mem_closedBall, dist_zero_right] at this
      have hti : |t| ≤ ‖e.symm (t, y)‖ := by
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (e.symm (t, y)) i
      exact abs_le.1 (hti.trans (this.trans (le_max_left R 0)))
    exact integral_deriv_eq_zero_of_hasCompactSupport hcd1 hsupp1
  have hleib : ∀ x : Fin 3 → ℝ, partialDeriv i (fun y => u y * v y) x =
      partialDeriv i u x * v x + u x * partialDeriv i v x := fun x =>
    partialDeriv_linear_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
  simp_rw [hleib] at hsum
  rw [integral_add h1 h2] at hsum
  linarith

lemma integral_dot_curl_eq {k Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hk : ContDiff ℝ 1 k) (hΦ : ContDiff ℝ 1 Φ) (hsupp : HasCompactSupport Φ) :
    ∫ x : Fin 3 → ℝ, dot (k x) (curl Φ x) = ∫ x : Fin 3 → ℝ, dot (curl k x) (Φ x) := by
  have hk_c : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => k x j) := fun j =>
    (proj3 j).contDiff.comp hk
  have hΦ_c : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => Φ x j) := fun j =>
    (proj3 j).contDiff.comp hΦ
  have hΦ_s : ∀ j : Fin 3, HasCompactSupport (fun x => Φ x j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx =>
      subset_tsupport Φ (by intro hz; apply hx; simp [hz])
  have hint_kc : ∀ (a b c : Fin 3),
      Integrable (fun x => k x a * partialDeriv b (fun y => Φ y c) x) := fun a b c =>
    ((hk_c a).continuous.mul (continuous_partialDeriv (hΦ_c c))).integrable_of_hasCompactSupport
      (by
        refine HasCompactSupport.of_support_subset_isCompact (hΦ_s c).isCompact ?_
        intro x hx; by_contra hnot
        have hz : (fun y => Φ y c) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (fun y => Φ y c)).isOpen_compl.mem_nhds hnot]
            with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y => Φ y c) hy
        apply hx; simp [partialDeriv, hz.fderiv_eq])
  have hint_ck : ∀ (a b c : Fin 3),
      Integrable (fun x => partialDeriv b (fun y => k y a) x * Φ x c) := fun a b c =>
    ((continuous_partialDeriv (hk_c a)).mul (hΦ_c c).continuous).integrable_of_hasCompactSupport
      (hΦ_s c).mul_left
  have e1 : ∀ x, dot (k x) (curl Φ x) =
      (k x 0 * partialDeriv 1 (fun y => Φ y 2) x - k x 0 * partialDeriv 2 (fun y => Φ y 1) x) +
      (k x 1 * partialDeriv 2 (fun y => Φ y 0) x - k x 1 * partialDeriv 0 (fun y => Φ y 2) x) +
      (k x 2 * partialDeriv 0 (fun y => Φ y 1) x - k x 2 * partialDeriv 1 (fun y => Φ y 0) x) := by
    intro x; simp [dot, curl]; ring
  have e2 : ∀ x, dot (curl k x) (Φ x) =
      (partialDeriv 1 (fun y => k y 2) x * Φ x 0 - partialDeriv 2 (fun y => k y 1) x * Φ x 0) +
      (partialDeriv 2 (fun y => k y 0) x * Φ x 1 - partialDeriv 0 (fun y => k y 2) x * Φ x 1) +
      (partialDeriv 0 (fun y => k y 1) x * Φ x 2 - partialDeriv 1 (fun y => k y 0) x * Φ x 2) := by
    intro x; simp [dot, curl]; ring
  have hsub_int : ∀ (a b c d e f : Fin 3),
      ∫ x, (k x a * partialDeriv b (fun y => Φ y c) x - k x d * partialDeriv e (fun y => Φ y f) x) =
      (∫ x, k x a * partialDeriv b (fun y => Φ y c) x) -
      (∫ x, k x d * partialDeriv e (fun y => Φ y f) x) := fun _ _ _ _ _ _ =>
    integral_sub (hint_kc _ _ _) (hint_kc _ _ _)
  have hsub_int2 : ∀ (a b c d e f : Fin 3),
      ∫ x, (partialDeriv b (fun y => k y a) x * Φ x c - partialDeriv e (fun y => k y d) x * Φ x f) =
      (∫ x, partialDeriv b (fun y => k y a) x * Φ x c) -
      (∫ x, partialDeriv e (fun y => k y d) x * Φ x f) := fun _ _ _ _ _ _ =>
    integral_sub (hint_ck _ _ _) (hint_ck _ _ _)
  have hL : ∫ x, dot (k x) (curl Φ x) =
      (∫ x, k x 0 * partialDeriv 1 (fun y => Φ y 2) x) -
      (∫ x, k x 0 * partialDeriv 2 (fun y => Φ y 1) x) +
      ((∫ x, k x 1 * partialDeriv 2 (fun y => Φ y 0) x) -
      (∫ x, k x 1 * partialDeriv 0 (fun y => Φ y 2) x)) +
      ((∫ x, k x 2 * partialDeriv 0 (fun y => Φ y 1) x) -
      (∫ x, k x 2 * partialDeriv 1 (fun y => Φ y 0) x)) := by
    simp_rw [e1]
    have ha := integral_add
      (f := fun x => (k x 0 * partialDeriv 1 (fun y => Φ y 2) x - k x 0 * partialDeriv 2 (fun y => Φ y 1) x) +
        (k x 1 * partialDeriv 2 (fun y => Φ y 0) x - k x 1 * partialDeriv 0 (fun y => Φ y 2) x))
      (g := fun x => k x 2 * partialDeriv 0 (fun y => Φ y 1) x - k x 2 * partialDeriv 1 (fun y => Φ y 0) x)
      (((hint_kc 0 1 2).sub (hint_kc 0 2 1)).add ((hint_kc 1 2 0).sub (hint_kc 1 0 2)))
      ((hint_kc 2 0 1).sub (hint_kc 2 1 0))
    have hb := integral_add
      (f := fun x => k x 0 * partialDeriv 1 (fun y => Φ y 2) x - k x 0 * partialDeriv 2 (fun y => Φ y 1) x)
      (g := fun x => k x 1 * partialDeriv 2 (fun y => Φ y 0) x - k x 1 * partialDeriv 0 (fun y => Φ y 2) x)
      ((hint_kc 0 1 2).sub (hint_kc 0 2 1)) ((hint_kc 1 2 0).sub (hint_kc 1 0 2))
    rw [ha, hb, hsub_int 0 1 2 0 2 1, hsub_int 1 2 0 1 0 2, hsub_int 2 0 1 2 1 0]
  have hR : ∫ x, dot (curl k x) (Φ x) =
      (∫ x, partialDeriv 1 (fun y => k y 2) x * Φ x 0) -
      (∫ x, partialDeriv 2 (fun y => k y 1) x * Φ x 0) +
      ((∫ x, partialDeriv 2 (fun y => k y 0) x * Φ x 1) -
      (∫ x, partialDeriv 0 (fun y => k y 2) x * Φ x 1)) +
      ((∫ x, partialDeriv 0 (fun y => k y 1) x * Φ x 2) -
      (∫ x, partialDeriv 1 (fun y => k y 0) x * Φ x 2)) := by
    simp_rw [e2]
    have ha := integral_add
      (f := fun x => (partialDeriv 1 (fun y => k y 2) x * Φ x 0 - partialDeriv 2 (fun y => k y 1) x * Φ x 0) +
        (partialDeriv 2 (fun y => k y 0) x * Φ x 1 - partialDeriv 0 (fun y => k y 2) x * Φ x 1))
      (g := fun x => partialDeriv 0 (fun y => k y 1) x * Φ x 2 - partialDeriv 1 (fun y => k y 0) x * Φ x 2)
      (((hint_ck 2 1 0).sub (hint_ck 1 2 0)).add ((hint_ck 0 2 1).sub (hint_ck 2 0 1)))
      ((hint_ck 1 0 2).sub (hint_ck 0 1 2))
    have hb := integral_add
      (f := fun x => partialDeriv 1 (fun y => k y 2) x * Φ x 0 - partialDeriv 2 (fun y => k y 1) x * Φ x 0)
      (g := fun x => partialDeriv 2 (fun y => k y 0) x * Φ x 1 - partialDeriv 0 (fun y => k y 2) x * Φ x 1)
      ((hint_ck 2 1 0).sub (hint_ck 1 2 0)) ((hint_ck 0 2 1).sub (hint_ck 2 0 1))
    rw [ha, hb, hsub_int2 2 1 0 1 2 0, hsub_int2 0 2 1 2 0 1, hsub_int2 1 0 2 0 1 2]
  rw [hL, hR]
  rw [integral_partialDeriv_mul_eq_neg (hk_c 0) (hΦ_c 2) (hΦ_s 2),
      integral_partialDeriv_mul_eq_neg (hk_c 0) (hΦ_c 1) (hΦ_s 1),
      integral_partialDeriv_mul_eq_neg (hk_c 1) (hΦ_c 0) (hΦ_s 0),
      integral_partialDeriv_mul_eq_neg (hk_c 1) (hΦ_c 2) (hΦ_s 2),
      integral_partialDeriv_mul_eq_neg (hk_c 2) (hΦ_c 1) (hΦ_s 1),
      integral_partialDeriv_mul_eq_neg (hk_c 2) (hΦ_c 0) (hΦ_s 0)]
  ring

/-! ### Section 3: Classical Poincaré homotopy kernel -/

/-- The Poincaré homotopy kernel `t • (h(a + t(x - a)) × (x - a))`. -/
def homotopyKernel (h : (Fin 3 → ℝ) → Fin 3 → ℝ) (a : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  t • cross (h (a + t • (x - a))) (x - a)

lemma contDiff_homotopyKernel {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : ContDiff ℝ 1 h)
    (a : Fin 3 → ℝ) (t : ℝ) : ContDiff ℝ 1 (homotopyKernel h a t) := by
  have haff : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => a + t • (x - a)) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul t)
  have hcomp : ContDiff ℝ 1 (fun x => h (a + t • (x - a))) := hh.comp haff
  have hv : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x - a) := contDiff_id.sub contDiff_const
  have hc : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => h (a + t • (x - a)) j) := fun j =>
    (proj3 j).contDiff.comp hcomp
  have hvc : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x j - a j) := fun j =>
    (proj3 j).contDiff.comp hv
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [homotopyKernel, Pi.smul_apply, smul_eq_mul, cross]
  · exact contDiff_const.mul (((hc 1).mul (hvc 2)).sub ((hc 2).mul (hvc 1)))
  · exact contDiff_const.mul (((hc 2).mul (hvc 0)).sub ((hc 0).mul (hvc 2)))
  · exact contDiff_const.mul (((hc 0).mul (hvc 1)).sub ((hc 1).mul (hvc 0)))

lemma hasDerivAt_comp_ray {f : (Fin 3 → ℝ) → ℝ} {a x : Fin 3 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (a + t • (x - a))) :
    HasDerivAt (fun s : ℝ => f (a + s • (x - a)))
      (partialDeriv 0 f (a + t • (x - a)) * (x 0 - a 0) +
       partialDeriv 1 f (a + t • (x - a)) * (x 1 - a 1) +
       partialDeriv 2 f (a + t • (x - a)) * (x 2 - a 2)) t := by
  have hray : HasDerivAt (fun s : ℝ => a + s • (x - a)) (x - a) t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const (x - a)).const_add a
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hray
  have hsum : x - a = (x 0 - a 0) • Pi.single (0 : Fin 3) 1 +
      (x 1 - a 1) • Pi.single (1 : Fin 3) 1 +
      (x 2 - a 2) • Pi.single (2 : Fin 3) 1 := by
    ext j; fin_cases j <;> simp
  refine hcomp.congr_deriv ?_
  rw [hsum, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [partialDeriv, smul_eq_mul]; ring

lemma curl_homotopyKernel_formula {h : (Fin 3 → ℝ) → Fin 3 → ℝ} {a x : Fin 3 → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (a + t • (x - a))) (i : Fin 3) :
    curl (homotopyKernel h a t) x i =
      let y := a + t • (x - a)
      match i with
      | 0 => 2 * t * h y 0 + t ^ 2 * (
          partialDeriv 1 (fun z => h z 0) y * (x 1 - a 1) +
          partialDeriv 2 (fun z => h z 0) y * (x 2 - a 2) -
          (partialDeriv 1 (fun z => h z 1) y + partialDeriv 2 (fun z => h z 2) y) * (x 0 - a 0))
      | 1 => 2 * t * h y 1 + t ^ 2 * (
          partialDeriv 2 (fun z => h z 1) y * (x 2 - a 2) +
          partialDeriv 0 (fun z => h z 1) y * (x 0 - a 0) -
          (partialDeriv 2 (fun z => h z 2) y + partialDeriv 0 (fun z => h z 0) y) * (x 1 - a 1))
      | 2 => 2 * t * h y 2 + t ^ 2 * (
          partialDeriv 0 (fun z => h z 2) y * (x 0 - a 0) +
          partialDeriv 1 (fun z => h z 2) y * (x 1 - a 1) -
          (partialDeriv 0 (fun z => h z 0) y + partialDeriv 1 (fun z => h z 1) y) * (x 2 - a 2)) := by
  set y := a + t • (x - a)
  have hdj : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => h z j) y := fun j =>
    ((proj3 j).differentiableAt (x := h y)).comp y hh
  have haff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => a + t • (z - a)) x :=
    ((differentiableAt_id.sub (differentiableAt_const a)).const_smul t).const_add a
  have hca : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => h (a + t • (z - a)) j) x := fun j => by
    change DifferentiableAt ℝ ((fun z => h z j) ∘ fun z => a + t • (z - a)) x
    exact (hdj j).comp x haff
  have hv : ∀ j : Fin 3, DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z j - a j) x := fun j =>
    (differentiableAt_apply j x).sub (differentiableAt_const (a j))
  have hm_k_comp : ∀ (p q : Fin 3), DifferentiableAt ℝ (fun z => h (a + t • (z - a)) p * (z q - a q)) x :=
    fun p q => (hca p).mul (hv q)
  have hpd_term : ∀ (i p q : Fin 3),
      partialDeriv i (fun z => t * (h (a + t • (z - a)) p * (z q - a q))) x =
        t * (t * partialDeriv i (fun z => h z p) y * (x q - a q) +
             h y p * (if q = i then 1 else 0)) := fun i p q => by
    rw [partialDeriv_const_mul (hm_k_comp p q),
        partialDeriv_linear_mul (hca p) (hv q),
        partialDeriv_comp_affine (hdj p),
        partialDeriv_coord_sub]
  have hpd_diff : ∀ (i p₁ q₁ p₂ q₂ : Fin 3),
      partialDeriv i (fun z => t * (h (a + t • (z - a)) p₁ * (z q₁ - a q₁) -
        h (a + t • (z - a)) p₂ * (z q₂ - a q₂))) x =
      partialDeriv i (fun z => t * (h (a + t • (z - a)) p₁ * (z q₁ - a q₁))) x -
      partialDeriv i (fun z => t * (h (a + t • (z - a)) p₂ * (z q₂ - a q₂))) x := by
    intro i p₁ q₁ p₂ q₂
    have heq : (fun z => t * (h (a + t • (z - a)) p₁ * (z q₁ - a q₁) -
        h (a + t • (z - a)) p₂ * (z q₂ - a q₂))) =
        fun z => t * (h (a + t • (z - a)) p₁ * (z q₁ - a q₁)) -
          t * (h (a + t • (z - a)) p₂ * (z q₂ - a q₂)) := funext fun z => by ring
    rw [heq, partialDeriv_linear_sub ((hm_k_comp p₁ q₁).const_mul t) ((hm_k_comp p₂ q₂).const_mul t)]
  fin_cases i
  · change partialDeriv 1 (fun z => t * (h (a + t • (z - a)) 0 * (z 1 - a 1) -
        h (a + t • (z - a)) 1 * (z 0 - a 0))) x -
      partialDeriv 2 (fun z => t * (h (a + t • (z - a)) 2 * (z 0 - a 0) -
        h (a + t • (z - a)) 0 * (z 2 - a 2))) x = _
    rw [hpd_diff, hpd_diff, hpd_term, hpd_term, hpd_term, hpd_term]
    simp only [Fin.reduceEq, ↓reduceIte, Fin.isValue]; ring
  · change partialDeriv 2 (fun z => t * (h (a + t • (z - a)) 1 * (z 2 - a 2) -
        h (a + t • (z - a)) 2 * (z 1 - a 1))) x -
      partialDeriv 0 (fun z => t * (h (a + t • (z - a)) 0 * (z 1 - a 1) -
        h (a + t • (z - a)) 1 * (z 0 - a 0))) x = _
    rw [hpd_diff, hpd_diff, hpd_term, hpd_term, hpd_term, hpd_term]
    simp only [Fin.reduceEq, ↓reduceIte, Fin.isValue]; ring
  · change partialDeriv 0 (fun z => t * (h (a + t • (z - a)) 2 * (z 0 - a 0) -
        h (a + t • (z - a)) 0 * (z 2 - a 2))) x -
      partialDeriv 1 (fun z => t * (h (a + t • (z - a)) 1 * (z 2 - a 2) -
        h (a + t • (z - a)) 2 * (z 1 - a 1))) x = _
    rw [hpd_diff, hpd_diff, hpd_term, hpd_term, hpd_term, hpd_term]
    simp only [Fin.reduceEq, ↓reduceIte, Fin.isValue]; ring

lemma curl_homotopyKernel_hasDerivAt {h : (Fin 3 → ℝ) → Fin 3 → ℝ} {a x : Fin 3 → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (a + t • (x - a)))
    (hdiv : div h (a + t • (x - a)) = 0) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => s ^ 2 * h (a + s • (x - a)) i)
      (curl (homotopyKernel h a t) x i) t := by
  have hc : DifferentiableAt ℝ (fun z => h z i) (a + t • (x - a)) :=
    ((proj3 i).differentiableAt (x := h (a + t • (x - a)))).comp _ hh
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa [pow_one] using hasDerivAt_pow 2 t
  refine (hsq.mul (hasDerivAt_comp_ray hc)).congr_deriv ?_
  rw [curl_homotopyKernel_formula hh i]
  unfold div at hdiv
  fin_cases i
  · change 2 * t * h (a + t • (x - a)) 0 + t ^ 2 * _ =
      2 * t * h (a + t • (x - a)) 0 + t ^ 2 * _
    simp only [Fin.zero_eta, Fin.isValue]
    linear_combination t ^ 2 * (x 0 - a 0) * hdiv
  · change 2 * t * h (a + t • (x - a)) 1 + t ^ 2 * _ =
      2 * t * h (a + t • (x - a)) 1 + t ^ 2 * _
    simp only [Fin.mk_one, Fin.isValue]
    linear_combination t ^ 2 * (x 1 - a 1) * hdiv
  · change 2 * t * h (a + t • (x - a)) 2 + t ^ 2 * _ =
      2 * t * h (a + t • (x - a)) 2 + t ^ 2 * _
    simp only [Fin.reduceFinMk, Fin.isValue]
    linear_combination t ^ 2 * (x 2 - a 2) * hdiv

lemma continuous_curl_homotopyKernel_joint {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) => curl (homotopyKernel h p.1 p.2.1) p.2.2) := by
  have hc : ∀ j : Fin 3, Continuous (fun y => h y j) := fun j =>
    (continuous_apply j).comp hh.continuous
  have hp : ∀ (i j : Fin 3), Continuous (partialDeriv i (fun y => h y j)) := fun i j =>
    continuous_partialDeriv ((proj3 j).contDiff.comp hh)
  have hy_cont : Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) =>
      p.1 + p.2.1 • (p.2.2 - p.1)) := by fun_prop
  refine continuous_pi fun i => ?_
  have heq : (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) => curl (homotopyKernel h p.1 p.2.1) p.2.2 i) =
      fun p => match i with
      | 0 => 2 * p.2.1 * h (p.1 + p.2.1 • (p.2.2 - p.1)) 0 + p.2.1 ^ 2 * (
          partialDeriv 1 (fun z => h z 0) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 1 - p.1 1) +
          partialDeriv 2 (fun z => h z 0) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 2 - p.1 2) -
          (partialDeriv 1 (fun z => h z 1) (p.1 + p.2.1 • (p.2.2 - p.1)) +
           partialDeriv 2 (fun z => h z 2) (p.1 + p.2.1 • (p.2.2 - p.1))) * (p.2.2 0 - p.1 0))
      | 1 => 2 * p.2.1 * h (p.1 + p.2.1 • (p.2.2 - p.1)) 1 + p.2.1 ^ 2 * (
          partialDeriv 2 (fun z => h z 1) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 2 - p.1 2) +
          partialDeriv 0 (fun z => h z 1) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 0 - p.1 0) -
          (partialDeriv 2 (fun z => h z 2) (p.1 + p.2.1 • (p.2.2 - p.1)) +
           partialDeriv 0 (fun z => h z 0) (p.1 + p.2.1 • (p.2.2 - p.1))) * (p.2.2 1 - p.1 1))
      | 2 => 2 * p.2.1 * h (p.1 + p.2.1 • (p.2.2 - p.1)) 2 + p.2.1 ^ 2 * (
          partialDeriv 0 (fun z => h z 2) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 0 - p.1 0) +
          partialDeriv 1 (fun z => h z 2) (p.1 + p.2.1 • (p.2.2 - p.1)) * (p.2.2 1 - p.1 1) -
          (partialDeriv 0 (fun z => h z 0) (p.1 + p.2.1 • (p.2.2 - p.1)) +
           partialDeriv 1 (fun z => h z 1) (p.1 + p.2.1 • (p.2.2 - p.1))) * (p.2.2 2 - p.1 2)) :=
    funext fun p => curl_homotopyKernel_formula (hh.differentiable one_ne_zero _) i
  rw [heq]
  have ht_c : Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) => p.2.1) := by fun_prop
  have hd_c : ∀ j : Fin 3, Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) => p.2.2 j - p.1 j) :=
    fun j => by fun_prop
  fin_cases i
  · exact ((continuous_const.mul ht_c).mul ((hc 0).comp hy_cont)).add
      ((ht_c.pow 2).mul ((((hp 1 0).comp hy_cont).mul (hd_c 1)).add
        (((hp 2 0).comp hy_cont).mul (hd_c 2)) |>.sub
        ((((hp 1 1).comp hy_cont).add ((hp 2 2).comp hy_cont)).mul (hd_c 0))))
  · exact ((continuous_const.mul ht_c).mul ((hc 1).comp hy_cont)).add
      ((ht_c.pow 2).mul ((((hp 2 1).comp hy_cont).mul (hd_c 2)).add
        (((hp 0 1).comp hy_cont).mul (hd_c 0)) |>.sub
        ((((hp 2 2).comp hy_cont).add ((hp 0 0).comp hy_cont)).mul (hd_c 1))))
  · exact ((continuous_const.mul ht_c).mul ((hc 2).comp hy_cont)).add
      ((ht_c.pow 2).mul ((((hp 0 2).comp hy_cont).mul (hd_c 0)).add
        (((hp 1 2).comp hy_cont).mul (hd_c 1)) |>.sub
        ((((hp 0 0).comp hy_cont).add ((hp 1 1).comp hy_cont)).mul (hd_c 2))))

lemma integral_curl_homotopyKernel_eq {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : ContDiff ℝ 1 h)
    {C : Set (Fin 3 → ℝ)} (hdiv : ∀ y ∈ C, div h y = 0)
    {a x : Fin 3 → ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ C) (i : Fin 3) :
    ∫ t in Icc (0 : ℝ) 1, curl (homotopyKernel h a t) x i = h x i := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun t : ℝ => curl (homotopyKernel h a t) x i) :=
    ((continuous_apply i).comp (continuous_curl_homotopyKernel_joint hh)).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact curl_homotopyKernel_hasDerivAt (hh.differentiable one_ne_zero _) (hdiv _ (hseg t ht')) i)
    (hcont.intervalIntegrable 0 1)]
  simp

/-! ### Section 4: Averaged Poincaré operator and uniform `L¹` estimate -/

/-- The averaged Poincaré homotopy operator over a basepoint set `B ⊆ ℝ³`. -/
noncomputable def poincareAvg (B : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (volume B).toReal⁻¹ • ∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel f a t x

/-- Compact image of `B × K × [0, 1]` under `(a, x, t) ↦ a + t • (x - a)`. -/
def segmentHull (B K : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ => p.1 + p.2.2 • (p.2.1 - p.1)) ''
    (B ×ˢ K ×ˢ Icc (0 : ℝ) 1)

lemma isCompact_segmentHull {B K : Set (Fin 3 → ℝ)} (hB : IsCompact B) (hK : IsCompact K) :
    IsCompact (segmentHull B K) :=
  (hB.prod (hK.prod isCompact_Icc)).image (by fun_prop)

lemma segmentHull_subset {Ω B K : Set (Fin 3 → ℝ)} (hconv : Convex ℝ Ω)
    (hB : B ⊆ Ω) (hK : K ⊆ Ω) : segmentHull B K ⊆ Ω := by
  rintro _ ⟨⟨a, x, t⟩, ⟨ha, hx, ht⟩, rfl⟩
  dsimp only at ha hx ht ⊢
  have heq : a + t • (x - a) = (1 - t) • a + t • x := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [heq]
  exact hconv (hB ha) (hK hx) (sub_nonneg.2 ht.2) ht.1 (by ring)

lemma mem_segmentHull {B K : Set (Fin 3 → ℝ)} {a x : Fin 3 → ℝ} {t : ℝ}
    (ha : a ∈ B) (hx : x ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (x - a) ∈ segmentHull B K :=
  ⟨⟨a, x, t⟩, ⟨ha, hx, ht⟩, rfl⟩

lemma lintegral_comp_affine_le {t : ℝ} (ht : t ≠ 0) (b : Fin 3 → ℝ)
    {S C : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) (hC : MeasurableSet C)
    (hmap : ∀ x ∈ S, b + t • x ∈ C)
    (g : (Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in S, g (b + t • x) ≤ ENNReal.ofReal (|t|⁻¹ ^ 3) * ∫⁻ y in C, g y := by
  let φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => b + t • x
  have hmeas_φ : Measurable φ := measurable_const.add (measurable_id.const_smul t)
  have hφ_eq : Measure.map φ volume = ENNReal.ofReal (|t|⁻¹ ^ 3) • volume := by
    have hsmul : Measure.map (fun x : Fin 3 → ℝ => t • x) volume =
        ENNReal.ofReal (|t|⁻¹ ^ 3) • volume := by
      ext s hs
      rw [Measure.map_apply (measurable_const_smul t) hs, Measure.smul_apply, smul_eq_mul]
      have hpre : (fun x : Fin 3 → ℝ => t • x) ⁻¹' s = t⁻¹ • s := by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht)]
      rw [hpre, Measure.addHaar_smul volume t⁻¹ s]
      simp [abs_inv]
    have hcomp : φ = (fun y => b + y) ∘ (fun x => t • x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add b) (measurable_const_smul t),
      hsmul, Measure.map_smul, map_add_left_eq_self]
  have hind : ∀ x : Fin 3 → ℝ, S.indicator (fun x => g (φ x)) x ≤
      C.indicator g (φ x) := fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (hmap x hx)]
    · rw [indicator_of_notMem hx]; exact zero_le
  calc ∫⁻ x in S, g (φ x)
      = ∫⁻ x, S.indicator (fun x => g (φ x)) x := (lintegral_indicator hS _).symm
    _ ≤ ∫⁻ x, C.indicator g (φ x) := lintegral_mono hind
    _ = ∫⁻ y, C.indicator g y ∂(Measure.map φ volume) :=
        (lintegral_map (hg.indicator hC) hmeas_φ).symm
    _ = ENNReal.ofReal (|t|⁻¹ ^ 3) * ∫⁻ y in C, g y := by
        rw [hφ_eq, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hC]

lemma lintegral_homotopyKernel_bound_of_R {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {R : ℝ} (hR_nn : 0 ≤ R) (hnorm_sub : ∀ a ∈ B, ∀ x ∈ K, ‖x - a‖ ≤ R)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h) :
    ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ ≤
      ENNReal.ofReal (8 * R * ((volume K).toReal + (volume B).toReal)) *
        ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
  set C := segmentHull B K
  have hC_meas : MeasurableSet C := (isCompact_segmentHull hB hK).isClosed.measurableSet
  have hB_meas : MeasurableSet B := hB.isClosed.measurableSet
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hpt : ∀ a ∈ B, ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖homotopyKernel h a t x‖ₑ ≤ ENNReal.ofReal (2 * R) * ‖h (a + t • (x - a))‖ₑ := by
    intro a ha x hx t ht
    have h1 : ‖homotopyKernel h a t x‖ ≤ 2 * R * ‖h (a + t • (x - a))‖ := by
      unfold homotopyKernel
      calc ‖t • cross (h (a + t • (x - a))) (x - a)‖
          = |t| * ‖cross (h (a + t • (x - a))) (x - a)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (2 * ‖h (a + t • (x - a))‖ * ‖x - a‖) := by
            gcongr
            · rw [abs_of_nonneg ht.1]; exact ht.2
            · exact norm_cross_le _ _
        _ ≤ 1 * (2 * ‖h (a + t • (x - a))‖ * R) := by gcongr; exact hnorm_sub a ha x hx
        _ = 2 * R * ‖h (a + t • (x - a))‖ := by ring
    calc ‖homotopyKernel h a t x‖ₑ
        = ENNReal.ofReal ‖homotopyKernel h a t x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (2 * R * ‖h (a + t • (x - a))‖) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (2 * R) * ‖h (a + t • (x - a))‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have hmeas_hnorm : Measurable (fun y => ‖h y‖ₑ) := hh.enorm
  have hmeas_atx : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ =>
      ‖h (p.1 + p.2.2 • (p.2.1 - p.1))‖ₑ) :=
    hmeas_hnorm.comp (measurable_fst.add (measurable_snd.snd.smul (measurable_snd.fst.sub measurable_fst)))
  have hsplit_t : ∀ a x : Fin 3 → ℝ,
      ∫⁻ t in Icc (0 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ ≤
        (∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ) +
        (∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ) := fun a x =>
    (lintegral_mono_set (fun t ht => by
      by_cases h : t ≤ 1 / 2
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨le_of_not_ge h, ht.2⟩)).trans (lintegral_union_le _ _ _)
  have h1 : ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ ≤
      ENNReal.ofReal (4 * (volume K).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
    calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ
        = ∫⁻ x in K, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ∫⁻ a in B, ‖h (a + t • (x - a))‖ₑ := by
            refine setLIntegral_congr_fun hK_meas fun x _ => ?_
            exact lintegral_lintegral_swap
              (hmeas_atx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
      _ ≤ ∫⁻ x in K, ∫⁻ t in Icc (0 : ℝ) (1 / 2),
            ENNReal.ofReal 8 * ∫⁻ y in C, ‖h y‖ₑ := by
            refine setLIntegral_mono' hK_meas fun x hx => ?_
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            have h1t_pos : 0 < 1 - t := by linarith [ht.2]
            have haff : ∀ a : Fin 3 → ℝ, a + t • (x - a) = (t • x) + (1 - t) • a := fun a => by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
            simp_rw [haff]
            have hmap : ∀ a ∈ B, t • x + (1 - t) • a ∈ C := fun a ha => by
              rw [← haff a]; exact mem_segmentHull ha hx ⟨ht.1, by linarith [ht.2]⟩
            refine (lintegral_comp_affine_le (ne_of_gt h1t_pos) (t • x) hB_meas hC_meas hmap
              (fun y => ‖h y‖ₑ) hmeas_hnorm).trans ?_
            gcongr
            rw [abs_of_pos h1t_pos]
            have hinv : (1 - t)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ h1t_pos (by norm_num)]; linarith [ht.2]
            calc (1 - t)⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
              _ = 8 := by norm_num
      _ = ENNReal.ofReal (4 * (volume K).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
            simp only [setLIntegral_const, Real.volume_Icc]
            have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
            rw [show (1 / 2 - 0 : ℝ) = 1 / 2 by norm_num]
            calc (ENNReal.ofReal 8 * ∫⁻ y in C, ‖h y‖ₑ) * ENNReal.ofReal (1 / 2) * volume K
                = (ENNReal.ofReal 8 * ENNReal.ofReal (1 / 2) * volume K) * ∫⁻ y in C, ‖h y‖ₑ := by ring
              _ = ENNReal.ofReal (4 * (volume K).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
                  congr 1
                  rw [← ENNReal.ofReal_toReal hKfin, ← ENNReal.ofReal_mul (by norm_num),
                    ← ENNReal.ofReal_mul (by norm_num)]
                  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
                  exact congrArg ENNReal.ofReal (by ring)
  have h2 : ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ ≤
      ENNReal.ofReal (4 * (volume B).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
    have hm_xa : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (p.2 + t • (p.1 - p.2))‖ₑ) :=
      (hmeas_atx.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
    calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ
        = ∫⁻ a in B, ∫⁻ x in K, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ :=
            lintegral_lintegral_swap hm_xa.aemeasurable
      _ = ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ∫⁻ x in K, ‖h (a + t • (x - a))‖ₑ := by
            refine setLIntegral_congr_fun hB_meas fun a _ => ?_
            exact lintegral_lintegral_swap
              (hmeas_atx.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).aemeasurable
      _ ≤ ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1,
            ENNReal.ofReal 8 * ∫⁻ y in C, ‖h y‖ₑ := by
            refine setLIntegral_mono' hB_meas fun a ha => ?_
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            have ht_pos : 0 < t := by linarith [ht.1]
            have haff : ∀ x : Fin 3 → ℝ, a + t • (x - a) = ((1 - t) • a) + t • x := fun x => by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
            simp_rw [haff]
            have hmap : ∀ x ∈ K, (1 - t) • a + t • x ∈ C := fun x hx => by
              rw [← haff x]; exact mem_segmentHull ha hx ⟨by linarith [ht.1], ht.2⟩
            refine (lintegral_comp_affine_le (ne_of_gt ht_pos) ((1 - t) • a) hK_meas hC_meas hmap
              (fun y => ‖h y‖ₑ) hmeas_hnorm).trans ?_
            gcongr
            rw [abs_of_pos ht_pos]
            have hinv : t⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith [ht.1]
            calc t⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
              _ = 8 := by norm_num
      _ = ENNReal.ofReal (4 * (volume B).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
            simp only [setLIntegral_const, Real.volume_Icc]
            have hBfin : volume B ≠ ⊤ := hB.measure_lt_top.ne
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            calc (ENNReal.ofReal 8 * ∫⁻ y in C, ‖h y‖ₑ) * ENNReal.ofReal (1 / 2) * volume B
                = (ENNReal.ofReal 8 * ENNReal.ofReal (1 / 2) * volume B) * ∫⁻ y in C, ‖h y‖ₑ := by ring
              _ = ENNReal.ofReal (4 * (volume B).toReal) * ∫⁻ y in C, ‖h y‖ₑ := by
                  congr 1
                  rw [← ENNReal.ofReal_toReal hBfin, ← ENNReal.ofReal_mul (by norm_num),
                    ← ENNReal.ofReal_mul (by norm_num)]
                  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
                  exact congrArg ENNReal.ofReal (by ring)
  have hm_int : ∀ s : Set ℝ, Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∫⁻ t in s, ‖h (p.2 + t • (p.1 - p.2))‖ₑ) := fun s =>
    (hmeas_atx.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ
      ≤ ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal (2 * R) * ‖h (a + t • (x - a))‖ₑ :=
        setLIntegral_mono' hK_meas fun x hx =>
          setLIntegral_mono' hB_meas fun a ha =>
            setLIntegral_mono' measurableSet_Icc fun t ht => hpt a ha x hx t ht
    _ = ENNReal.ofReal (2 * R) *
          ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * R) *
          ((∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ) +
           (∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ)) := by
        gcongr
        calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ
            ≤ ∫⁻ x in K, ∫⁻ a in B,
                ((∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ) +
                 (∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ)) :=
              setLIntegral_mono' hK_meas fun x _ =>
                setLIntegral_mono' hB_meas fun a _ => hsplit_t a x
          _ = _ := by
              have hstep1 : ∀ x : Fin 3 → ℝ,
                  ∫⁻ a in B, ((∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ) +
                    (∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ)) =
                  (∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ‖h (a + t • (x - a))‖ₑ) +
                  (∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ‖h (a + t • (x - a))‖ₑ) := fun x =>
                lintegral_add_left ((hm_int (Icc 0 (1 / 2))).comp (measurable_const.prodMk measurable_id)) _
              simp_rw [hstep1]
              exact lintegral_add_left ((hm_int (Icc 0 (1 / 2))).lintegral_prod_right') _
    _ ≤ ENNReal.ofReal (2 * R) *
          ((ENNReal.ofReal (4 * (volume K).toReal) * ∫⁻ y in C, ‖h y‖ₑ) +
           (ENNReal.ofReal (4 * (volume B).toReal) * ∫⁻ y in C, ‖h y‖ₑ)) :=
        mul_le_mul_right (add_le_add h1 h2) _
    _ = ENNReal.ofReal (8 * R * ((volume K).toReal + (volume B).toReal)) *
          ∫⁻ y in C, ‖h y‖ₑ := by
        rw [← add_mul, ← mul_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; exact congrArg ENNReal.ofReal (by ring)

lemma lintegral_homotopyKernel_bound {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ ≤
        ENNReal.ofReal (8 * R * ((volume K).toReal + (volume B).toReal)) *
          ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
  obtain ⟨R₀, hR₀⟩ := (hB.prod hK).isBounded.subset_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ))
  refine ⟨2 * max R₀ 0, by positivity, lintegral_homotopyKernel_bound_of_R hB hK (by positivity)
    (fun a ha x hx => by
      have hmem : (a, x) ∈ Metric.closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) R₀ := hR₀ ⟨ha, hx⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      calc ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
        _ ≤ max R₀ 0 + max R₀ 0 := add_le_add
            ((le_max_right _ _).trans (hmem.trans (le_max_left _ _)))
            ((le_max_left _ _).trans (hmem.trans (le_max_left _ _)))
        _ = 2 * max R₀ 0 := by ring) hh⟩

lemma poincareAvg_integrable_triple {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h)
    (hint : IntegrableOn h (segmentHull B K)) :
    Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ => homotopyKernel h p.2.1 p.2.2 p.1)
      ((volume.restrict K).prod ((volume.restrict B).prod (volume.restrict (Icc (0 : ℝ) 1)))) := by
  have hm_k : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ =>
      homotopyKernel h p.2.1 p.2.2 p.1) := by
    unfold homotopyKernel
    exact measurable_snd.snd.smul (continuous_cross_pair.measurable.comp
      ((hh.comp (measurable_snd.fst.add (measurable_snd.snd.smul
        (measurable_fst.sub measurable_snd.fst)))).prodMk
       (measurable_fst.sub measurable_snd.fst)))
  refine ⟨hm_k.aestronglyMeasurable, ?_⟩
  obtain ⟨R, _, hbound⟩ := lintegral_homotopyKernel_bound hB hK hh
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm_k.enorm.aemeasurable]
  have hinner : ∀ x : Fin 3 → ℝ,
      ∫⁻ q : (Fin 3 → ℝ) × ℝ, ‖homotopyKernel h q.1 q.2 x‖ₑ
        ∂((volume.restrict B).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ := fun x =>
    lintegral_prod _ (hm_k.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hinner]
  exact lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hasFiniteIntegral_iff_enorm.1 hint.hasFiniteIntegral))

lemma poincareAvg_integrableOn {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h)
    (hint : IntegrableOn h (segmentHull B K)) :
    IntegrableOn (poincareAvg B h) K := by
  have htrip := poincareAvg_integrable_triple hB hK hh hint
  have h1 : IntegrableOn (fun x => ∫ p : (Fin 3 → ℝ) × ℝ, homotopyKernel h p.1 p.2 x
      ∂((volume.restrict B).prod (volume.restrict (Icc (0 : ℝ) 1)))) K :=
    htrip.integral_prod_left
  have h2 : (fun x => ∫ p : (Fin 3 → ℝ) × ℝ, homotopyKernel h p.1 p.2 x
      ∂((volume.restrict B).prod (volume.restrict (Icc (0 : ℝ) 1)))) =ᵐ[volume.restrict K]
      (fun x => ∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x) := by
    filter_upwards [htrip.prod_right_ae] with x hx
    exact integral_prod _ hx
  exact (h1.congr_fun_ae h2).smul (volume B).toReal⁻¹

lemma poincareAvg_enorm_bound_of_R {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {R : ℝ} (hR_nn : 0 ≤ R) (hnorm_sub : ∀ a ∈ B, ∀ x ∈ K, ‖x - a‖ ≤ R)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h) :
    ∫⁻ x in K, ‖poincareAvg B h x‖ₑ ≤
      ENNReal.ofReal ((volume B).toReal⁻¹ * (8 * R * ((volume K).toReal + (volume B).toReal))) *
        ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
  have hbound := lintegral_homotopyKernel_bound_of_R hB hK hR_nn hnorm_sub hh
  calc ∫⁻ x in K, ‖poincareAvg B h x‖ₑ
      = ∫⁻ x in K, ENNReal.ofReal (volume B).toReal⁻¹ *
          ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ := by
        congr 1; ext x
        simp [poincareAvg, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg)]
    _ = ENNReal.ofReal (volume B).toReal⁻¹ *
          ∫⁻ x in K, ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (volume B).toReal⁻¹ *
          ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ := by
        gcongr with x
        calc ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ
            ≤ ∫⁻ a in B, ‖∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ :=
              enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ :=
              lintegral_mono fun a => enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal (volume B).toReal⁻¹ *
          (ENNReal.ofReal (8 * R * ((volume K).toReal + (volume B).toReal)) *
            ∫⁻ y in segmentHull B K, ‖h y‖ₑ) := by gcongr
    _ = ENNReal.ofReal ((volume B).toReal⁻¹ * (8 * R * ((volume K).toReal + (volume B).toReal))) *
          ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]

lemma poincareAvg_enorm_bound {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hh : Measurable h) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∫⁻ x in K, ‖poincareAvg B h x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
  obtain ⟨R, hR_nn, hbound⟩ := lintegral_homotopyKernel_bound hB hK hh
  refine ⟨(volume B).toReal⁻¹ * (8 * R * ((volume K).toReal + (volume B).toReal)), by positivity, ?_⟩
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  calc ∫⁻ x in K, ‖poincareAvg B h x‖ₑ
      = ∫⁻ x in K, ENNReal.ofReal (volume B).toReal⁻¹ *
          ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ := by
        congr 1; ext x
        simp [poincareAvg, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ENNReal.toReal_nonneg)]
    _ = ENNReal.ofReal (volume B).toReal⁻¹ *
          ∫⁻ x in K, ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (volume B).toReal⁻¹ *
          ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ := by
        gcongr with x
        calc ‖∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ
            ≤ ∫⁻ a in B, ‖∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x‖ₑ :=
              enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ‖homotopyKernel h a t x‖ₑ :=
              lintegral_mono fun a => enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal (volume B).toReal⁻¹ *
          (ENNReal.ofReal (8 * R * ((volume K).toReal + (volume B).toReal)) *
            ∫⁻ y in segmentHull B K, ‖h y‖ₑ) := by gcongr
    _ = ENNReal.ofReal ((volume B).toReal⁻¹ * (8 * R * ((volume K).toReal + (volume B).toReal))) *
          ∫⁻ y in segmentHull B K, ‖h y‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]

/-- If `N₀` is a measurable null set, then for a.e. `x ∈ K`, a.e. `a ∈ B`, a.e. `t ∈ [0, 1]`,
`a + t • (x - a) ∉ N₀`. -/
lemma ae_segment_notMem_null {B K N₀ : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K) (hN₀_meas : MeasurableSet N₀) (hN₀_zero : volume N₀ = 0) :
    ∀ᵐ x ∂(volume.restrict K), ∀ᵐ a ∂(volume.restrict B),
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), a + t • (x - a) ∉ N₀ := by
  set C := segmentHull B K
  have hC_meas : MeasurableSet C := (isCompact_segmentHull hB hK).isClosed.measurableSet
  have hB_meas : MeasurableSet B := hB.isClosed.measurableSet
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let ind : (Fin 3 → ℝ) → ℝ≥0∞ := N₀.indicator (fun _ => 1)
  have hind_meas : Measurable ind := measurable_const.indicator hN₀_meas
  have h0 : ∫⁻ y in C, ind y = 0 := by
    rw [lintegral_indicator hN₀_meas, Measure.restrict_restrict hN₀_meas]
    simp [measure_mono_null Set.inter_subset_left hN₀_zero]
  have hm_atx : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ =>
      ind (p.1 + p.2.2 • (p.2.1 - p.1))) :=
    hind_meas.comp (measurable_fst.add (measurable_snd.snd.smul (measurable_snd.fst.sub measurable_fst)))
  have hm_int : ∀ s : Set ℝ, Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∫⁻ t in s, ind (p.2 + t • (p.1 - p.2))) := fun s =>
    (hm_atx.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have h1 : ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a)) = 0 := by
    refine le_antisymm ?_ (zero_le)
    calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a))
        = ∫⁻ x in K, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ∫⁻ a in B, ind (a + t • (x - a)) :=
          setLIntegral_congr_fun hK_meas fun x _ =>
            lintegral_lintegral_swap
              (hm_atx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
      _ ≤ ∫⁻ x in K, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal 8 * ∫⁻ y in C, ind y := by
          refine setLIntegral_mono' hK_meas fun x hx =>
            setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have h1t_pos : 0 < 1 - t := by linarith [ht.2]
          have haff : ∀ a : Fin 3 → ℝ, a + t • (x - a) = t • x + (1 - t) • a := fun a => by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          simp_rw [haff]
          refine (lintegral_comp_affine_le (ne_of_gt h1t_pos) (t • x) hB_meas hC_meas
            (fun a ha => by rw [← haff a]; exact mem_segmentHull ha hx ⟨ht.1, by linarith [ht.2]⟩)
            ind hind_meas).trans ?_
          gcongr
          rw [abs_of_pos h1t_pos]
          have hinv : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1t_pos (by norm_num)]; linarith [ht.2]
          calc (1 - t)⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
            _ = 8 := by norm_num
      _ = 0 := by simp [h0]
  have h2 : ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a)) = 0 := by
    refine le_antisymm ?_ (zero_le)
    calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a))
        = ∫⁻ a in B, ∫⁻ x in K, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a)) :=
          lintegral_lintegral_swap (hm_int (Icc (1 / 2 : ℝ) 1)).aemeasurable
      _ = ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ∫⁻ x in K, ind (a + t • (x - a)) :=
          setLIntegral_congr_fun hB_meas fun a _ =>
            lintegral_lintegral_swap
              (hm_atx.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).aemeasurable
      _ ≤ ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ENNReal.ofReal 8 * ∫⁻ y in C, ind y := by
          refine setLIntegral_mono' hB_meas fun a ha =>
            setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          have haff : ∀ x : Fin 3 → ℝ, a + t • (x - a) = (1 - t) • a + t • x := fun x => by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          simp_rw [haff]
          refine (lintegral_comp_affine_le (ne_of_gt ht_pos) ((1 - t) • a) hK_meas hC_meas
            (fun x hx => by rw [← haff x]; exact mem_segmentHull ha hx ⟨by linarith [ht.1], ht.2⟩)
            ind hind_meas).trans ?_
          gcongr
          rw [abs_of_pos ht_pos]
          have hinv : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith [ht.1]
          calc t⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
            _ = 8 := by norm_num
      _ = 0 := by simp [h0]
  have hlint : ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ind (a + t • (x - a)) = 0 := by
    refine le_antisymm ?_ (zero_le)
    calc ∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) 1, ind (a + t • (x - a))
        ≤ ∫⁻ x in K, ∫⁻ a in B,
            ((∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a))) +
             (∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a)))) :=
          setLIntegral_mono' hK_meas fun x _ =>
            setLIntegral_mono' hB_meas fun a _ =>
              (lintegral_mono_set (fun t ht => by
                by_cases h : t ≤ 1 / 2
                · exact Or.inl ⟨ht.1, h⟩
                · exact Or.inr ⟨le_of_not_ge h, ht.2⟩)).trans (lintegral_union_le _ _ _)
      _ = (∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a))) +
          (∫⁻ x in K, ∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a))) := by
          have hs : ∀ x : Fin 3 → ℝ,
              ∫⁻ a in B, ((∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a))) +
                (∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a)))) =
              (∫⁻ a in B, ∫⁻ t in Icc (0 : ℝ) (1 / 2), ind (a + t • (x - a))) +
              (∫⁻ a in B, ∫⁻ t in Icc (1 / 2 : ℝ) 1, ind (a + t • (x - a))) := fun x =>
            lintegral_add_left ((hm_int (Icc 0 (1 / 2))).comp (measurable_const.prodMk measurable_id)) _
          simp_rw [hs]
          exact lintegral_add_left (hm_int (Icc 0 (1 / 2))).lintegral_prod_right' _
      _ = 0 := by rw [h1, h2, add_zero]
  have h1' := (lintegral_eq_zero_iff (hm_int (Icc 0 1)).lintegral_prod_right').1 hlint
  filter_upwards [h1'] with x hx
  have h2' := (lintegral_eq_zero_iff ((hm_int (Icc 0 1)).comp (measurable_const.prodMk measurable_id))).1 hx
  filter_upwards [h2'] with a ha
  have h3' := (lintegral_eq_zero_iff (hm_atx.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).1 ha
  filter_upwards [h3'] with t ht hmem
  simp [ind, indicator_of_mem hmem] at ht

lemma poincareAvg_ae_eq_mk {B K : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hK : IsCompact K)
    {f f' : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hfeq : f =ᵐ[volume.restrict (segmentHull B K)] f') :
    poincareAvg B f' =ᵐ[volume.restrict K] poincareAvg B f := by
  set C := segmentHull B K
  have hN_zero : volume {y ∈ C | f y ≠ f' y} = 0 := by
    have h1 : volume.restrict C {y | ¬ f y = f' y} = 0 := hfeq
    rw [Measure.restrict_apply₀' (isCompact_segmentHull hB hK).isClosed.measurableSet.nullMeasurableSet] at h1
    have heq_set : {y ∈ C | f y ≠ f' y} = {y | ¬ f y = f' y} ∩ C := by
      ext y; simp [and_comm]
    rw [heq_set]; exact h1
  obtain ⟨N₀, hN_sub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null hN_zero
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet,
    ae_segment_notMem_null hB hK hN₀_meas hN₀_zero] with x hx hax
  simp only [poincareAvg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hB.isClosed.measurableSet, hax] with a ha hat
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hat] with t ht hnot
  have heq : f (a + t • (x - a)) = f' (a + t • (x - a)) := by
    by_contra hne; exact hnot (hN_sub ⟨mem_segmentHull ha hx ht, hne⟩)
  simp [homotopyKernel, heq]

lemma locallyIntegrableOn_poincareAvg {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hB : IsCompact B) (hB_sub : B ⊆ Ω)
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : LocallyIntegrableOn f Ω) :
    LocallyIntegrableOn (poincareAvg B f) Ω := by
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
  set K := Metric.closedBall x (r / 2)
  have hK : IsCompact K := isCompact_closedBall x (r / 2)
  have hK_sub : K ⊆ Ω := (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  set C := segmentHull B K
  have hC : IsCompact C := isCompact_segmentHull hB hK
  have hC_int : IntegrableOn f C := hf.integrableOn_compact_subset (segmentHull_subset hconv hB_sub hK_sub) hC
  let f' := hC_int.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hC_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_ae : f =ᵐ[volume.restrict C] f' := hC_int.aestronglyMeasurable.ae_eq_mk
  exact ⟨K, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (by linarith)),
    (poincareAvg_integrableOn hB hK hf'_meas (hC_int.congr_fun_ae hf'_ae)).congr
      (poincareAvg_ae_eq_mk hB hK hf'_ae)⟩

lemma integral_poincareAvg_curl_smooth {Ω B : Set (Fin 3 → ℝ)}
    (hB : IsCompact B) (hB_pos : 0 < (volume B).toReal)
    {h Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ContDiff ℝ 1 h)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hsupp : HasCompactSupport Φ) (hΦ_sub : tsupport Φ ⊆ Ω)
    (hdiv : ∀ y ∈ segmentHull B (tsupport Φ), div h y = 0) :
    ∫ x in Ω, dot (h x) (Φ x) = ∫ x in Ω, dot (poincareAvg B h x) (curl Φ x) := by
  set K := tsupport Φ
  have hK : IsCompact K := hsupp.isCompact
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub hm))]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub (tsupport_curl_subset hm)))])]
  have hjoint_k : Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) =>
      homotopyKernel h p.1 p.2.1 p.2.2) := by
    unfold homotopyKernel
    exact (by fun_prop : Continuous fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) => p.2.1).smul
      (continuous_cross_pair.comp ((hh.continuous.comp (by fun_prop)).prodMk (by fun_prop)))
  have hcont_dot_k : Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) =>
      dot (homotopyKernel h p.1 p.2.1 p.2.2) (curl Φ p.2.2)) :=
    continuous_dot_pair.comp (hjoint_k.prodMk ((continuous_curl hΦ1).comp (by fun_prop)))
  have hcont_dot_ck : Continuous (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) =>
      dot (curl (homotopyKernel h p.1 p.2.1) p.2.2) (Φ p.2.2)) :=
    continuous_dot_pair.comp ((continuous_curl_homotopyKernel_joint hh).prodMk
      (hΦ1.continuous.comp (by fun_prop)))
  have hRHS : ∫ x : Fin 3 → ℝ, dot (poincareAvg B h x) (curl Φ x) =
      (volume B).toReal⁻¹ * ∫ a in B, ∫ t in Icc (0 : ℝ) 1,
        ∫ x in K, dot (homotopyKernel h a t x) (curl Φ x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
      simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (tsupport_curl_subset hm))])]
    have hpull : ∀ x ∈ K, dot (poincareAvg B h x) (curl Φ x) =
        (volume B).toReal⁻¹ * ∫ a in B, ∫ t in Icc (0 : ℝ) 1,
          dot (homotopyKernel h a t x) (curl Φ x) := by
      intro x _
      let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        { toFun := fun v => dot v (curl Φ x)
          map_add' := fun u v => dot_add_left u v _
          map_smul' := fun c v => by simp [dot]; ring
          cont := by unfold dot; fun_prop }
      have hint_at : Integrable (fun p : (Fin 3 → ℝ) × ℝ => homotopyKernel h p.1 p.2 x)
          ((volume.restrict B).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        exact (hjoint_k.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn.integrableOn_compact
          (hB.prod isCompact_Icc)
      have hint_a : IntegrableOn (fun a => ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x) B :=
        hint_at.integral_prod_left
      change L ((volume B).toReal⁻¹ • ∫ a in B, ∫ t in Icc (0 : ℝ) 1, homotopyKernel h a t x) = _
      rw [L.map_smul, smul_eq_mul]
      congr 1
      rw [← L.integral_comp_comm hint_a]
      congr 1; ext a
      exact (L.integral_comp_comm
        ((hjoint_k.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
          isCompact_Icc)).symm
    rw [setIntegral_congr_fun hK.isClosed.measurableSet hpull, integral_const_mul]
    congr 1
    have hcont_t : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        ∫ t in Icc (0 : ℝ) 1, dot (homotopyKernel h p.2 t p.1) (curl Φ p.1)) (K ×ˢ B) := by
      obtain ⟨M₀, hM₀⟩ := (hB.prod (isCompact_Icc.prod hK)).exists_bound_of_continuousOn
        hcont_dot_k.continuousOn
      refine continuousOn_of_dominated (bound := fun _ : ℝ => M₀) ?_ ?_
        (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ⊤) (hC := by simp)) ?_
      · intro p _
        exact (hcont_dot_k.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      · intro p hp
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hM₀ (p.2, t, p.1) ⟨hp.2, ht, hp.1⟩
      · exact ae_of_all _ fun t =>
          (hcont_dot_k.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).continuousOn
    have hint_xa : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        ∫ t in Icc (0 : ℝ) 1, dot (homotopyKernel h p.2 t p.1) (curl Φ p.1))
        ((volume.restrict K).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact hcont_t.integrableOn_compact (hK.prod hB)
    rw [integral_integral_swap hint_xa]
    refine setIntegral_congr_fun hB.isClosed.measurableSet fun a _ => ?_
    have hxa_int : Integrable (fun p : (Fin 3 → ℝ) × ℝ =>
        dot (homotopyKernel h a p.2 p.1) (curl Φ p.1))
        ((volume.restrict K).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hcont_dot_k.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).continuousOn.integrableOn_compact
        (hK.prod isCompact_Icc)
    exact integral_integral_swap hxa_int
  rw [hRHS]
  have hinner : ∀ a ∈ B, ∫ t in Icc (0 : ℝ) 1, ∫ x in K, dot (homotopyKernel h a t x) (curl Φ x) =
      ∫ x in K, dot (h x) (Φ x) := by
    intro a ha
    have hibp : ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ x in K, dot (homotopyKernel h a t x) (curl Φ x) =
        ∫ x in K, dot (curl (homotopyKernel h a t) x) (Φ x) := by
      intro t _
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (tsupport_curl_subset hm))]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            simp [dot, image_eq_zero_of_notMem_tsupport hx])]
      exact integral_dot_curl_eq (contDiff_homotopyKernel hh a t) hΦ1 hsupp
    rw [setIntegral_congr_fun measurableSet_Icc hibp]
    have htx_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
        dot (curl (homotopyKernel h a p.1) p.2) (Φ p.2))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]
      exact (hcont_dot_ck.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod hK)
    rw [integral_integral_swap htx_int]
    refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => ?_
    have hdot_int : ∀ i : Fin 3, IntegrableOn (fun t : ℝ =>
        curl (homotopyKernel h a t) x i * Φ x i) (Icc (0 : ℝ) 1) := fun i =>
      ((((continuous_apply i).comp (continuous_curl_homotopyKernel_joint hh)).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).mul
        continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    simp only [dot]
    have hsum : ∫ t in Icc (0 : ℝ) 1, (curl (homotopyKernel h a t) x 0 * Φ x 0 +
          curl (homotopyKernel h a t) x 1 * Φ x 1 + curl (homotopyKernel h a t) x 2 * Φ x 2) =
        (∫ t in Icc (0 : ℝ) 1, curl (homotopyKernel h a t) x 0 * Φ x 0) +
        (∫ t in Icc (0 : ℝ) 1, curl (homotopyKernel h a t) x 1 * Φ x 1) +
        (∫ t in Icc (0 : ℝ) 1, curl (homotopyKernel h a t) x 2 * Φ x 2) := by
      rw [integral_add (f := fun t => curl (homotopyKernel h a t) x 0 * Φ x 0 +
            curl (homotopyKernel h a t) x 1 * Φ x 1)
            ((hdot_int 0).add (hdot_int 1)) (hdot_int 2),
          integral_add (hdot_int 0) (hdot_int 1)]
    exact hsum.trans (by
      rw [integral_mul_const, integral_mul_const, integral_mul_const,
          integral_curl_homotopyKernel_eq hh hdiv (fun t ht => mem_segmentHull ha hx ht) 0,
          integral_curl_homotopyKernel_eq hh hdiv (fun t ht => mem_segmentHull ha hx ht) 1,
          integral_curl_homotopyKernel_eq hh hdiv (fun t ht => mem_segmentHull ha hx ht) 2])
  rw [setIntegral_congr_fun hB.isClosed.measurableSet hinner, setIntegral_const, smul_eq_mul,
    Measure.real_def, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hB_pos), one_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [dot, image_eq_zero_of_notMem_tsupport hx])).symm

/-! ### Section 5: Smooth mollification and `L¹` convergence -/

/-- Normalized smooth bump function centered at `0` supported in `ball 0 ε`. -/
noncomputable def stdBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨ε / 2, ε, by linarith, by linarith⟩

/-- Mollification of `f` by the normalized smooth bump of radius `ε`. -/
noncomputable def mollify (ε : ℝ) (hε : 0 < ε) (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ y : Fin 3 → ℝ, (stdBump ε hε).normed volume (x - y) • f y

lemma mollify_hasFDerivAt {ε : ℝ} (hε : 0 < ε) {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : Integrable f) (x : Fin 3 → ℝ) :
    HasFDerivAt (mollify ε hε f)
      (∫ y : Fin 3 → ℝ, (fderiv ℝ ((stdBump ε hε).normed volume) (x - y)).smulRight (f y)) x := by
  let ρ : (Fin 3 → ℝ) → ℝ := (stdBump ε hε).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump ε hε).contDiff_normed
  have hρ_supp : HasCompactSupport ρ := (stdBump ε hε).hasCompactSupport_normed
  obtain ⟨M₀, hM₀⟩ := hρ_supp.exists_bound_of_continuous hρ_cd.continuous
  obtain ⟨M₁, hM₁⟩ := (hρ_supp.fderiv ℝ).exists_bound_of_continuous
    (hρ_cd.continuous_fderiv (by simp))
  have hsmul_cont : ∀ z : Fin 3 → ℝ,
      AEStronglyMeasurable (fun y => (fderiv ℝ ρ (z - y)).smulRight (f y)) volume := fun z =>
    (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).continuous₂.comp_aestronglyMeasurable
      (((hρ_cd.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => (fderiv ℝ ρ (z - y)).smulRight (f y))
    (s := univ) (bound := fun y => M₁ * ‖f y‖)
    Filter.univ_mem ?_ ?_ (hsmul_cont x) ?_ (hf.norm.const_mul M₁) ?_
  · exact Eventually.of_forall fun z =>
      ((hρ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
  · refine (hf.norm.const_mul M₀).mono'
      ((hρ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM₀ (x - y)) (norm_nonneg _))
  · refine ae_of_all _ fun y z _ =>
      (norm_smulRight_le_aux _ _).trans (by gcongr; exact hM₁ _)
  · refine ae_of_all _ fun y z _ => ?_
    have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => ρ (w - y)) (fderiv ℝ ρ (z - y)) z := by
      have hsub : HasFDerivAt (fun w : Fin 3 → ℝ => w - y)
          (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) z := (hasFDerivAt_id z).sub_const y
      have hc := ((hρ_cd.differentiable (by simp) (z - y)).hasFDerivAt).comp z hsub
      exact hc.congr_fderiv (ContinuousLinearMap.comp_id _)
    exact h1.smul_const (f y)

lemma mollify_contDiff {ε : ℝ} (hε : 0 < ε) {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : Integrable f) : ContDiff ℝ 1 (mollify ε hε f) := by
  let ρ : (Fin 3 → ℝ) → ℝ := (stdBump ε hε).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump ε hε).contDiff_normed
  obtain ⟨M₁, hM₁⟩ := ((stdBump ε hε).hasCompactSupport_normed.fderiv ℝ).exists_bound_of_continuous
    (hρ_cd.continuous_fderiv (by simp))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (mollify_hasFDerivAt hε hf x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (mollify ε hε f) =
      fun x => ∫ y : Fin 3 → ℝ, (fderiv ℝ ρ (x - y)).smulRight (f y) :=
    funext fun x => (mollify_hasFDerivAt hε hf x).fderiv
  rw [heq]
  refine continuous_of_dominated (bound := fun y => M₁ * ‖f y‖) ?_ ?_ (hf.norm.const_mul M₁) ?_
  · intro x
    exact (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).continuous₂.comp_aestronglyMeasurable
      (((hρ_cd.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  · intro x
    refine ae_of_all _ fun y => (norm_smulRight_le_aux _ _).trans (by gcongr; exact hM₁ _)
  · refine ae_of_all _ fun y => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).continuous₂.comp
      (((hρ_cd.continuous_fderiv (by simp)).comp (continuous_id.sub continuous_const)).prodMk
        continuous_const)

lemma mollify_div_eq_zero {Ω C Cδ : Set (Fin 3 → ℝ)} {ε : ℝ}
    (hΩ : IsOpen Ω) (hε : 0 < ε) (hCδ_sub : Cδ ⊆ Ω)
    (hthick : ∀ x ∈ C, Metric.closedBall x ε ⊆ Cδ)
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf_int : Integrable (Cδ.indicator f))
    (hdiv : IsWeaklyDivFree Ω f)
    {x : Fin 3 → ℝ} (hx : x ∈ C) :
    div (mollify ε hε (Cδ.indicator f)) x = 0 := by
  let ρ : (Fin 3 → ℝ) → ℝ := (stdBump ε hε).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump ε hε).contDiff_normed
  obtain ⟨M₁, hM₁⟩ := ((stdBump ε hε).hasCompactSupport_normed.fderiv ℝ).exists_bound_of_continuous
    (hρ_cd.continuous_fderiv (by simp))
  set f₀ := Cδ.indicator f
  have hhas := mollify_hasFDerivAt hε hf_int x
  let φ : (Fin 3 → ℝ) → ℝ := fun y => ρ (x - y)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hsupp_sub_cb : Function.support φ ⊆ Metric.closedBall x ε := by
    intro y hy
    have hmem : x - y ∈ Function.support ρ := hy
    rw [(stdBump ε hε).support_normed_eq] at hmem
    simp only [stdBump, Metric.mem_ball, dist_zero_right] at hmem
    simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact le_of_lt hmem
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) hsupp_sub_cb
  have hφ_tsupp_Cδ : tsupport φ ⊆ Cδ :=
    (closure_minimal hsupp_sub_cb Metric.isClosed_closedBall).trans (hthick x hx)
  have hφ_sub : tsupport φ ⊆ Ω := hφ_tsupp_Cδ.trans hCδ_sub
  have hgrad_eq : ∀ (y : Fin 3 → ℝ) (i : Fin 3),
      grad φ y i = - fderiv ℝ ρ (x - y) (Pi.single i 1) := by
    intro y i
    unfold grad partialDeriv
    have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => ρ (x - w)) (- fderiv ℝ ρ (x - y)) y := by
      have hsub : HasFDerivAt (fun w : Fin 3 → ℝ => x - w)
          (- ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      have hc := ((hρ_cd.differentiable (by simp) (x - y)).hasFDerivAt).comp y hsub
      exact hc.congr_fderiv (by ext v; simp)
    change fderiv ℝ (fun w : Fin 3 → ℝ => ρ (x - w)) y (Pi.single i 1) = _
    rw [h1.fderiv]; rfl
  have hint_ev : Integrable (fun y => (fderiv ℝ ρ (x - y)).smulRight (f₀ y)) :=
    (hf_int.norm.const_mul M₁).mono'
      ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).continuous₂.comp_aestronglyMeasurable
        (((hρ_cd.continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk hf_int.aestronglyMeasurable))
      (ae_of_all _ fun y => (norm_smulRight_le_aux _ _).trans (by gcongr; exact hM₁ _))
  have hterm : ∀ i : Fin 3,
      partialDeriv i (fun z => mollify ε hε f₀ z i) x =
      - ∫ y : Fin 3 → ℝ, f₀ y i * grad φ y i := by
    intro i
    rw [partialDeriv_comp_apply hhas.differentiableAt, hhas.fderiv]
    let ev : ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] ℝ :=
      (proj3 i).comp (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single i 1))
    change ev (∫ y, (fderiv ℝ ρ (x - y)).smulRight (f₀ y)) = _
    rw [← ev.integral_comp_comm hint_ev, ← integral_neg]
    congr 1; ext y; simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, proj3, ContinuousLinearMap.proj_apply,
      hgrad_eq]; ring
  have hint_c : ∀ i : Fin 3, Integrable (fun y => f₀ y i * grad φ y i) := fun i =>
    (hf_int.norm.const_mul M₁).mono'
      (((continuous_apply i).comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
        (continuous_partialDeriv (hφ_cd.of_le (by simp))).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, hgrad_eq, abs_neg]
        have h1 : |f₀ y i| ≤ ‖f₀ y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f₀ y) i
        have h2 : |fderiv ℝ ρ (x - y) (Pi.single i 1)| ≤ ‖fderiv ℝ ρ (x - y)‖ := by
          simpa [Real.norm_eq_abs, Pi.norm_single] using
            (fderiv ℝ ρ (x - y)).le_opNorm (Pi.single i (1 : ℝ))
        calc |f₀ y i| * |fderiv ℝ ρ (x - y) (Pi.single i 1)|
            ≤ ‖f₀ y‖ * M₁ := mul_le_mul h1 (h2.trans (hM₁ _)) (abs_nonneg _) (norm_nonneg _)
          _ = M₁ * ‖f₀ y‖ := by ring)
  unfold div
  rw [hterm 0, hterm 1, hterm 2]
  have hsum : (-∫ y, f₀ y 0 * grad φ y 0) + (-∫ y, f₀ y 1 * grad φ y 1) +
      (-∫ y, f₀ y 2 * grad φ y 2) =
      - ∫ y : Fin 3 → ℝ, dot (f₀ y) (grad φ y) := by
    rw [show (fun y => dot (f₀ y) (grad φ y)) =
        (fun y => (f₀ y 0 * grad φ y 0 + f₀ y 1 * grad φ y 1) + f₀ y 2 * grad φ y 2) from rfl,
      integral_add (f := fun y => f₀ y 0 * grad φ y 0 + f₀ y 1 * grad φ y 1)
        ((hint_c 0).add (hint_c 1)) (hint_c 2),
      integral_add (hint_c 0) (hint_c 1)]
    ring
  rw [hsum]
  have hzero : ∫ y : Fin 3 → ℝ, dot (f₀ y) (grad φ y) = ∫ y in Ω, dot (f y) (grad φ y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun y hy => by
      have hz : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun hm => hy (hφ_sub hm))]
          with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      simp [dot, grad, partialDeriv, hz.fderiv_eq])]
    refine setIntegral_congr_fun hΩ.measurableSet fun y _ => ?_
    by_cases hCδy : y ∈ Cδ
    · simp [f₀, indicator_of_mem hCδy]
    · have hz : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun hm => hCδy (hφ_tsupp_Cδ hm))]
          with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      simp [dot, grad, partialDeriv, hz.fderiv_eq]
  rw [hzero, hdiv φ hφ_cd hφ_supp hφ_sub, neg_zero]

lemma mollify_sub_integrable_and_le {ε : ℝ} (hε : 0 < ε) {f₀ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf₀ : Integrable f₀) :
    Integrable (fun x => ‖mollify ε hε f₀ x - f₀ x‖) ∧
    Integrable (fun z => (stdBump ε hε).normed volume z * ∫ x, ‖f₀ (x - z) - f₀ x‖) ∧
    ∫ x, ‖mollify ε hε f₀ x - f₀ x‖ ≤
      ∫ z, (stdBump ε hε).normed volume z * ∫ x, ‖f₀ (x - z) - f₀ x‖ := by
  let ρ : (Fin 3 → ℝ) → ℝ := (stdBump ε hε).normed volume
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z => (stdBump ε hε).nonneg_normed z
  have hρ_int : ∫ z, ρ z = 1 := (stdBump ε hε).integral_normed
  have hρ_integrable : Integrable ρ := (stdBump ε hε).integrable_normed
  have hmoll_eq : ∀ x : Fin 3 → ℝ,
      mollify ε hε f₀ x - f₀ x = ∫ z : Fin 3 → ℝ, ρ z • (f₀ (x - z) - f₀ x) := by
    intro x
    have hchg : mollify ε hε f₀ x = ∫ z : Fin 3 → ℝ, ρ z • f₀ (x - z) := by
      unfold mollify
      have := integral_sub_left_eq_self (fun y => ρ (x - y) • f₀ y) volume x
      simpa [sub_sub_cancel] using this.symm
    obtain ⟨M₀, hM₀⟩ := (stdBump ε hε).hasCompactSupport_normed (μ := volume) |>.exists_bound_of_continuous
      ((stdBump ε hε).contDiff_normed (n := (1 : ℕ∞))).continuous
    have hi1 : Integrable (fun z : Fin 3 → ℝ => ρ z • f₀ (x - z)) :=
      ((hf₀.comp_sub_left x).norm.const_mul M₀).mono'
        (((stdBump ε hε).contDiff_normed (n := (1 : ℕ∞))).continuous.aestronglyMeasurable.smul
          (hf₀.comp_sub_left x).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; simpa [Real.norm_eq_abs] using hM₀ z)
    have hi2 : Integrable (fun z : Fin 3 → ℝ => ρ z • f₀ x) := hρ_integrable.smul_const (f₀ x)
    have hf0_eq : f₀ x = ∫ z : Fin 3 → ℝ, ρ z • f₀ x := by
      rw [integral_smul_const, hρ_int, one_smul]
    calc mollify ε hε f₀ x - f₀ x
        = (∫ z : Fin 3 → ℝ, ρ z • f₀ (x - z)) - (∫ z : Fin 3 → ℝ, ρ z • f₀ x) :=
            congrArg₂ (· - ·) hchg hf0_eq
      _ = ∫ z : Fin 3 → ℝ, (ρ z • f₀ (x - z) - ρ z • f₀ x) := (integral_sub hi1 hi2).symm
      _ = ∫ z : Fin 3 → ℝ, ρ z • (f₀ (x - z) - f₀ x) := by congr 1; ext z; rw [smul_sub]
  have hprod_int : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ρ p.2 * ‖f₀ (p.1 - p.2) - f₀ p.1‖) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f₀ (p.1 - p.2))
        (volume.prod volume) :=
      hf₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant (μ := volume) (ν := volume))
    have hae : AEStronglyMeasurable
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ρ p.2 * ‖f₀ (p.1 - p.2) - f₀ p.1‖)
        (volume.prod volume) :=
      (((stdBump ε hε).contDiff_normed (n := (1 : ℕ∞))).continuous.comp continuous_snd).aestronglyMeasurable.mul
        (h1.sub hf₀.aestronglyMeasurable.comp_fst).norm
    refine ⟨hae, ?_⟩
    have hnn_p : ∀ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), 0 ≤ ρ p.2 * ‖f₀ (p.1 - p.2) - f₀ p.1‖ :=
      fun p => mul_nonneg (hρ_nn p.2) (norm_nonneg _)
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_p)]
    rw [lintegral_prod_symm (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        ENNReal.ofReal (ρ p.2 * ‖f₀ (p.1 - p.2) - f₀ p.1‖))
      (ENNReal.measurable_ofReal.comp_aemeasurable hae.aemeasurable)]
    have hfin : ∫⁻ z : Fin 3 → ℝ, ∫⁻ x : Fin 3 → ℝ,
        ENNReal.ofReal (ρ z * ‖f₀ (x - z) - f₀ x‖) ≤ ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) := by
      have hle_z : ∀ z : Fin 3 → ℝ, ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (ρ z * ‖f₀ (x - z) - f₀ x‖) ≤
          ENNReal.ofReal (ρ z) * ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) := fun z => by
        simp_rw [ENNReal.ofReal_mul (hρ_nn z), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        calc ∫⁻ x, ENNReal.ofReal ‖f₀ (x - z) - f₀ x‖
            ≤ ∫⁻ x, (ENNReal.ofReal ‖f₀ (x - z)‖ + ENNReal.ofReal ‖f₀ x‖) :=
              lintegral_mono fun x => by
                rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
          _ = (∫⁻ x, ENNReal.ofReal ‖f₀ (x - z)‖) + ∫⁻ x, ENNReal.ofReal ‖f₀ x‖ :=
              lintegral_add_left'
                (ENNReal.measurable_ofReal.comp_aemeasurable
                  (hf₀.comp_sub_right z).norm.aestronglyMeasurable.aemeasurable) _
          _ = 2 * ∫⁻ x, ENNReal.ofReal ‖f₀ x‖ := by
              rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal ‖f₀ x‖) z, two_mul]
          _ = ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) := by
              rw [ENNReal.ofReal_mul (by norm_num),
                ofReal_integral_eq_lintegral_ofReal hf₀.norm (ae_of_all _ fun _ => norm_nonneg _)]
              norm_num
      calc ∫⁻ z, ∫⁻ x, ENNReal.ofReal (ρ z * ‖f₀ (x - z) - f₀ x‖)
          ≤ ∫⁻ z, ENNReal.ofReal (ρ z) * ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) := lintegral_mono hle_z
        _ = (∫⁻ z, ENNReal.ofReal (ρ z)) * ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (2 * ∫ x, ‖f₀ x‖) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hρ_integrable (ae_of_all _ hρ_nn),
              hρ_int, ENNReal.ofReal_one, one_mul]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  have hnorm_le : ∀ x : Fin 3 → ℝ,
      ‖mollify ε hε f₀ x - f₀ x‖ ≤ ∫ z : Fin 3 → ℝ, ρ z * ‖f₀ (x - z) - f₀ x‖ := fun x => by
    rw [hmoll_eq x]
    calc ‖∫ z, ρ z • (f₀ (x - z) - f₀ x)‖
        ≤ ∫ z, ‖ρ z • (f₀ (x - z) - f₀ x)‖ := norm_integral_le_integral_norm _
      _ = ∫ z, ρ z * ‖f₀ (x - z) - f₀ x‖ := by
          congr 1; ext z; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_nn z)]
  have hint_norm : Integrable (fun x => ‖mollify ε hε f₀ x - f₀ x‖) :=
    (hprod_int.integral_prod_left).mono'
      (((mollify_contDiff hε hf₀).continuous.aestronglyMeasurable.sub hf₀.aestronglyMeasurable).norm)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hnorm_le x)
  refine ⟨hint_norm, hprod_int.integral_prod_right.congr (ae_of_all _ fun z => integral_const_mul (ρ z) _), ?_⟩
  calc ∫ x, ‖mollify ε hε f₀ x - f₀ x‖
      ≤ ∫ x, ∫ z, ρ z * ‖f₀ (x - z) - f₀ x‖ :=
        integral_mono hint_norm hprod_int.integral_prod_left hnorm_le
    _ = ∫ z, ∫ x, ρ z * ‖f₀ (x - z) - f₀ x‖ := integral_integral_swap hprod_int
    _ = ∫ z, ρ z * ∫ x, ‖f₀ (x - z) - f₀ x‖ := by
        congr 1; ext z; exact integral_const_mul _ _

lemma tendsto_mollify_L1 {f₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf₀ : Integrable f₀) :
    ∀ η > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∫ x : Fin 3 → ℝ, ‖mollify ε hε f₀ x - f₀ x‖ ≤ η := by
  intro η hη
  obtain ⟨g, hgsupp, hgl, hgcont, _⟩ :=
    hf₀.exists_hasCompactSupport_integral_sub_le (show 0 < η / 4 by linarith)
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  set K₀ := Metric.closedBall (0 : Fin 3 → ℝ) (max R 0 + 1)
  have hK₀ : IsCompact K₀ := isCompact_closedBall _ _
  have hvol_pos : 0 < (volume K₀).toReal + 1 := by positivity
  have huc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hgcont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc ((η / 2) / ((volume K₀).toReal + 1)) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, fun ε hε hε_lt => ?_⟩
  have hε_δ₁ : ε < δ₁ := hε_lt.trans_le (min_le_left _ _)
  have hε_1 : ε < 1 := hε_lt.trans_le (min_le_right _ _)
  let ρ : (Fin 3 → ℝ) → ℝ := (stdBump ε hε).normed volume
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z => (stdBump ε hε).nonneg_normed z
  have hρ_int : ∫ z, ρ z = 1 := (stdBump ε hε).integral_normed
  have hρ_integrable : Integrable ρ := (stdBump ε hε).integrable_normed
  have hρ_supp : ∀ z, ρ z ≠ 0 → ‖z‖ < ε := fun z hz => by
    have hm : z ∈ Function.support ρ := hz
    rw [(stdBump ε hε).support_normed_eq] at hm
    simpa [stdBump, Metric.mem_ball, dist_zero_right] using hm
  have hshift_f : ∀ z : Fin 3 → ℝ, ‖z‖ < ε → ∫ x, ‖f₀ (x - z) - f₀ x‖ ≤ η := by
    intro z hz
    have hshift_g : ∫ x, ‖g (x - z) - g x‖ ≤ η / 2 := by
      have hsupp_diff : ∀ x ∉ K₀, g (x - z) - g x = 0 := fun x hx => by
        have hx_gt : max R 0 + 1 < ‖x‖ := by
          simpa [K₀, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have := hR hm; simp only [Metric.mem_closedBall, dist_zero_right] at this
          linarith [le_max_left R 0]
        have hg2 : g (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have := hR hm; simp only [Metric.mem_closedBall, dist_zero_right] at this
          linarith [norm_sub_norm_le x z, le_max_left R 0]
        simp [hg1, hg2]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₀) (fun x hx => by
        simp [hsupp_diff x hx])]
      calc ∫ x in K₀, ‖g (x - z) - g x‖
          ≤ ∫ _ in K₀, ((η / 2) / ((volume K₀).toReal + 1)) :=
            setIntegral_mono_on
              (((hgcont.comp (continuous_id.sub continuous_const)).sub hgcont).norm.continuousOn.integrableOn_compact hK₀)
              (integrableOn_const hK₀.measure_lt_top.ne) hK₀.isClosed.measurableSet fun x _ =>
                le_of_lt (hδ₁ (by simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hz.trans hε_δ₁))
        _ = (volume K₀).toReal * ((η / 2) / ((volume K₀).toReal + 1)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ ≤ η / 2 := by
            have hle1 : (volume K₀).toReal / ((volume K₀).toReal + 1) ≤ 1 := by
              rw [div_le_one hvol_pos]; linarith
            calc (volume K₀).toReal * ((η / 2) / ((volume K₀).toReal + 1))
                = ((volume K₀).toReal / ((volume K₀).toReal + 1)) * (η / 2) := by ring
              _ ≤ 1 * (η / 2) := by gcongr
              _ = η / 2 := one_mul _
    have hg_int : Integrable g := hgcont.integrable_of_hasCompactSupport hgsupp
    have h1 : Integrable (fun x => ‖f₀ (x - z) - g (x - z)‖) := ((hf₀.sub hg_int).comp_sub_right z).norm
    have h2 : Integrable (fun x => ‖g (x - z) - g x‖) :=
      ((hg_int.comp_sub_right z).sub hg_int).norm
    have h3 : Integrable (fun x => ‖g x - f₀ x‖) := (hg_int.sub hf₀).norm
    have hi : Integrable (fun x => ‖f₀ (x - z) - f₀ x‖) := ((hf₀.comp_sub_right z).sub hf₀).norm
    have hle : ∫ x, ‖f₀ (x - z) - f₀ x‖ ≤
        (∫ x, ‖f₀ (x - z) - g (x - z)‖) + (∫ x, ‖g (x - z) - g x‖) + (∫ x, ‖g x - f₀ x‖) := by
      calc ∫ x, ‖f₀ (x - z) - f₀ x‖
          ≤ ∫ x, (‖f₀ (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖ + ‖g x - f₀ x‖) :=
            integral_mono hi ((h1.add h2).add h3) fun x => by
              calc ‖f₀ (x - z) - f₀ x‖
                  = ‖(f₀ (x - z) - g (x - z)) + (g (x - z) - g x) + (g x - f₀ x)‖ := by abel_nf
                _ ≤ ‖(f₀ (x - z) - g (x - z)) + (g (x - z) - g x)‖ + ‖g x - f₀ x‖ := norm_add_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ = (∫ x, ‖f₀ (x - z) - g (x - z)‖) + (∫ x, ‖g (x - z) - g x‖) + (∫ x, ‖g x - f₀ x‖) := by
            rw [integral_add (f := fun x => ‖f₀ (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖)
                  (h1.add h2) h3, integral_add h1 h2]
    have he1 : ∫ x, ‖f₀ (x - z) - g (x - z)‖ = ∫ x, ‖f₀ x - g x‖ :=
      integral_sub_right_eq_self (fun x => ‖f₀ x - g x‖) z
    have he3 : ∫ x, ‖g x - f₀ x‖ = ∫ x, ‖f₀ x - g x‖ := by
      congr 1; ext x; exact norm_sub_rev (g x) (f₀ x)
    linarith [hshift_g, hgl]
  obtain ⟨_, hint_rhs, hbound⟩ := mollify_sub_integrable_and_le hε hf₀
  refine hbound.trans ?_
  calc ∫ z, ρ z * ∫ x, ‖f₀ (x - z) - f₀ x‖
      ≤ ∫ z, ρ z * η :=
        integral_mono hint_rhs (hρ_integrable.mul_const η) fun z => by
          by_cases hz : ρ z = 0
          · simp [hz]
          · exact mul_le_mul_of_nonneg_left (hshift_f z (hρ_supp z hz)) (hρ_nn z)
    _ = η := by rw [integral_mul_const, hρ_int, one_mul]

/-! ### Section 6: Main theorem -/

lemma main_proof :
    ∀ Ω : Set (Fin 3 → ℝ),
      IsOpen Ω →
      Convex ℝ Ω →
      ∀ f : (Fin 3 → ℝ) → Fin 3 → ℝ,
        LocallyIntegrableOn f Ω →
        IsWeaklyDivFree Ω f →
        ∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
          LocallyIntegrableOn g Ω ∧ IsWeakCurlOf Ω g f := by
  intro Ω hΩ hconv f hf hdiv
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    set B := Metric.closedBall x₀ (r₀ / 2)
    have hB : IsCompact B := isCompact_closedBall x₀ (r₀ / 2)
    have hB_sub : B ⊆ Ω := (Metric.closedBall_subset_ball (by linarith)).trans hr₀_sub
    have hB_pos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos
        (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by linarith : 0 < r₀ / 2))
          (measure_mono Metric.ball_subset_closedBall)).ne'
        hB.measure_lt_top.ne
    have hPg_loc : LocallyIntegrableOn (poincareAvg B f) Ω :=
      locallyIntegrableOn_poincareAvg hΩ hconv hB hB_sub hf
    refine ⟨poincareAvg B f, hPg_loc, ?_⟩
    intro Φ hΦ hsupp hΦ_sub
    set K := tsupport Φ
    have hK : IsCompact K := hsupp.isCompact
    set C := segmentHull B K
    have hC : IsCompact C := isCompact_segmentHull hB hK
    have hC_sub : C ⊆ Ω := segmentHull_subset hconv hB_sub hΦ_sub
    have hC_int : IntegrableOn f C := hf.integrableOn_compact_subset hC_sub hC
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hC.exists_cthickening_subset_open hΩ hC_sub
    set Cδ := Metric.cthickening δ C
    have hCδ : IsCompact Cδ := hC.cthickening
    set f₀ := Cδ.indicator f
    have hf₀_int : Integrable f₀ :=
      (integrable_indicator_iff hCδ.isClosed.measurableSet).2
        (hf.integrableOn_compact_subset hδ_sub hCδ)
    have hf₀_eq_C : ∀ y ∈ C, f₀ y = f y := fun y hy =>
      indicator_of_mem (Metric.self_subset_cthickening C hy) f
    have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
    obtain ⟨AΦ, hAΦ⟩ := hsupp.exists_bound_of_continuous hΦ1.continuous
    obtain ⟨Ac, hAc⟩ := (hasCompactSupport_curl hsupp).exists_bound_of_continuous (continuous_curl hΦ1)
    have hAΦ_nn : 0 ≤ AΦ := (norm_nonneg _).trans (hAΦ 0)
    have hAc_nn : 0 ≤ Ac := (norm_nonneg _).trans (hAc 0)
    let f' := hC_int.aestronglyMeasurable.mk f
    have hf'_meas : Measurable f' := hC_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf'_ae : f =ᵐ[volume.restrict C] f' := hC_int.aestronglyMeasurable.ae_eq_mk
    have hK_sub_C : K ⊆ C := fun x hx => by
      simpa using mem_segmentHull (Metric.mem_closedBall_self (by linarith) : x₀ ∈ B) hx ⟨zero_le_one, le_rfl⟩
    have hf'_ae_K : f =ᵐ[volume.restrict K] f' :=
      ae_restrict_of_ae_restrict_of_subset hK_sub_C hf'_ae
    have hPf_ae_K : poincareAvg B f' =ᵐ[volume.restrict K] poincareAvg B f :=
      poincareAvg_ae_eq_mk hB hK hf'_ae
    have hf_K : IntegrableOn f K := hf.integrableOn_compact_subset hΦ_sub hK
    have hPf_K : IntegrableOn (poincareAvg B f) K := hPg_loc.integrableOn_compact_subset hΦ_sub hK
    have hdot_int_f : IntegrableOn (fun x => dot (f x) (Φ x)) K :=
      (hf_K.norm.const_mul (3 * AΦ)).mono'
        (continuous_dot_pair.comp_aestronglyMeasurable
          (hf_K.aestronglyMeasurable.prodMk hΦ1.continuous.aestronglyMeasurable))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          calc |dot (f x) (Φ x)| ≤ 3 * ‖f x‖ * ‖Φ x‖ := abs_dot_le _ _
            _ ≤ 3 * ‖f x‖ * AΦ := by gcongr; exact hAΦ x
            _ = 3 * AΦ * ‖f x‖ := by ring)
    have hdot_int_Pf : IntegrableOn (fun x => dot (poincareAvg B f x) (curl Φ x)) K :=
      (hPf_K.norm.const_mul (3 * Ac)).mono'
        (continuous_dot_pair.comp_aestronglyMeasurable
          (hPf_K.aestronglyMeasurable.prodMk (continuous_curl hΦ1).aestronglyMeasurable))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          calc |dot (poincareAvg B f x) (curl Φ x)| ≤ 3 * ‖poincareAvg B f x‖ * ‖curl Φ x‖ := abs_dot_le _ _
            _ ≤ 3 * ‖poincareAvg B f x‖ * Ac := by gcongr; exact hAc x
            _ = 3 * Ac * ‖poincareAvg B f x‖ := by ring)
    have hdiff_le : ∀ η > 0,
        |(∫ x in Ω, dot (f x) (Φ x)) - (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))| ≤ η := by
      intro η hη
      obtain ⟨R₀, hR₀⟩ := (hB.prod hK).isBounded.subset_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ))
      set R := 2 * max R₀ 0
      set M := (volume B).toReal⁻¹ * (8 * R * ((volume K).toReal + (volume B).toReal))
      have hM_nn : 0 ≤ M := by positivity
      set η' := η / (3 * (AΦ + M * Ac) + 1)
      have hη'_pos : 0 < η' := by positivity
      obtain ⟨δ', hδ'_pos, hδ'_est⟩ := tendsto_mollify_L1 hf₀_int η' hη'_pos
      set ε := min (δ / 2) (δ' / 2)
      have hε_pos : 0 < ε := by positivity
      have hε_δ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
      have hε_δ' : ε < δ' := (min_le_right _ _).trans_lt (by linarith)
      set fε := mollify ε hε_pos f₀
      have hfε_cd : ContDiff ℝ 1 fε := mollify_contDiff hε_pos hf₀_int
      have hfε_div : ∀ y ∈ C, div fε y = 0 := fun y hy =>
        mollify_div_eq_zero hΩ hε_pos hδ_sub
          (fun x hx z hz =>
            Metric.closedBall_subset_cthickening hx δ
              (Metric.closedBall_subset_closedBall (le_of_lt hε_δ) hz))
          hf₀_int hdiv hy
      have hfε_eq : ∫ x in Ω, dot (fε x) (Φ x) = ∫ x in Ω, dot (poincareAvg B fε x) (curl Φ x) :=
        integral_poincareAvg_curl_smooth hB hB_pos hfε_cd hΦ hsupp hΦ_sub
          (fun y hy => hfε_div y hy)
      obtain ⟨hmoll_int, _, _⟩ := mollify_sub_integrable_and_le hε_pos hf₀_int
      have hL1_C : ∫ x in C, ‖fε x - f' x‖ ≤ η' := by
        calc ∫ x in C, ‖fε x - f' x‖
            = ∫ x in C, ‖fε x - f₀ x‖ :=
              integral_congr_ae (by
                filter_upwards [ae_restrict_mem hC.isClosed.measurableSet, hf'_ae] with x hx hfx
                rw [← hfx, hf₀_eq_C x hx])
          _ ≤ ∫ x, ‖fε x - f₀ x‖ :=
              setIntegral_le_integral hmoll_int (ae_of_all _ fun _ => norm_nonneg _)
          _ ≤ η' := hδ'_est ε hε_pos hε_δ'
      have hdot_int_fε : IntegrableOn (fun x => dot (fε x) (Φ x)) K :=
        (continuous_dot_pair.comp (hfε_cd.continuous.prodMk hΦ1.continuous)).continuousOn.integrableOn_compact hK
      have hterm1 : |(∫ x in Ω, dot (f x) (Φ x)) - (∫ x in Ω, dot (fε x) (Φ x))| ≤
          3 * AΦ * η' := by
        have hred1 : ∫ x in Ω, dot (f x) (Φ x) = ∫ x in K, dot (f x) (Φ x) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub hm))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport hx])]
        have hred2 : ∫ x in Ω, dot (fε x) (Φ x) = ∫ x in K, dot (fε x) (Φ x) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub hm))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport hx])]
        rw [hred1, hred2, ← integral_sub hdot_int_f hdot_int_fε]
        calc |∫ x in K, (dot (f x) (Φ x) - dot (fε x) (Φ x))|
            ≤ ∫ x in K, |dot (f x) (Φ x) - dot (fε x) (Φ x)| := abs_integral_le_integral_abs
          _ ≤ ∫ x in K, (3 * AΦ) * ‖fε x - f' x‖ :=
              integral_mono_ae (hdot_int_f.sub hdot_int_fε).abs
                (((hfε_cd.continuous.continuousOn.integrableOn_compact hK).sub
                  (hf_K.congr_fun_ae hf'_ae_K)).norm.const_mul (3 * AΦ))
                (by
                  filter_upwards [hf'_ae_K] with x hfx
                  rw [← dot_sub_left, hfx]
                  calc |dot (f' x - fε x) (Φ x)| ≤ 3 * ‖f' x - fε x‖ * ‖Φ x‖ := abs_dot_le _ _
                    _ ≤ 3 * ‖f' x - fε x‖ * AΦ := by gcongr; exact hAΦ x
                    _ = (3 * AΦ) * ‖fε x - f' x‖ := by rw [norm_sub_rev]; ring)
          _ = (3 * AΦ) * ∫ x in K, ‖fε x - f' x‖ := integral_const_mul _ _
          _ ≤ (3 * AΦ) * ∫ x in C, ‖fε x - f' x‖ := by
              have hmono : ∫ x in K, ‖fε x - f' x‖ ≤ ∫ x in C, ‖fε x - f' x‖ :=
                setIntegral_mono_set
                  (((hfε_cd.continuous.continuousOn.integrableOn_compact hC).sub
                    (hC_int.congr_fun_ae hf'_ae)).norm)
                  (ae_of_all _ fun x => norm_nonneg (fε x - f' x))
                  (Eventually.of_forall hK_sub_C)
              exact mul_le_mul_of_nonneg_left hmono (by positivity)
          _ ≤ 3 * AΦ * η' := by gcongr
      have hPfε_K : IntegrableOn (poincareAvg B fε) K :=
        poincareAvg_integrableOn hB hK hfε_cd.continuous.measurable (hfε_cd.continuous.continuousOn.integrableOn_compact hC)
      have hdot_int_Pfε : IntegrableOn (fun x => dot (poincareAvg B fε x) (curl Φ x)) K :=
        (hPfε_K.norm.const_mul (3 * Ac)).mono'
          (continuous_dot_pair.comp_aestronglyMeasurable
            (hPfε_K.aestronglyMeasurable.prodMk (continuous_curl hΦ1).aestronglyMeasurable))
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            calc |dot (poincareAvg B fε x) (curl Φ x)| ≤ 3 * ‖poincareAvg B fε x‖ * ‖curl Φ x‖ := abs_dot_le _ _
              _ ≤ 3 * ‖poincareAvg B fε x‖ * Ac := by gcongr; exact hAc x
              _ = 3 * Ac * ‖poincareAvg B fε x‖ := by ring)
      have hPsub_ae : poincareAvg B (fun y => fε y - f' y) =ᵐ[volume.restrict K]
          fun x => poincareAvg B fε x - poincareAvg B f x := by
        filter_upwards [hPf_ae_K,
          (poincareAvg_integrable_triple hB hK hfε_cd.continuous.measurable
            (hfε_cd.continuous.continuousOn.integrableOn_compact hC)).prod_right_ae,
          (poincareAvg_integrable_triple hB hK hf'_meas
            (hC_int.congr_fun_ae hf'_ae)).prod_right_ae] with x hPfx h1x h2x
        rw [← hPfx]; simp only [poincareAvg, ← smul_sub]
        congr 1
        have hi1 : IntegrableOn (fun a => ∫ t in Icc (0 : ℝ) 1, homotopyKernel fε a t x) B :=
          h1x.integral_prod_left
        have hi2 : IntegrableOn (fun a => ∫ t in Icc (0 : ℝ) 1, homotopyKernel f' a t x) B :=
          h2x.integral_prod_left
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [h1x.prod_right_ae, h2x.prod_right_ae] with a ha1 ha2
        rw [← integral_sub ha1 ha2]
        congr 1; ext t i
        simp only [homotopyKernel, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        fin_cases i <;> simp [cross] <;> ring
      have hP_enorm : ∫⁻ x in K, ‖poincareAvg B (fun y => fε y - f' y) x‖ₑ ≤
          ENNReal.ofReal M * ∫⁻ y in C, ‖fε y - f' y‖ₑ :=
        poincareAvg_enorm_bound_of_R hB hK (by positivity)
          (fun a ha x hx => by
            have hmem : (a, x) ∈ Metric.closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) R₀ := hR₀ ⟨ha, hx⟩
            simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
            calc ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
              _ ≤ max R₀ 0 + max R₀ 0 := add_le_add
                  ((le_max_right _ _).trans (hmem.trans (le_max_left _ _)))
                  ((le_max_left _ _).trans (hmem.trans (le_max_left _ _)))
              _ = R := by ring)
          (hfε_cd.continuous.measurable.sub hf'_meas)
      have hP_L1 : ∫ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖ ≤ M * η' := by
        have hint_diff : IntegrableOn (fun y => ‖fε y - f' y‖) C :=
          ((hfε_cd.continuous.continuousOn.integrableOn_compact hC).sub
            (hC_int.congr_fun_ae hf'_ae)).norm
        have h1 : ENNReal.ofReal (∫ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖) ≤
            ENNReal.ofReal (M * ∫ y in C, ‖fε y - f' y‖) := by
          have hLHS : ENNReal.ofReal (∫ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖) =
              ∫⁻ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖ₑ := by
            rw [ofReal_integral_eq_lintegral_ofReal
              (f := fun x => ‖poincareAvg B fε x - poincareAvg B f x‖)
              (hPfε_K.sub hPf_K).norm (ae_of_all _ fun _ => norm_nonneg _)]
            simp_rw [ofReal_norm]
          rw [hLHS, ENNReal.ofReal_mul hM_nn,
              ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => norm_nonneg _)]
          simp_rw [ofReal_norm]
          calc ∫⁻ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖ₑ
              = ∫⁻ x in K, ‖poincareAvg B (fun y => fε y - f' y) x‖ₑ :=
                lintegral_congr_ae (by filter_upwards [hPsub_ae] with x hx; rw [hx])
            _ ≤ ENNReal.ofReal M * ∫⁻ y in C, ‖fε y - f' y‖ₑ := hP_enorm
        have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_nn (integral_nonneg fun _ => norm_nonneg _))).1 h1
        exact h2.trans (by gcongr)
      have hterm2 : |(∫ x in Ω, dot (poincareAvg B fε x) (curl Φ x)) -
          (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))| ≤ 3 * M * Ac * η' := by
        have hred1 : ∫ x in Ω, dot (poincareAvg B fε x) (curl Φ x) =
            ∫ x in K, dot (poincareAvg B fε x) (curl Φ x) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub (tsupport_curl_subset hm)))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (tsupport_curl_subset hm))])]
        have hred2 : ∫ x in Ω, dot (poincareAvg B f x) (curl Φ x) =
            ∫ x in K, dot (poincareAvg B f x) (curl Φ x) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (hΦ_sub (tsupport_curl_subset hm)))]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                simp [dot, image_eq_zero_of_notMem_tsupport (fun hm => hx (tsupport_curl_subset hm))])]
        rw [hred1, hred2, ← integral_sub hdot_int_Pfε hdot_int_Pf]
        calc |∫ x in K, (dot (poincareAvg B fε x) (curl Φ x) - dot (poincareAvg B f x) (curl Φ x))|
            ≤ ∫ x in K, |dot (poincareAvg B fε x) (curl Φ x) - dot (poincareAvg B f x) (curl Φ x)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in K, (3 * Ac) * ‖poincareAvg B fε x - poincareAvg B f x‖ :=
              integral_mono (hdot_int_Pfε.sub hdot_int_Pf).abs
                ((hPfε_K.sub hPf_K).norm.const_mul (3 * Ac)) fun x => by
                  rw [← dot_sub_left]
                  calc |dot (poincareAvg B fε x - poincareAvg B f x) (curl Φ x)|
                      ≤ 3 * ‖poincareAvg B fε x - poincareAvg B f x‖ * ‖curl Φ x‖ := abs_dot_le _ _
                    _ ≤ 3 * ‖poincareAvg B fε x - poincareAvg B f x‖ * Ac := by gcongr; exact hAc x
                    _ = (3 * Ac) * ‖poincareAvg B fε x - poincareAvg B f x‖ := by ring
          _ = (3 * Ac) * ∫ x in K, ‖poincareAvg B fε x - poincareAvg B f x‖ := integral_const_mul _ _
          _ ≤ (3 * Ac) * (M * η') := by gcongr
          _ = 3 * M * Ac * η' := by ring
      calc |(∫ x in Ω, dot (f x) (Φ x)) - (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))|
          ≤ |(∫ x in Ω, dot (f x) (Φ x)) - (∫ x in Ω, dot (fε x) (Φ x))| +
            |(∫ x in Ω, dot (poincareAvg B fε x) (curl Φ x)) -
              (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))| := by
            rw [hfε_eq]; exact abs_sub_le _ _ _
        _ ≤ 3 * AΦ * η' + 3 * M * Ac * η' := add_le_add hterm1 hterm2
        _ ≤ (3 * (AΦ + M * Ac) + 1) * η' := by nlinarith
        _ = η := mul_div_cancel₀ η (by positivity)
    exact sub_eq_zero.1 (by
      by_contra hne
      have hpos : 0 < |(∫ x in Ω, dot (f x) (Φ x)) -
          (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))| := abs_pos.2 hne
      have hle := hdiff_le (|(∫ x in Ω, dot (f x) (Φ x)) -
          (∫ x in Ω, dot (poincareAvg B f x) (curl Φ x))| / 2) (half_pos hpos)
      linarith)
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨0, fun _ hx => hx.elim, fun _ _ _ _ => by simp⟩

end MO245089

theorem OMA.solution : type_of% @OMA.S_mo_245089.main := MO245089.main_proof
