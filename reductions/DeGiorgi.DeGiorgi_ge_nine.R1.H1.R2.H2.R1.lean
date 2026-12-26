import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2

-- Credit: @bigdegenenergy

/-!
Reduction of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H2` (finite-ball minimal Allen-Cahn solver
above a `C^2` subsolution in `[-1, 1]`) via the classical Sattinger/Amann monotone iteration
scheme for `(-Delta + 2) w_{n+1} = 3 w_n - w_n^3` with Dirichlet boundary data `u_sub`.

In `main` and its helper lemmas, we prove unconditionally in Lean 4:
1. Classical maximum principle on a ball `B(0, R)` for the screened-Poisson operator `-Delta + 2`
   (`ball_max_principle_screened`).
2. Monotonicity of the shifted Allen-Cahn nonlinearity `t |-> 3 t - t^3` on `[-1, 1]`
   (`cubic_mono`).
3. Recursive construction of the monotone iteration sequence `w_n` with `w_0 = u_sub`,
   `u_sub <= w_n <= w_{n+1} <= 1` on `closedBall 0 R`, and `w_n <= v` for every global `C^2`
   supersolution `v` in `[u_sub, 1]`.
4. Passing to the pointwise limit `w(x) = lim w_n(x)` preserves `u_sub <= w <= 1` and
   minimality `w <= v` below every global `C^2` supersolution `v`.

The two open hypotheses isolate the standard linear elliptic PDE and local regularity steps:
- `H1`: Classical Dirichlet solver on a ball `B(0, R)` for the linear screened-Poisson equation
  `-Delta u + 2 u = f` with `u = g` on `sphere 0 R`.
- `H2`: Interior `C^2` regularity of the pointwise limit of a uniformly bounded monotone
  increasing sequence of iterates solving `-Delta w_{n+1} + 2 w_{n+1} = 3 w_n - w_n^3` on `B(0, R)`.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

/-- Linear screened-Poisson Dirichlet solver on a ball `B(0, R)` in `R^9`: given `C^2` boundary
data `g` on `R^9` and a forcing term `f` that is `C^2` on `B(0, R)` and continuous on
`closedBall 0 R`, there exists `u` in `C^2(B(0, R))` continuous on `closedBall 0 R` solving
`-Delta u + 2 u = f` in `B(0, R)` and `u = g` on `||x|| = R`. -/
def H1 : Prop :=
  ∀ (R : ℝ), 0 < R →
    ∀ (g f : ℝ^9 → ℝ),
      ContDiff ℝ 2 g →
      ContDiffOn ℝ 2 f (Metric.ball 0 R) →
      ContinuousOn f (Metric.closedBall 0 R) →
      ∃ u : ℝ^9 → ℝ,
        ContDiffOn ℝ 2 u (Metric.ball 0 R) ∧
        ContinuousOn u (Metric.closedBall 0 R) ∧
        (∀ x : ℝ^9, ‖x‖ < R → -(Δ u) x + 2 * u x = f x) ∧
        (∀ x : ℝ^9, ‖x‖ = R → u x = g x)

/-- Interior `C^2` limit of monotone bounded screened-Poisson iterates on `B(0, R)`: if
`w_n` is a monotone increasing sequence of `C^2` functions on `B(0, R)` valued in `[-1, 1]`
satisfying `-Delta w_{n+1} + 2 w_{n+1} = 3 w_n - w_n^3`, then its pointwise limit `u` is
`C^2` on `B(0, R)` and solves `Delta u + u - u^3 = 0` on `B(0, R)`. -/
def H2 : Prop :=
  ∀ (R : ℝ), 0 < R →
    ∀ (w : ℕ → ℝ^9 → ℝ),
      (∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R)) →
      (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1 ∧ w n x ≤ w (n + 1) x) →
      (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
        -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3) →
      ∃ u : ℝ^9 → ℝ,
        ContDiffOn ℝ 2 u (Metric.ball 0 R) ∧
        ∀ x : ℝ^9, ‖x‖ < R →
          Tendsto (fun n => w n x) atTop (𝓝 (u x)) ∧ (Δ u) x + u x - (u x) ^ 3 = 0

section

private lemma trace_lines_at {f : ℝ^9 → ℝ} {x : ℝ^9} (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x = ∑ i : Fin 9,
      deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin 9) ℝ i)))) 0 := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := b i
  have hnh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => x + t • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev : (fun t : ℝ => deriv (fun s : ℝ => f (x + s • d)) t) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (x + t • d) d) := by
    filter_upwards [hc.tendsto.eventually (by simpa using hnh)] with t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using (((hasDerivAt_id t).smul_const d).const_add x)
    exact (ht.hasFDerivAt.comp_hasDerivAt t hl).deriv
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • d) := by
    simpa using (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hl0 : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have hline : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • d))
      (fderiv ℝ (fderiv ℝ f) x d) 0 := hfd.comp_hasDerivAt 0 hl0
  have hcomp := hline.clm_apply (hasDerivAt_const (0 : ℝ) d)
  have hderiv2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • d) d)
      (iteratedFDeriv ℝ 2 f x ![d, d]) 0 := by
    rw [iteratedFDeriv_two_apply]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero] using hcomp
  rw [hev.deriv_eq, hderiv2.deriv]

private lemma laplacian_nonneg_of_isLocalMin {f : ℝ^9 → ℝ} {x : ℝ^9}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) : 0 ≤ (Δ f) x := by
  rw [trace_lines_at hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let d := EuclideanSpace.basisFun (Fin 9) ℝ i
  let g : ℝ → ℝ := fun t => f (x + t • d)
  have hc_line : ContinuousAt (fun t : ℝ => x + t • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmin : IsLocalMin g 0 := by
    have hm' : ∀ᶠ y in 𝓝 x, f x ≤ f y := hm
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f x ≤ f (x + t • d) :=
      hc_line.tendsto.eventually (by simpa using hm')
    filter_upwards [hev] with t ht
    simpa [g] using ht
  by_contra! h
  have hc : ContinuousAt g 0 :=
    ContinuousAt.comp (f := fun t : ℝ => x + t • d) (g := f)
      (by simpa using hf.continuousAt) hc_line
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 := (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  linarith

private lemma ball_max_principle_screened {R : ℝ} (hR : 0 < R) {z : ℝ^9 → ℝ}
    (hz_reg : ContDiffOn ℝ 2 z (Metric.ball 0 R))
    (hz_cont : ContinuousOn z (Metric.closedBall 0 R))
    (hz_pde : ∀ x : ℝ^9, ‖x‖ < R → 0 ≤ -(Δ z) x + 2 * z x)
    (hz_bdry : ∀ x : ℝ^9, ‖x‖ = R → 0 ≤ z x) :
    ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ z x := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ^9) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : ℝ^9) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hz_cont
  intro x hx
  have hx_mem : x ∈ Metric.closedBall (0 : ℝ^9) R := by rwa [Metric.mem_closedBall, dist_zero_right]
  refine le_trans ?_ (hx₀_min hx_mem)
  have hx₀_le : ‖x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_mem
  by_cases hbd : ‖x₀‖ = R
  · exact hz_bdry x₀ hbd
  · have hx₀_lt : ‖x₀‖ < R := lt_of_le_of_ne hx₀_le hbd
    have hx₀_ball : x₀ ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd : ContDiffAt ℝ 2 z x₀ := hz_reg.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hlmin : IsLocalMin z x₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      exact hx₀_min (Metric.ball_subset_closedBall hy)
    have hΔ : 0 ≤ (Δ z) x₀ := laplacian_nonneg_of_isLocalMin hcd hlmin
    have hpde := hz_pde x₀ hx₀_lt
    linarith

private lemma cubic_mono {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    3 * a - a ^ 3 ≤ 3 * b - b ^ 3 := by
  have hfac : (3 * b - b ^ 3) - (3 * a - a ^ 3) = (b - a) * (3 - (b ^ 2 + b * a + a ^ 2)) := by
    ring
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2 : b ^ 2 + b * a + a ^ 2 ≤ 3 := by
    have s1 : a ^ 2 ≤ 1 := by nlinarith
    have s2 : b ^ 2 ≤ 1 := by nlinarith
    have s3 : b * a ≤ 1 := by nlinarith [sq_nonneg (a - b)]
    linarith
  nlinarith

end

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2.H2 := by
  intro hlin hlim u_sub hsub_reg hsub_bd hsub_pde k
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have step : ∀ (f : ℝ^9 → ℝ),
      ContDiffOn ℝ 2 f (Metric.ball 0 R) →
      ContinuousOn f (Metric.closedBall 0 R) →
      ∃ u : ℝ^9 → ℝ,
        ContDiffOn ℝ 2 u (Metric.ball 0 R) ∧
        ContinuousOn u (Metric.closedBall 0 R) ∧
        (∀ x : ℝ^9, ‖x‖ < R → -(Δ u) x + 2 * u x = 3 * f x - (f x) ^ 3) ∧
        (∀ x : ℝ^9, ‖x‖ = R → u x = u_sub x) := by
    intro f hf_reg hf_cont
    have h3_reg : ContDiffOn ℝ 2 (fun x => 3 * f x - (f x) ^ 3) (Metric.ball 0 R) :=
      (contDiffOn_const.mul hf_reg).sub (hf_reg.pow 3)
    have h3_cont : ContinuousOn (fun x => 3 * f x - (f x) ^ 3) (Metric.closedBall 0 R) :=
      (continuousOn_const.mul hf_cont).sub (hf_cont.pow 3)
    exact hlin R hR u_sub (fun x => 3 * f x - (f x) ^ 3) hsub_reg h3_reg h3_cont
  classical
  let nextW : (ℝ^9 → ℝ) → (ℝ^9 → ℝ) := fun f =>
    if h : ContDiffOn ℝ 2 f (Metric.ball 0 R) ∧ ContinuousOn f (Metric.closedBall 0 R) then
      Classical.choose (step f h.1 h.2)
    else f
  let w : ℕ → ℝ^9 → ℝ := fun n => Nat.rec u_sub (fun _ prev => nextW prev) n
  have hw_reg_cont : ∀ n : ℕ,
      ContDiffOn ℝ 2 (w n) (Metric.ball 0 R) ∧ ContinuousOn (w n) (Metric.closedBall 0 R) := by
    intro n
    induction n with
    | zero => exact ⟨hsub_reg.contDiffOn, hsub_reg.continuous.continuousOn⟩
    | succ n ih =>
      change ContDiffOn ℝ 2 (nextW (w n)) (Metric.ball 0 R) ∧
        ContinuousOn (nextW (w n)) (Metric.closedBall 0 R)
      dsimp [nextW]
      rw [dif_pos ih]
      have hsp := Classical.choose_spec (step (w n) ih.1 ih.2)
      exact ⟨hsp.1, hsp.2.1⟩
  have hw_step_eq : ∀ n : ℕ,
      (∀ x : ℝ^9, ‖x‖ < R → -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3) ∧
      (∀ x : ℝ^9, ‖x‖ = R → w (n + 1) x = u_sub x) := by
    intro n
    have ih := hw_reg_cont n
    change (∀ x : ℝ^9, ‖x‖ < R →
        -(Δ (nextW (w n))) x + 2 * nextW (w n) x = 3 * w n x - (w n x) ^ 3) ∧
      (∀ x : ℝ^9, ‖x‖ = R → nextW (w n) x = u_sub x)
    dsimp [nextW]
    rw [dif_pos ih]
    have hsp := Classical.choose_spec (step (w n) ih.1 ih.2)
    exact ⟨hsp.2.2.1, hsp.2.2.2⟩
  -- Prove u_sub <= w_0 <= w_1 <= ... <= 1 on closedBall 0 R
  have hw_le_one : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ ≤ R → -1 ≤ w n x ∧ w n x ≤ 1 := by
    intro n
    induction n with
    | zero => intro x _; exact hsub_bd x
    | succ n ih =>
      have hlo : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ w (n + 1) x - (-1) := by
        refine ball_max_principle_screened hR
          ((hw_reg_cont (n + 1)).1.sub contDiffOn_const)
          ((hw_reg_cont (n + 1)).2.sub continuousOn_const) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
          have hcd1 : ContDiffAt ℝ 2 (w (n + 1)) x :=
            (hw_reg_cont (n + 1)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hΔsub : (Δ (fun y => w (n + 1) y - (-1))) x = (Δ (w (n + 1))) x := by
            change (Δ (w (n + 1) - (fun _ : ℝ^9 => (-1 : ℝ)))) x = _
            rw [hcd1.laplacian_sub contDiffAt_const]
            have h0 : (Δ (fun _ : ℝ^9 => (-1 : ℝ))) x = 0 := by
              rw [trace_lines_at contDiffAt_const]
              simp
            rw [h0, sub_zero]
          rw [hΔsub]
          have hstep := (hw_step_eq n).1 x hx
          have hbd := ih x hx.le
          have hcub := cubic_mono (le_refl (-1 : ℝ)) hbd.1 hbd.2
          linarith
        · intro x hx
          rw [(hw_step_eq n).2 x hx]
          linarith [(hsub_bd x).1]
      have hhi : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ 1 - w (n + 1) x := by
        refine ball_max_principle_screened hR
          (contDiffOn_const.sub (hw_reg_cont (n + 1)).1)
          (continuousOn_const.sub (hw_reg_cont (n + 1)).2) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
          have hcd1 : ContDiffAt ℝ 2 (w (n + 1)) x :=
            (hw_reg_cont (n + 1)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hΔsub : (Δ (fun y => (1 : ℝ) - w (n + 1) y)) x = -(Δ (w (n + 1))) x := by
            change (Δ ((fun _ : ℝ^9 => (1 : ℝ)) - w (n + 1))) x = _
            rw [contDiffAt_const.laplacian_sub hcd1]
            have h0 : (Δ (fun _ : ℝ^9 => (1 : ℝ))) x = 0 := by
              rw [trace_lines_at contDiffAt_const]
              simp
            rw [h0, zero_sub]
          rw [hΔsub]
          have hstep := (hw_step_eq n).1 x hx
          have hbd := ih x hx.le
          have hcub := cubic_mono hbd.1 hbd.2 (le_refl (1 : ℝ))
          linarith
        · intro x hx
          rw [(hw_step_eq n).2 x hx]
          linarith [(hsub_bd x).2]
      intro x hx
      exact ⟨by linarith [hlo x hx], by linarith [hhi x hx]⟩
  have hw_mono : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ ≤ R → w n x ≤ w (n + 1) x := by
    intro n
    induction n with
    | zero =>
      have hdiff : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ w 1 x - u_sub x := by
        refine ball_max_principle_screened hR
          ((hw_reg_cont 1).1.sub hsub_reg.contDiffOn)
          ((hw_reg_cont 1).2.sub hsub_reg.continuous.continuousOn) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
          have hcd1 : ContDiffAt ℝ 2 (w 1) x :=
            (hw_reg_cont 1).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hΔsub : (Δ (fun y => w 1 y - u_sub y)) x = (Δ (w 1)) x - (Δ u_sub) x :=
            hcd1.laplacian_sub hsub_reg.contDiffAt
          rw [hΔsub]
          have hstep := (hw_step_eq 0).1 x hx
          have hsp := hsub_pde x
          change -(Δ (w 1)) x + 2 * w 1 x = 3 * u_sub x - (u_sub x) ^ 3 at hstep
          linarith
        · intro x hx
          have h1 := (hw_step_eq 0).2 x hx
          change w 1 x = u_sub x at h1
          linarith
      intro x hx
      change u_sub x ≤ w 1 x
      linarith [hdiff x hx]
    | succ n ih =>
      have hdiff : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ w (n + 2) x - w (n + 1) x := by
        refine ball_max_principle_screened hR
          ((hw_reg_cont (n + 2)).1.sub (hw_reg_cont (n + 1)).1)
          ((hw_reg_cont (n + 2)).2.sub (hw_reg_cont (n + 1)).2) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
          have hcd2 : ContDiffAt ℝ 2 (w (n + 2)) x :=
            (hw_reg_cont (n + 2)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hcd1 : ContDiffAt ℝ 2 (w (n + 1)) x :=
            (hw_reg_cont (n + 1)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hΔsub : (Δ (fun y => w (n + 2) y - w (n + 1) y)) x =
              (Δ (w (n + 2))) x - (Δ (w (n + 1))) x :=
            hcd2.laplacian_sub hcd1
          rw [hΔsub]
          have hs2 := (hw_step_eq (n + 1)).1 x hx
          have hs1 := (hw_step_eq n).1 x hx
          have hcub := cubic_mono (hw_le_one n x hx.le).1 (ih x hx.le) (hw_le_one (n + 1) x hx.le).2
          linarith
        · intro x hx
          rw [(hw_step_eq (n + 1)).2 x hx, (hw_step_eq n).2 x hx, sub_self]
      intro x hx
      linarith [hdiff x hx]
  have hw_ge_sub : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ ≤ R → u_sub x ≤ w n x := by
    intro n
    induction n with
    | zero => intro x _; exact le_refl _
    | succ n ih => intro x hx; exact (ih x hx).trans (hw_mono n x hx)
  have hw_le_sup : ∀ (v : ℝ^9 → ℝ), ContDiff ℝ 2 v →
      (∀ x : ℝ^9, u_sub x ≤ v x ∧ v x ≤ 1) →
      (∀ x : ℝ^9, (Δ v) x + v x - (v x) ^ 3 ≤ 0) →
      ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ ≤ R → w n x ≤ v x := by
    intro v hv_reg hv_bd hv_pde n
    induction n with
    | zero => intro x _; exact (hv_bd x).1
    | succ n ih =>
      have hdiff : ∀ x : ℝ^9, ‖x‖ ≤ R → 0 ≤ v x - w (n + 1) x := by
        refine ball_max_principle_screened hR
          (hv_reg.contDiffOn.sub (hw_reg_cont (n + 1)).1)
          (hv_reg.continuous.continuousOn.sub (hw_reg_cont (n + 1)).2) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ Metric.ball (0 : ℝ^9) R := by rwa [Metric.mem_ball, dist_zero_right]
          have hcd1 : ContDiffAt ℝ 2 (w (n + 1)) x :=
            (hw_reg_cont (n + 1)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
          have hΔsub : (Δ (fun y => v y - w (n + 1) y)) x = (Δ v) x - (Δ (w (n + 1))) x :=
            hv_reg.contDiffAt.laplacian_sub hcd1
          rw [hΔsub]
          have hs := (hw_step_eq n).1 x hx
          have hvp := hv_pde x
          have hcub := cubic_mono (hw_le_one n x hx.le).1 (ih x hx.le) (hv_bd x).2
          linarith
        · intro x hx
          rw [(hw_step_eq n).2 x hx]
          linarith [(hv_bd x).1]
      intro x hx
      linarith [hdiff x hx]
  obtain ⟨u, hu_reg, hu_lim⟩ := hlim R hR w (fun n => (hw_reg_cont n).1)
    (fun n x hx => ⟨abs_le.mpr (hw_le_one n x hx.le), hw_mono n x hx.le⟩)
    (fun n => (hw_step_eq n).1)
  refine ⟨u, hu_reg, ?_, ?_⟩
  · intro x hx
    obtain ⟨htend, hpde⟩ := hu_lim x hx
    refine ⟨ge_of_tendsto htend (Eventually.of_forall fun n => hw_ge_sub n x hx.le),
            le_of_tendsto htend (Eventually.of_forall fun n => (hw_le_one n x hx.le).2),
            hpde⟩
  · intro v hv_reg hv_bd hv_pde x hx
    exact le_of_tendsto (hu_lim x hx).1
      (Eventually.of_forall fun n => hw_le_sup v hv_reg hv_bd hv_pde n x hx.le)

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1
