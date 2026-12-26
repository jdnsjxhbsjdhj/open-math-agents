import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1
import Mathlib.Analysis.Calculus.DerivativeTest

-- Credit: @bigdegenenergy

/-!
Reduction of `DeGiorgi.DeGiorgi_ge_nine.R1.H1` (counterexample to De Giorgi's conjecture in
dimension 9) via global sub/supersolution barriers, finite-ball minimal Perron solutions,
and interior elliptic compactness.

In `main` and its helper lemmas, we prove unconditionally in Lean 4:
1. Entire-space weak maximum principle via quadratic penalization (`weak_maximum`).
2. Gaussian minorant propagation from a small ball to all of `R^9` (`gaussian_minorant`).
3. Unconditional strict vertical monotonicity amplification (`strict_vertical_deriv_of_monotone`):
   any bounded `C^2` Allen-Cahn solution on `R^9` that is vertically nondecreasing and not constant
   along the `e_0`-axis satisfies `DeGiorgi.HasPositiveDeriv u` everywhere.
4. Orthogonal Laplacian invariance under horizontal reflection `R(x) = 2 * (x 0) * e_0 - x`.
5. Minimal-solution inheritance: taking a pointwise subsequence limit of minimal finite-ball
   solutions above a vertically nondecreasing, reflection-invariant subsolution `u_sub` produces an
   entire solution `u` that inherits both vertical monotonicity and horizontal reflection symmetry.
6. Midpoint obstruction to hyperplane level sets (`level_midpoint`): `u p = u (-p) != u 0` rules
   out `DeGiorgi.HasHyperplaneLevelSets u`.

The three open hypotheses separate the remaining PDE inputs:
- `H1`: Existence of a `C^2` sub/supersolution barrier pair `(u_sub, u_sup)` on `R^9` in `[-1, 1]`
  with vertical monotonicity and horizontal reflection symmetry of `u_sub`, a non-flatness gap
  `u_sup 0 < u_sub p` on `{p 0 = 0}`, and vertical separation `u_sup (t1 * e_0) < u_sub (t2 * e_0)`.
- `H2`: Finite-ball minimal Allen-Cahn solver above any `C^2` subsolution in `[-1, 1]` (via
  monotone iteration for `(-Delta + 2) w = 3 w - w^3` with Dirichlet boundary data `u_sub`).
- `H3`: Interior elliptic compactness on expanding balls `B(0, k + 1)` for bounded `C^2` solutions
  of `Delta w + w - w^3 = 0` in `R^9`.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

/-- Barrier pillar: existence of a `C^2` sub/supersolution pair `(u_sub, u_sup)` of the
Allen-Cahn equation on `R^9` valued in `[-1, 1]`, where `u_sub` is vertically nondecreasing
and invariant under horizontal reflection, with a non-flatness gap on `{x 0 = 0}` and
vertical separation along the `e_0`-axis. -/
def H1 : Prop :=
  ∃ u_sub u_sup : ℝ^9 → ℝ,
    ContDiff ℝ 2 u_sub ∧ ContDiff ℝ 2 u_sup ∧
    (∀ x : ℝ^9, -1 ≤ u_sub x ∧ u_sub x ≤ u_sup x ∧ u_sup x ≤ 1) ∧
    (∀ x : ℝ^9, 0 ≤ (Δ u_sub) x + u_sub x - (u_sub x) ^ 3) ∧
    (∀ x : ℝ^9, (Δ u_sup) x + u_sup x - (u_sup x) ^ 3 ≤ 0) ∧
    (∀ x : ℝ^9, ∀ h : ℝ, 0 ≤ h →
      u_sub x ≤ u_sub (x + h • EuclideanSpace.single (0 : Fin 9) (1 : ℝ))) ∧
    (∀ x : ℝ^9,
      u_sub ((2 : ℝ) • (x 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) - x) = u_sub x) ∧
    (∃ p : ℝ^9, p 0 = 0 ∧ u_sup 0 < u_sub p) ∧
    (∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      u_sup (t₁ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) <
      u_sub (t₂ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)))

/-- Finite-ball Perron / monotone-iteration pillar: on every ball `B(0, k + 1)` in `R^9`,
above any `C^2` subsolution `u_sub` in `[-1, 1]`, there exists a `C^2` Allen-Cahn solution `w`
lying in `[u_sub, 1]` that stays below every global `C^2` supersolution `v` in `[u_sub, 1]`. -/
def H2 : Prop :=
  ∀ u_sub : ℝ^9 → ℝ,
    ContDiff ℝ 2 u_sub →
    (∀ x : ℝ^9, -1 ≤ u_sub x ∧ u_sub x ≤ 1) →
    (∀ x : ℝ^9, 0 ≤ (Δ u_sub) x + u_sub x - (u_sub x) ^ 3) →
    ∀ k : ℕ, ∃ w : ℝ^9 → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball 0 ((k : ℝ) + 1)) ∧
      (∀ x : ℝ^9, ‖x‖ < (k : ℝ) + 1 →
        u_sub x ≤ w x ∧ w x ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0) ∧
      (∀ v : ℝ^9 → ℝ, ContDiff ℝ 2 v →
        (∀ x : ℝ^9, u_sub x ≤ v x ∧ v x ≤ 1) →
        (∀ x : ℝ^9, (Δ v) x + v x - (v x) ^ 3 ≤ 0) →
        ∀ x : ℝ^9, ‖x‖ < (k : ℝ) + 1 → w x ≤ v x)

/-- Interior elliptic compactness pillar: any sequence of `C^2` Allen-Cahn solutions `w_k` on
expanding balls `B(0, k + 1)` in `R^9` with `|w_k| <= 1` admits a subsequence converging
pointwise to an entire bounded `C^2` Allen-Cahn solution `u`. -/
def H3 : Prop :=
  ∀ w : ℕ → ℝ^9 → ℝ,
    (∀ k : ℕ, ContDiffOn ℝ 2 (w k) (Metric.ball 0 ((k : ℝ) + 1))) →
    (∀ k : ℕ, ∀ x : ℝ^9, ‖x‖ < (k : ℝ) + 1 →
      |w k x| ≤ 1 ∧ (Δ (w k)) x + w k x - (w k x) ^ 3 = 0) →
    ∃ (u : ℝ^9 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      DeGiorgi.IsBoundedSolution u ∧
      ∀ x : ℝ^9, Tendsto (fun k => w (φ k) x) atTop (𝓝 (u x))

section

private theorem trace_lines {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ^n) :
    (Δ f) x = ∑ i, deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i)))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let d := EuclideanSpace.basisFun (Fin n) ℝ i
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have h1 (t : ℝ) := (hf.differentiable (by norm_num) (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) d)
  have he : deriv (fun t : ℝ => f (x + t • d)) = fun t => fderiv ℝ f (x + t • d) d :=
    funext fun t => (h1 t).deriv
  change iteratedFDeriv ℝ 2 f x ![d, d] = deriv (deriv (fun t : ℝ => f (x + t • d))) 0
  rw [he, iteratedFDeriv_two_apply]
  simpa using h3.deriv.symm

private theorem laplacian_min {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ^n}
    (hm : ∀ y, f x ≤ f y) : 0 ≤ (Δ f) x := by
  rw [trace_lines hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let g (t : ℝ) := f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t => by simpa [g] using hm (x + t • _)
  by_contra! h
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc.continuousAt
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 := (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  exact (not_lt_of_ge hz.ge) h

private theorem radial_laplacian {n : ℕ} {g d dd : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ z, HasDerivAt g (d z) z) (h2 : ∀ z, HasDerivAt d (dd z) z) (x : ℝ^n) :
    (Δ (fun y : ℝ^n => g (‖y‖ ^ 2))) x = 4 * ‖x‖ ^ 2 * dd (‖x‖ ^ 2) + 2 * n * d (‖x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf : ContDiff ℝ 2 (fun y : ℝ^n => g (‖y‖ ^ 2)) := hg.comp (contDiff_norm_sq ℝ)
  rw [trace_lines hf]
  have term (i : Fin n) : deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0 =
      4 * (inner ℝ x (b i)) ^ 2 * dd (‖x‖ ^ 2) + 2 * d (‖x‖ ^ 2) := by
    let q (t : ℝ) := ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2
    have eq (t : ℝ) : ‖x + t • b i‖ ^ 2 = q t := by
      rw [norm_add_sq_real, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right]
      dsimp [q]
      ring
    have dq (t : ℝ) : HasDerivAt q (2 * inner ℝ x (b i) + 2 * t) t := by
      apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ x (b i))).const_add (‖x‖ ^ 2)).add
        (hasDerivAt_pow 2 t)).congr_deriv
      simp
    have hfirst : deriv (fun t => g (q t)) = fun t => d (q t) * (2 * inner ℝ x (b i) + 2 * t) :=
      funext fun t => ((h1 _).comp t (dq t)).deriv
    simp_rw [eq]
    rw [hfirst]
    have h := ((h2 _).comp 0 (dq 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x (b i)))
    exact h.deriv.trans (by simp [q]; ring)
  change (∑ i, deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp
  ring

private theorem weak_maximum {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) {B c : ℝ}
    (hB : ∀ x, B ≤ v x) (hc : 0 < c) (hΔ : ∀ x, v x < 0 → (Δ v) x ≤ c * v x) :
    ∀ x, 0 ≤ v x := by
  intro x
  by_contra! hx
  let ε := -(c * v x) / (2 * n + c * ‖x‖ ^ 2 + 1)
  have hden : 0 < 2 * (n : ℝ) + c * ‖x‖ ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hc hx)) hden
  have heq : ε * (2 * n + c * ‖x‖ ^ 2 + 1) = -(c * v x) := div_mul_cancel₀ _ hden.ne'
  let P (z : ℝ^n) := ε * ‖z‖ ^ 2
  have hP : ContDiff ℝ 2 P := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hp : ∀ z, (Δ P) z = 2 * n * ε := by
    intro z
    have h := radial_laplacian (g := fun t => ε * t) (d := fun _ => ε) (dd := fun _ => 0)
      (contDiff_const.mul contDiff_id) (fun t => by simpa using (hasDerivAt_id t).const_mul ε)
      (fun t => hasDerivAt_const t ε) z
    simpa only [mul_zero, zero_add] using h
  obtain ⟨y, hm⟩ := (hv.add hP).continuous.exists_forall_le' x (by
    have hlim : Tendsto (fun z : ℝ^n => ε * ‖z‖ ^ 2) (cocompact _) atTop :=
      (tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop |>.const_mul_atTop
        hε).congr fun _ => by rw [pow_two]
    filter_upwards [hlim.eventually_ge_atTop (v x + P x - B)] with z hz
    change v x + P x ≤ v z + P z
    change _ ≤ P z at hz
    linarith [hB z])
  have hmin := laplacian_min (hv.add hP) hm
  change 0 ≤ (Δ (v + P)) y at hmin
  rw [hv.contDiffAt.laplacian_add hP.contDiffAt, hp] at hmin
  have hy : v y ≤ v x + ε * ‖x‖ ^ 2 := by
    have h := hm x
    change v y + ε * ‖y‖ ^ 2 ≤ v x + ε * ‖x‖ ^ 2 at h
    linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  have hs : c * (v x + ε * ‖x‖ ^ 2) + 2 * n * ε < 0 := by nlinarith only [heq, hε]
  have hneg : v y < 0 := by
    by_contra! h
    nlinarith only [mul_nonneg hc.le (h.trans hy), hs,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hε.le]
  linarith [hΔ y hneg, mul_le_mul_of_nonneg_left hy hc.le]

private theorem gaussian_minorant {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) (hn : ∀ x, 0 ≤ v x)
    {K r m a : ℝ} (hK : 0 < K) (hr : 0 < r) (hm : 0 < m) (ha : 0 < a)
    (har : K ≤ 4 * a ^ 2 * r ^ 2 - 2 * n * a) (hin : ∀ x, ‖x‖ < r → m ≤ v x)
    (hout : ∀ x, (Δ v) x ≤ K * v x) : ∀ x, m * Real.exp (-a * ‖x‖ ^ 2) ≤ v x := by
  let g (z : ℝ) := m * Real.exp (-a * z)
  let b (x : ℝ^n) := g (‖x‖ ^ 2)
  have cg : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have cb : ContDiff ℝ 2 b := cg.comp (contDiff_norm_sq ℝ)
  have dg (t : ℝ) : HasDerivAt g (-a * g t) t := by
    apply ((((hasDerivAt_id t).const_mul (-a)).exp).const_mul m).congr_deriv
    dsimp [g]
    ring
  have ddg (t : ℝ) : HasDerivAt (fun z => -a * g z) (a ^ 2 * g t) t := by
    apply ((dg t).const_mul (-a)).congr_deriv
    ring
  have hb (x : ℝ^n) : (Δ b) x = (4 * a ^ 2 * ‖x‖ ^ 2 - 2 * n * a) * b x :=
    (radial_laplacian cg dg ddg x).trans (by dsimp [b]; ring)
  have bp (x : ℝ^n) : 0 < b x := mul_pos hm (Real.exp_pos _)
  have bmax (x : ℝ^n) : b x ≤ m :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖x‖)]))
      hm.le).trans_eq (mul_one m)
  have hh := weak_maximum (v := v - b) (hv.sub cb) (B := -m) (c := K)
    (fun x => by change -m ≤ v x - b x; linarith [bmax x, hn x]) hK (by
      intro x hx
      change v x - b x < 0 at hx
      have hxr : r ≤ ‖x‖ := by by_contra! h; linarith [hin x h, bmax x]
      have hsq : r ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
      have hcoef : K ≤ 4 * a ^ 2 * ‖x‖ ^ 2 - 2 * n * a := by
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * a ^ 2)]
      rw [hv.contDiffAt.laplacian_sub cb.contDiffAt, hb]
      change _ ≤ K * (v x - b x)
      linarith [hout x, mul_le_mul_of_nonneg_right hcoef (bp x).le])
  exact fun x => sub_nonneg.mp (hh x)

private theorem vertical_jet {n : ℕ} {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (e x : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • e)) (fderiv ℝ u (x + t • e) e) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const e).const_add x)

private theorem strict_vertical_deriv_at_origin_of_monotone {n : ℕ} {u : ℝ^n → ℝ}
    (hu : ContDiff ℝ 2 u) {C : ℝ} (hC : ∀ x, |u x| ≤ C)
    (hpde : ∀ x, (Δ u) x + u x - (u x) ^ 3 = 0)
    (e : ℝ^n) (he : ‖e‖ = 1)
    (hmono : ∀ x : ℝ^n, ∀ h : ℝ, 0 ≤ h → u x ≤ u (x + h • e))
    (hanchor : 0 < fderiv ℝ u 0 e) :
    ∀ x : ℝ^n, 0 < fderiv ℝ u x e := by
  let V := fun x : ℝ^n => fderiv ℝ u x e
  let m := V 0 / 2
  have hm : 0 < m := half_pos hanchor
  have hcont : Continuous V := hu.continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hnh : ∀ᶠ x in 𝓝 (0 : ℝ^n), m < V x := hcont.continuousAt (lt_mem_nhds (half_lt_self hanchor))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnh
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let K := 3 * C ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let a := 1 + (2 * n + K) / r ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (by positivity : 0 ≤ (2 * (n : ℝ) + K) / r ^ 2)
  have har : K ≤ 4 * a ^ 2 * r ^ 2 - 2 * n * a := by
    have h := div_mul_cancel₀ (2 * (n : ℝ) + K) (pow_ne_zero 2 hr.ne')
    have h1 : 2 * n + K ≤ a * r ^ 2 := by dsimp [a]; nlinarith only [h, sq_nonneg r]
    have h2 : K ≤ 4 * a * r ^ 2 - 2 * n := by nlinarith [mul_nonneg ha.le (sq_nonneg r)]
    have h3 := mul_le_mul ha1 h2 hK.le ha.le
    nlinarith only [h3]
  intro x
  have hlim := (vertical_jet hu e x 0).tendsto_slope_zero_right
  have hlow : m * Real.exp (-a * ‖x‖ ^ 2) ≤ V x := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa [V, smul_eq_mul] using hlim)
    have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [pos, small] with h hh hhr
    let U := fun y : ℝ^n => u (y + h • e)
    let w := fun y : ℝ^n => h⁻¹ * (U y - u y)
    have hU : ContDiff ℝ 2 U := hu.comp (contDiff_id.add contDiff_const)
    have hw : ContDiff ℝ 2 w := contDiff_const.mul (hU.sub hu)
    have hwnonneg : ∀ y : ℝ^n, 0 ≤ w y := fun y =>
      mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hmono y h hh.le))
    have hshift (y : ℝ^n) : (Δ U) y = (Δ u) (y + h • e) := by
      simp only [U, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    have hΔw (y : ℝ^n) : (Δ w) y ≤ K * w y := by
      have heq : (Δ w) y = ((U y) ^ 2 + U y * u y + (u y) ^ 2 - 1) * w y := by
        change (Δ (h⁻¹ • (U - u))) y = _
        have hsub : ContDiffAt ℝ 2 (U - u) y := (hU.sub hu).contDiffAt
        rw [laplacian_smul h⁻¹ hsub, hU.contDiffAt.laplacian_sub hu.contDiffAt, hshift]
        have h1 := hpde (y + h • e)
        have h2 := hpde y
        change h⁻¹ * ((Δ u) (y + h • e) - (Δ u) y) =
          ((U y) ^ 2 + U y * u y + (u y) ^ 2 - 1) * (h⁻¹ * (U y - u y))
        dsimp only [U]
        linear_combination h⁻¹ * (h1 - h2)
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (hwnonneg y)
      have h1 : |U y| ≤ C := hC (y + h • e)
      have h2 : |u y| ≤ C := hC y
      have s1 : U y ^ 2 ≤ C ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h1)).2 h1 |>.trans_eq' (sq_abs _)
      have s2 : u y ^ 2 ≤ C ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h2)).2 h2 |>.trans_eq' (sq_abs _)
      dsimp [K]
      nlinarith [sq_nonneg (U y - u y)]
    apply gaussian_minorant (v := w) hw hwnonneg hK hr hm ha har _ hΔw x
    intro y hy
    let f := fun t : ℝ => u (y + t • e)
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope f (fun t => V (y + t • e)) hh
      ((hu.continuous.comp (by fun_prop)).continuousOn) (fun t _ => vertical_jet hu e y t)
    have hn' : ‖y + t • e‖ < R := by
      have hnorm := norm_add_le y (t • e)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1] at hnorm
      dsimp [r] at hy hhr
      linarith [ht.2]
    have hm' : m < V (y + t • e) := hball (by rwa [Metric.mem_ball, dist_zero_right])
    change m ≤ h⁻¹ * (u (y + h • e) - u y)
    simpa [f, div_eq_inv_mul] using (hm'.le.trans_eq hd)
  exact (mul_pos hm (Real.exp_pos _)).trans_le hlow

private theorem strict_vertical_deriv_of_monotone {u : ℝ^9 → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u)
    (hmono : ∀ x : ℝ^9, ∀ h : ℝ, 0 ≤ h →
      u x ≤ u (x + h • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hsep : u (t₁ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) <
            u (t₂ • EuclideanSpace.single (0 : Fin 9) (1 : ℝ))) :
    DeGiorgi.HasPositiveDeriv u := by
  let e : ℝ^9 := EuclideanSpace.single (0 : Fin 9) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  let f : ℝ → ℝ := fun t => u (0 + t • e)
  obtain ⟨t₀, _, hd⟩ := exists_hasDerivAt_eq_slope f
    (fun t => fderiv ℝ u (0 + t • e) e) ht
    ((hu.regular.continuous.comp (by fun_prop)).continuousOn)
    (fun t _ => vertical_jet hu.regular e 0 t)
  have hpos0 : 0 < fderiv ℝ u (t₀ • e) e := by
    have hslope : 0 < (f t₂ - f t₁) / (t₂ - t₁) :=
      div_pos (by simpa [f] using sub_pos.mpr hsep) (sub_pos.mpr ht)
    rw [zero_add] at hd
    linarith
  let p₀ : ℝ^9 := t₀ • e
  let u' : ℝ^9 → ℝ := fun z => u (z + p₀)
  have hu' : ContDiff ℝ 2 u' := hu.regular.comp (contDiff_id.add contDiff_const)
  obtain ⟨C, hC⟩ := hu.bounded
  have hC' : ∀ z, |u' z| ≤ C := fun z => hC (z + p₀)
  have hpde' : ∀ z, (Δ u') z + u' z - (u' z) ^ 3 = 0 := by
    intro z
    have hshift : (Δ u') z = (Δ u) (z + p₀) := by
      simp only [u', laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]
    rw [hshift]
    exact hu.solution (z + p₀)
  have hmono' : ∀ z : ℝ^9, ∀ h : ℝ, 0 ≤ h → u' z ≤ u' (z + h • e) := by
    intro z h hh
    change u (z + p₀) ≤ u (z + h • e + p₀)
    have hadd : z + h • e + p₀ = (z + p₀) + h • e := by abel
    rw [hadd]
    exact hmono (z + p₀) h hh
  have hfderiv' : ∀ z : ℝ^9, fderiv ℝ u' z e = fderiv ℝ u (z + p₀) e := by
    intro z
    have h1 := (hu.regular.differentiable (by norm_num) (z + p₀)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : ℝ^9 => y + p₀) (ContinuousLinearMap.id ℝ (ℝ^9)) z :=
      (hasFDerivAt_id z).add_const p₀
    have hcomp : HasFDerivAt u' (fderiv ℝ u (z + p₀)) z := by
      simpa [u', Function.comp_def] using h1.comp z h2
    rw [hcomp.fderiv]
  have hanchor' : 0 < fderiv ℝ u' 0 e := by
    rw [hfderiv' 0, zero_add]
    exact hpos0
  have hall' := strict_vertical_deriv_at_origin_of_monotone hu' hC' hpde' e he hmono' hanchor'
  intro x
  rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
  have hx := hall' (x - p₀)
  rw [hfderiv', sub_add_cancel] at hx
  exact hx

private noncomputable def horizReflCLM : ℝ^9 →L[ℝ] ℝ^9 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (2 : ℝ) • (x 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) - x
      map_add' := fun x y => by ext i; simp; split_ifs <;> ring
      map_smul' := fun c x => by ext i; simp; split_ifs <;> ring }

private lemma horizRefl_involutive (x : ℝ^9) : horizReflCLM (horizReflCLM x) = x := by
  ext i
  change ((2 : ℝ) • ((horizReflCLM x) 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) -
    horizReflCLM x) i = x i
  by_cases hi : i = 0
  · subst hi; simp [horizReflCLM]; ring
  · simp [horizReflCLM, hi]

private lemma horizRefl_single_zero :
    horizReflCLM (EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) =
    EuclideanSpace.single (0 : Fin 9) (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [horizReflCLM]; ring
  · simp [horizReflCLM, hi]

private lemma horizRefl_single_ne_zero {i : Fin 9} (hi : i ≠ 0) :
    horizReflCLM (EuclideanSpace.single i (1 : ℝ)) =
    -(EuclideanSpace.single i (1 : ℝ)) := by
  ext j
  simp [horizReflCLM, hi.symm]

private lemma laplacian_comp_horizRefl {u : ℝ^9 → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^9) :
    (Δ (u ∘ horizReflCLM)) x = (Δ u) (horizReflCLM x) := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ horizReflCLM) b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := horizReflCLM.iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
  have hval := congrFun (congrArg DFunLike.coe hcomp) ![b i, b i]
  rw [hval]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases hi : i = 0
  · subst hi
    congr 1
    funext k
    fin_cases k <;> simp [b, horizRefl_single_zero]
  · have harg : (fun k : Fin 2 => horizReflCLM (![b i, b i] k)) = ![-b i, -b i] := by
      funext k
      fin_cases k <;> simp [b, horizRefl_single_ne_zero hi]
    rw [harg, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
      ContinuousLinearMap.neg_apply, neg_neg]

private lemma level_midpoint {n : ℕ} {u : ℝ^n → ℝ}
    (h : DeGiorgi.HasHyperplaneLevelSets u) {x z : ℝ^n} (hxz : u x = u z) :
    u (midpoint ℝ x z) = u x := by
  obtain ⟨S, hS, _⟩ := h (u x) ⟨x, rfl⟩
  have hx : x ∈ (S : Set (ℝ^n)) := hS ▸ (show x ∈ u ⁻¹' {u x} from rfl)
  have hz : z ∈ (S : Set (ℝ^n)) := hS ▸ (show z ∈ u ⁻¹' {u x} from hxz.symm)
  have hm := S.convex.midpoint_mem hx hz
  rwa [← hS] at hm

end

theorem main : H1 → H2 → H3 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1.H1 := by
  intro h1 h2 h3 hconcl
  let e : ℝ^9 := EuclideanSpace.single (0 : Fin 9) (1 : ℝ)
  obtain ⟨u_sub, u_sup, hsub_reg, hsup_reg, hbounds, hsub_pde, hsup_pde, hsub_mono,
    hsub_refl, ⟨p, hp0, hgap⟩, ⟨t₁, t₂, ht, hsep⟩⟩ := h1
  have hsub_bd : ∀ x : ℝ^9, -1 ≤ u_sub x ∧ u_sub x ≤ 1 := fun x =>
    ⟨(hbounds x).1, (hbounds x).2.1.trans (hbounds x).2.2⟩
  have hw_ex := h2 u_sub hsub_reg hsub_bd hsub_pde
  choose w hw_reg hw_sol hw_min using hw_ex
  have hw_bd_pde : ∀ k : ℕ, ∀ x : ℝ^9, ‖x‖ < (k : ℝ) + 1 →
      |w k x| ≤ 1 ∧ (Δ (w k)) x + w k x - (w k x) ^ 3 = 0 := by
    intro k x hx
    obtain ⟨hlo, hhi, hpde⟩ := hw_sol k x hx
    refine ⟨abs_le.mpr ⟨(hsub_bd x).1.trans hlo, hhi⟩, hpde⟩
  obtain ⟨u, φ, hφ_mono, hu_sol, hconv⟩ := h3 w hw_reg hw_bd_pde
  have hlarge : ∀ x : ℝ^9, ∀ᶠ k in atTop, ‖x‖ < ((φ k : ℕ) : ℝ) + 1 := by
    intro x
    have hnat : Tendsto (fun k => ((φ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    filter_upwards [hnat.eventually_ge_atTop ‖x‖] with k hk
    linarith
  have hu_ge_sub : ∀ x : ℝ^9, u_sub x ≤ u x := fun x => by
    apply ge_of_tendsto (hconv x)
    filter_upwards [hlarge x] with k hk
    exact (hw_sol (φ k) x hk).1
  have hu_le_one : ∀ x : ℝ^9, u x ≤ 1 := fun x => by
    apply le_of_tendsto (hconv x)
    filter_upwards [hlarge x] with k hk
    exact (hw_sol (φ k) x hk).2.1
  have hu_min : ∀ v : ℝ^9 → ℝ, ContDiff ℝ 2 v →
      (∀ x : ℝ^9, u_sub x ≤ v x ∧ v x ≤ 1) →
      (∀ x : ℝ^9, (Δ v) x + v x - (v x) ^ 3 ≤ 0) →
      ∀ x : ℝ^9, u x ≤ v x := by
    intro v hv_reg hv_bd hv_pde x
    apply le_of_tendsto (hconv x)
    filter_upwards [hlarge x] with k hk
    exact hw_min (φ k) v hv_reg hv_bd hv_pde x hk
  have hu_le_sup : ∀ x : ℝ^9, u x ≤ u_sup x :=
    hu_min u_sup hsup_reg (fun x => ⟨(hbounds x).2.1, (hbounds x).2.2⟩) hsup_pde
  have hu_mono : ∀ x : ℝ^9, ∀ h : ℝ, 0 ≤ h → u x ≤ u (x + h • e) := by
    intro x h hh
    let v : ℝ^9 → ℝ := fun y => u (y + h • e)
    have hv_reg : ContDiff ℝ 2 v := hu_sol.regular.comp (contDiff_id.add contDiff_const)
    have hv_bd : ∀ y : ℝ^9, u_sub y ≤ v y ∧ v y ≤ 1 := fun y =>
      ⟨(hsub_mono y h hh).trans (hu_ge_sub (y + h • e)), hu_le_one (y + h • e)⟩
    have hv_pde : ∀ y : ℝ^9, (Δ v) y + v y - (v y) ^ 3 ≤ 0 := by
      intro y
      have hshift : (Δ v) y = (Δ u) (y + h • e) := by
        simp only [v, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
          iteratedFDeriv_comp_add_right]
      rw [hshift]
      exact (hu_sol.solution (y + h • e)).le
    exact hu_min v hv_reg hv_bd hv_pde x
  have hu_refl_le : ∀ x : ℝ^9, u x ≤ u (horizReflCLM x) := by
    let v : ℝ^9 → ℝ := u ∘ horizReflCLM
    have hv_reg : ContDiff ℝ 2 v := hu_sol.regular.comp horizReflCLM.contDiff
    have hv_bd : ∀ y : ℝ^9, u_sub y ≤ v y ∧ v y ≤ 1 := fun y => by
      have heq : u_sub (horizReflCLM y) = u_sub y := hsub_refl y
      exact ⟨heq ▸ hu_ge_sub (horizReflCLM y), hu_le_one (horizReflCLM y)⟩
    have hv_pde : ∀ y : ℝ^9, (Δ v) y + v y - (v y) ^ 3 ≤ 0 := by
      intro y
      rw [laplacian_comp_horizRefl hu_sol.regular y]
      exact (hu_sol.solution (horizReflCLM y)).le
    exact hu_min v hv_reg hv_bd hv_pde
  have hu_refl : ∀ x : ℝ^9, u (horizReflCLM x) = u x := fun x =>
    le_antisymm (by simpa [horizRefl_involutive] using hu_refl_le (horizReflCLM x)) (hu_refl_le x)
  have hu_sep : u (t₁ • e) < u (t₂ • e) :=
    (hu_le_sup (t₁ • e)).trans_lt (hsep.trans_le (hu_ge_sub (t₂ • e)))
  have hu_pos : DeGiorgi.HasPositiveDeriv u :=
    strict_vertical_deriv_of_monotone hu_sol hu_mono ht hu_sep
  have hflat : DeGiorgi.HasHyperplaneLevelSets u := hconcl u ⟨hu_sol, hu_pos⟩
  have hRp : horizReflCLM p = -p := by
    ext i
    change ((2 : ℝ) • (p 0 • EuclideanSpace.single (0 : Fin 9) (1 : ℝ)) - p) i = (-p) i
    simp [hp0]
  have hup_neg : u p = u (-p) := by
    rw [← hRp, hu_refl p]
  have hmid := level_midpoint hflat hup_neg
  rw [midpoint_self_neg] at hmid
  have hlt : u 0 < u p := (hu_le_sup 0).trans_lt (hgap.trans_le (hu_ge_sub p))
  linarith

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2
